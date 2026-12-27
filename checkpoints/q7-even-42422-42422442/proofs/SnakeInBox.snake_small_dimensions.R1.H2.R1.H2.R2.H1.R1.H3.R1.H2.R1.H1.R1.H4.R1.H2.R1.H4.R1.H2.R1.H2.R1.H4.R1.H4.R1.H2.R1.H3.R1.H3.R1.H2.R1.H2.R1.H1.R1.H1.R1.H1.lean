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
private def s28363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 57349) (lf 57349)) (node (lf 319523) (lf 6715398552731947221016) (lf 319523) (lf 319523)) (node (lf 69823350956091) (lf 9297996782744185028662) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547845) (lf 96768029491236) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 878285499884830736) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 136351521865756) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681115941660810297348) (lf 1044951121154342920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203773452463) (lf 114361021104176) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113810124955783) (lf 17046986878) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015105904807) (lf 105563719991326) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 666607515399782408) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 9445831971600308535400) (lf 16712130791) (lf 16712130791))) (node (node (lf 954846693886673028) (lf 7600878292670588829712) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638464533) (lf 16644407340) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 97865930522636) (lf 1810587) (lf 1810587)) (lf 8658083905))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 7379562404179991855128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 96114251527134608856825886) (lf 1116998273186922554) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870068535266164902) (lf 130852890460196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 878307490654584856) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 1135017065582231580) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 1062965520469164052) (lf 1646665) (lf 1646665)) (node (lf 7449747505) (lf 127555295051826) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473615) (lf 9371630615761105649680) (lf 3288473615) (lf 3288473615)) (node (lf 3288719405) (lf 9372080983420424912926) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 8560036922513145774088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058410180968664)) (node (node (lf 6715326495144419672198) (lf 16644177936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 7379535394676855488558) (lf 34638441930791) (lf 34638441930791)) (node (lf 1040479) (lf 90169483231246) (lf 1040479) (lf 1040479)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1144050654995529752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015642808479) (lf 139650862661696) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040960235) (lf 1062940778772758566) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 102265520603176) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062946280693907596) (lf 1134993975837786142) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128107132035209) (lf 14161412144) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880243) (lf 1062963868517138488) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316510998665) (lf 7084261372214724771856) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 1144014369366392872) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 1071931485487300616) (lf 2023641) (lf 2023641)) (lf 70926889558125)) (node (node (lf 3959660571) (lf 10200776728) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558581) (lf 139649654702126) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 8707601874500905631764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227925))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 327708) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806492703664705568816) (lf 16644735060) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1135037413930598572) (lf 104465013653546) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81605370651179753903570950) (lf 1135006073083625524) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 61026049810447) (lf 7084360459103108497438) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 17181597824) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641205941) (lf 130855843250256) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 9297933711458680799248) (lf 1220629) (lf 1220629)) (node (lf 102816485367955) (lf 95669054717996) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777865) (lf 78074720927756) (lf 1777865) (lf 1777865)) (lf 115457138711704186634616894)) (node (node (lf 104464276209814) (lf 819738698689347608) (lf 104464276209814) (lf 104464276209814)) (node (lf 105015911276715) (lf 7822284277342989189172) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 140747421515796) (lf 1876069) (lf 1876069)) (lf 3260711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 9297942723055982067736) (lf 1368227) (lf 1368227)) (node (lf 69823350956079) (lf 9298023804341949300790) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449944167) (lf 97867541135396) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 878301992559493136) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913991695816810658) (lf 12214255644) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 954873085387358340) (lf 950340894765252622) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1076488969238724782) (lf 134152230699056) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842263877932630150) (lf 1144052856904466556) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746027) (lf 9298023791147809767454) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448521) (lf 6125057697579801018376) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 9445831974898843418734) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 102264245534736) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 9371900847131911159852) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 114358605185036) (lf 2056395) (lf 2056395)) (lf 141304359002305))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1116998270905221144) (lf 1368103) (lf 1368103)) (node (lf 140200686117051) (lf 116560715481146) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904835915977) (lf 8781695104366632828964) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403045515) (lf 136352529317912) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 16912449564) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 1044951123033391140) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315529777) (lf 140749434781746) (lf 7315529777) (lf 7315529777))) (node (node (lf 44531361882121) (lf 810727101253779472) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477615) (lf 837765192095219752) (lf 4362477615) (lf 4362477615)) (node (lf 121510330671253) (lf 765686707202113544) (lf 121510330671253) (lf 121510330671253)) (lf 8255266875)) (node (node (lf 31337759285257) (lf 1117009265484791824) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642841255) (lf 105564793733166) (lf 105015642841255) (lf 105015642841255)) (node (lf 17248755921) (lf 8707610878401625505806) (lf 17248755921) (lf 17248755921)) (lf 3260681))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 810734797835190300) (lf 22542605918217) (lf 22542605918217)) (node (lf 7084410014100092207262) (lf 1144050657679884352) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16846282987) (lf 127554489745446) (lf 16846282987) (lf 16846282987))) (node (node (lf 79174300680324) (lf 819749701120606252) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941189349415) (lf 7822194193255813709854) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 1728568) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727329415253) (lf 1153051255569743928) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 792713258540826760) (lf 9371657637358869921808) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105564995960976) (lf 1135009369000722472) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728663) (lf 127552476479496) (lf 1728663) (lf 1728663)) (lf 14020102025498824900700)) (node (node (lf 12550660251) (lf 1143997876691763224) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 9371900848231422787630) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 8707655917696434176020) (lf 1876163) (lf 1876163)) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 819749693805658140) (lf 57727649128457) (lf 57727649128457)) (node (lf 17181450430) (lf 17047683198) (lf 17181450430) (lf 17181450430)) (node (lf 138554371768492) (lf 129753781469226) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 96216999387275) (lf 1144021519950659638) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 6863008537417445982238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 1062977069569114216) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664330421) (lf 130857722298476) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 7084333429808762830864) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 100067101294636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564270233) (lf 6493992581253686394892) (lf 14564270233) (lf 14564270233)) (lf 141304358985967)) (node (node (lf 2080612377) (lf 954846689523728408) (lf 2080612377) (lf 2080612377)) (node (lf 102816351084699) (lf 1117002670830846004) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 9445804903823055896596) (lf 7315693637) (lf 7315693637)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1116991673835356184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 113261912113206) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577798375) (lf 1044925280483213348) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 13087408144) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 12482723868) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 950350790772703252) (lf 5302198343) (lf 5302198343)) (node (lf 8657952877) (lf 8707800048277673082928) (lf 8657952877) (lf 8657952877))) (node (node (lf 1187857) (lf 6420151563962208682000) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 113260301500446) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912791167120) (lf 8560027915313891016712) (lf 114912791167120) (lf 114912791167120)) (lf 141303956300009)) (node (node (lf 10671562903) (lf 105562780467216) (lf 10671562903) (lf 10671562903)) (node (lf 99517749035156) (lf 1116991675311751214) (lf 99517749035156) (lf 99517749035156)) (node (lf 1810525) (lf 134149814779916) (lf 1810525) (lf 1810525)) (lf 17249050873))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1117002668951797784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691307167) (lf 9298086856935755857978) (lf 106115691307167) (lf 106115691307167)) (node (lf 128108541542600) (lf 96768163708966) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624500363) (lf 107214866432028) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 139654620758044) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 950357389050527782) (lf 128107132035271) (lf 128107132035271)) (node (lf 8657707057) (lf 13959299128) (lf 8657707057) (lf 8657707057))) (node (node (lf 5435957257) (lf 927820693310242832) (lf 5435957257) (lf 5435957257)) (node (lf 3288702993) (lf 1144009971319816232) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406036) (lf 7010555456314998652936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980598971)) (node (node (lf 84122707067016) (lf 711652306021744664) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015642742935) (lf 9371810776238875213870) (lf 105015642742935) (lf 105015642742935)) (node (lf 17181671632) (lf 96766553096206) (lf 17181671632) (lf 17181671632)) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 136350045290524) (lf 57727649128487) (lf 57727649128487)) (node (lf 9371806279240076607646) (lf 138551887888456) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772246187) (lf 140748629475366) (lf 15772246187) (lf 15772246187))) (node (node (lf 94567664820356) (lf 810743601377476654) (lf 94567664820356) (lf 94567664820356)) (node (lf 34637904994343) (lf 6641611579735509680158) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 130856044576824) (lf 1663051) (lf 1663051)) (node (lf 139104933028083) (lf 130854635290686) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936845489248239752) (lf 837748699420753936) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 63225878470707) (lf 1144019866924613672) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108004269683425430) (lf 140746616209416) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 9445872513900345131228)) (node (node (lf 1946329101) (lf 6715326495137909162008) (lf 1946329101) (lf 1946329101)) (node (lf 31339638497305) (lf 100067638165556) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 1062930883168108564) (lf 1892547) (lf 1892547)) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 864786790262095900) (lf 58827831894059) (lf 58827831894059)) (node (lf 565315) (lf 9372081009808703979598) (lf 565315) (lf 565315)) (node (lf 8523735087) (lf 8707664940288851722288) (lf 8523735087) (lf 8523735087))) (node (node (lf 113809185431687) (lf 12886237248) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318524510351) (lf 9297978755151535980574) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 5239505895649074839560) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618382004) (lf 140753863966836) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 99516071190675) (lf 9371729694952907980816) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273685835922) (lf 102266124582956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680011) (lf 8707610877302113878028) (lf 680011) (lf 680011)) (lf 1153061709118619886)) (node (node (lf 4362330137) (lf 6420241640352802766872) (lf 4362330137) (lf 4362330137)) (node (lf 1126004372998078618) (lf 138550545711156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 7010510435711887654948) (lf 6778560549) (lf 6778560549)) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 7084387477402337886232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638307647519) (lf 139650191573046) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911047) (lf 104464611000356) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 1135014318145765392) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 136352327270428) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 14161182740) (lf 13490512007) (lf 13490512007)) (node (lf 7449944145) (lf 8781713125362212110384) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361898509) (lf 7084234350616960499728) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 139648580960286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1990867) (lf 6567788562548890320904) (lf 1990867) (lf 1990867)) (lf 1153058410315284712)) (node (node (lf 12282159251) (lf 109960827043856) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 7600878309163263246382) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 9445795892225754628108) (lf 1810645) (lf 1810645)) (lf 1157564759124410560))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309471) (lf 113262583201856) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315742795) (lf 8707655927592038826022) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957921293) (lf 16644595740) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 819741997224230942) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 1071972720931880998) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852679219) (lf 16375513144) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059469) (lf 711647908646338576) (lf 114908697059469) (lf 114908697059469)) (node (lf 91880723694654925561987088) (lf 1135006070465789992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 974919) (lf 9127264264) (lf 974919) (lf 974919)) (lf 16846315707)) (node (node (lf 118757524684936) (lf 819738698689249304) (lf 118757524684936) (lf 118757524684936)) (node (lf 1107989974220161174) (lf 113261375242286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 827459) (lf 127552879132686) (lf 827459) (lf 827459)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 98959536488476) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592305) (lf 116562057658446) (lf 4362592305) (lf 4362592305)) (node (lf 13429788191944845590572) (lf 96768432144426) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43433863553039) (lf 136351120121902) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123601455) (lf 95668115193886) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893197963) (lf 15570985064) (lf 13893197963) (lf 13893197963)) (node (lf 134706483601589) (lf 129755526299716) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10403094675) (lf 1134986279256391696) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 17046683688) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777877) (lf 8781713103371979554824) (lf 1777877) (lf 1777877)) (lf 1139548161054703836)) (node (node (lf 86441664369572064459407374) (lf 1116979579207270424) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 102266661453876) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925283) (lf 127553281785876) (lf 1925283) (lf 1925283)) (lf 3309861))) (node (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 1135002771930857500) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663171) (lf 950356287525617672) (lf 1663171) (lf 1663171)) (node (lf 69826438094895) (lf 1062946276330897456) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96217938911371) (lf 14228414548) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 1116994972772941854) (lf 131403519221927) (lf 131403519221927)) (node (lf 936862535504150670) (lf 6051171642093026263048) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 8781713142954398154832) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 1116991673298485264) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864371) (lf 109962706092076) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608356753915930) (lf 8707628891700623392780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555360443678910)) (node (node (lf 4362313745) (lf 1116987275788779544) (lf 4362313745) (lf 4362313745)) (node (lf 1564735) (lf 1144050656874577972) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 6494019616045590200356) (lf 15638241445) (lf 15638241445)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 352291) (lf 95667712540696) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 9371783759039157452854) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443547813) (lf 7010555471708161441828) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 107212047613968) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816082649227) (lf 1135006070465789980) (lf 102816082649227) (lf 102816082649227)) (node (lf 11953940565910645915652) (lf 1071972718918615048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773255855) (lf 127555160834096) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198697607) (lf 17047249022) (lf 113811198697607) (lf 113811198697607)) (node (lf 96218744414351) (lf 7600923336363444011038) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465225) (lf 81372987424776) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 9003083094431732973676) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087250813074) (lf 1116992772810129424) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 138550008840236) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728715) (lf 9395699724) (lf 1728715) (lf 1728715)) (lf 8658067521))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 105563317338136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405495) (lf 9298023806540972556346) (lf 106115691405495) (lf 106115691405495)) (node (lf 1908841) (lf 134151425392676) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 10200834072) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 13825064988) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 950357388916310052) (lf 57729796874309) (lf 57729796874309)) (node (lf 8657936489) (lf 129754318340146) (lf 8657936489) (lf 8657936489))) (node (node (lf 5435957263) (lf 711647907975233552) (lf 5435957263) (lf 5435957263)) (node (lf 35737416622121) (lf 11543085096) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 8707610875103090622472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523849851)) (node (node (lf 1253401) (lf 138548129792016) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 102266258800686) (lf 34638307680295) (lf 34638307680295)) (node (lf 778271) (lf 9445471634152094990350) (lf 778271) (lf 778271)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 9372080980121890029592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551833775) (lf 9371873836529263165504) (lf 140200551833775) (lf 140200551833775)) (node (lf 16846266603) (lf 1153012772662345766) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 105564055535656) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 1144001175226744862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 1062965522348212272) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846315699) (lf 1062977062656868408) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697043081) (lf 86871082516496) (lf 114908697043081) (lf 114908697043081)) (node (lf 105564995961004) (lf 864793387331960872) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777815) (lf 1152996279987929096) (lf 1777815) (lf 1777815)) (lf 14020102025499227619436)) (node (node (lf 3959676955) (lf 954846689523630104) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813353) (lf 1117005968963125294) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892581) (lf 91269397528596) (lf 1892581) (lf 1892581)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 16643325980) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 138552693194836) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307833233580) (lf 107763548586026) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81605370723237347941498886) (lf 1144013272338382900) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 98966650126366) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 1044951124778221630) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641074869) (lf 129757942218856) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190509587) (lf 6641611572038928285712) (lf 46731190509587) (lf 46731190509587)) (node (lf 133602810945683) (lf 6715425585324827770924) (lf 133602810945683) (lf 133602810945683)) (node (lf 2040025) (lf 81373255860236) (lf 2040025) (lf 2040025)) (lf 115457138711704186097745982)) (node (node (lf 104464276209806) (lf 837753097467265048) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015911276699) (lf 1116998272784269364) (lf 105015911276699) (lf 105015911276699)) (node (lf 7315726437) (lf 8781505944386189901844) (lf 7315726437) (lf 7315726437)) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 9371729699350954491928) (lf 1400995) (lf 1400995)) (node (lf 69823350956063) (lf 9371810780636921724982) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047274535) (lf 8707664933691781955620) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 878304191582781456) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633859947400709554314) (lf 136351656099868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026930679425286276) (lf 14161133582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144045712696787118) (lf 140749300564016) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7600842271574581174410) (lf 684626310076760080) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971407) (lf 9371810767442782191646) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858284177) (lf 6493992579054663139336) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927)) (node (node (lf 3691192343) (lf 1116994971833417744) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573477) (lf 9372080991117006307372) (lf 134702322573477) (lf 134702322573477)) (node (lf 1663131) (lf 127552744914956) (lf 1663131) (lf 1663131)) (lf 17249067257))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 9298023787849274884120) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372719) (lf 16644522042) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904835899593) (lf 9445795905419894161444) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 1144021517937393688) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 17046683676) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754491495030974873608) (lf 1062965521542905892) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8657903697) (lf 9445795913116475555890) (lf 8657903697) (lf 8657903697))) (node (node (lf 3288473613) (lf 819734300642738192) (lf 3288473613) (lf 3288473613)) (node (lf 3288719377) (lf 864786790262095912) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 93467615510536) (lf 134704470204565) (lf 134704470204565)) (lf 17114833147)) (node (node (lf 3825410057) (lf 1135043455203901456) (lf 3825410057) (lf 3825410057)) (node (lf 105015642841239) (lf 7600923345159537033262) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752254075088) (lf 8781397854696597929998) (lf 140752254075088) (lf 140752254075088)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 819741997224149020) (lf 57727112241189) (lf 57727112241189)) (node (lf 9371810785588751548590) (lf 113263120072776) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16040943819) (lf 129753513033766) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 837764099630121004) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994347) (lf 1116987276191432734) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262138234951729288) (lf 116011227922488) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727329300565) (lf 1153052355081388088) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 936828446616682632) (lf 783705503087001616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105564995944592) (lf 1144016568389681192) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023623) (lf 129751499767816) (lf 2023623) (lf 2023623)) (lf 141304224768237)) (node (node (lf 12550627475) (lf 711652306692849688) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 1135043457217167406) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 97866467393556) (lf 1876131) (lf 1876131)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 11543085084) (lf 57728185999369) (lf 57728185999369)) (node (lf 140750441922736) (lf 139654889193596) (lf 140750441922736) (lf 140750441922736)) (node (lf 1957999) (lf 130853293113386) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431691) (lf 878307492936286266) (lf 113809185431691) (lf 113809185431691)) (node (lf 91277957943850287122137102) (lf 7084369466302363254814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 1071984268823871592) (lf 114912858300559) (lf 114912858300559)) (node (lf 134705544077493) (lf 134156257230956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509573) (lf 95667175669776) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929061901273753084066) (lf 7822239236948668891180) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16711884953) (lf 90169349013516) (lf 16711884953) (lf 16711884953)) (lf 141304358985919)) (node (node (lf 2080612369) (lf 136349642719256) (lf 2080612369) (lf 2080612369)) (node (lf 138001260109995) (lf 113261777895476) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 6494001601647080685604) (lf 7315693605) (lf 7315693605)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 7084369463003828371480) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576082975) (lf 116560447045686) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257863) (lf 1062939679261130788) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609030) (lf 136350381768720) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131685) (lf 136351924568092) (lf 26941055131685) (lf 26941055131685)) (node (lf 6912811079) (lf 950356288330924052) (lf 6912811079) (lf 6912811079)) (node (lf 7449976913) (lf 8781587024572645507120) (lf 7449976913) (lf 7449976913))) (node (node (lf 9346855575561) (lf 6641512492847125954576) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458745999) (lf 116558836432926) (lf 131404458745999) (lf 131404458745999)) (node (lf 696403) (lf 8781388844198808289288) (lf 696403) (lf 696403)) (lf 141303956283625)) (node (node (lf 10268893319) (lf 1116998270368350224) (lf 10268893319) (lf 10268893319)) (node (lf 134152566751396) (lf 6863008546213539004462) (lf 134152566751396) (lf 134152566751396)) (node (lf 8389369941) (lf 140746884644876) (lf 8389369941) (lf 8389369941)) (lf 141304224751809))) (node (node (node (lf 4630618117) (lf 3490127) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 113259898847256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117039) (lf 1117009268303364154) (lf 140200686117039) (lf 140200686117039)) (node (lf 136355080093896) (lf 7010555472807673069606) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7453250302387237781643) (lf 107215269134364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 1144052852273938460) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 116009617260582) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577380159482921353264) (lf 15570108472) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 5436219409) (lf 136349105750032) (lf 5436219409) (lf 5436219409)) (node (lf 4362477609) (lf 864790088797028392) (lf 4362477609) (lf 4362477609)) (node (lf 9002984002601856041108) (lf 8560081958509419560968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816755)) (node (node (lf 972861642219094152) (lf 83565568294936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 109962840309806) (lf 135802505322663) (lf 135802505322663)) (node (lf 17181638864) (lf 8781451897892126474254) (lf 17181638864) (lf 17181638864)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1134993975837704220) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234301610) (lf 8707800042780114944038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 819750794189783086) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 6715398556030482104350) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295691) (lf 14161526846) (lf 7181295691) (lf 7181295691)) (node (lf 136905641320629) (lf 134153170223166) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 864770297587630096) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 14227767336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5973385289) (lf 8560145008904202862600) (lf 5973385289) (lf 5973385289)) (lf 1153060609606975724)) (node (node (lf 10478164980977407000588) (lf 6862900447727854010392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 7600878312461798129716) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892515) (lf 1098959680723943444) (lf 1892515) (lf 1892515)) (lf 3195173))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 11677319196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 614467) (lf 1144052860461236348) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 11811618864) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221931) (lf 9371765731446508404766) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 6493884492663606050824) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150688575524852891828) (lf 9445804926912800079934) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117108257235091) (lf 6715425569931664982032) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 7822257251347178405932) (lf 1482805) (lf 1482805)) (node (lf 1007691) (lf 6494019602851450667020) (lf 1007691) (lf 1007691)) (lf 1153061709118619838)) (node (node (lf 4362330129) (lf 6641602569237720039448) (lf 4362330129) (lf 4362330129)) (node (lf 1126004372998013082) (lf 139650057355316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 102264782405656) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216672815) (lf 1135043457754038326) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040911015) (lf 114360215797796) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 107212584484888) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 1144019866924613660) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503843527) (lf 950363984912433172) (lf 15503843527) (lf 15503843527)) (node (lf 7449944113) (lf 11945836594) (lf 7449944113) (lf 7449944113))) (node (node (lf 1140973577) (lf 83572547584016) (lf 1140973577) (lf 1140973577)) (node (lf 8781505959783715651726) (lf 1117009266424315934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 747672308692598792) (lf 1728659) (lf 1728659)) (lf 1153058410315284696)) (node (node (lf 10671546503) (lf 1117002668414926864) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930803) (lf 1116992774823395374) (lf 34638441930803) (lf 34638441930803)) (node (lf 2072797) (lf 81373390077966) (lf 2072797) (lf 2072797)) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 139648178307096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140200551866551) (lf 116561118134336) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315742763) (lf 11140530214) (lf 7315742763) (lf 7315742763))) (node (node (lf 80999653353768227677749252) (lf 139651063988252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 864777994169024542) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128106595131529) (lf 14161362986) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 17180917816) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015049) (lf 6420178585559972954128) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783085) (lf 837769590141796392) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038938879508502) (lf 855758700152291336) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846250171)) (node (node (lf 118757524668552) (lf 837753097467166744) (lf 118757524668552) (lf 118757524668552)) (node (lf 1107986125593821334) (lf 116559910174766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 129751902421006) (lf 876647) (lf 876647)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 100059182333980) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362543153) (lf 16644685902) (lf 4362543153) (lf 4362543153)) (node (lf 139104127639725) (lf 8707655929791062081578) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863536647) (lf 1144009973803499566) (lf 43433863536647) (lf 43433863536647)) (node (lf 61026184060943) (lf 1116988375703076894) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053955576127045770) (lf 15839420524) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028069) (lf 140750642741316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 1143993478645350416) (lf 12013707411) (lf 12013707411)) (node (lf 102816619602099) (lf 136353669611560) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564368585) (lf 9445804897225986129928) (lf 14564368585) (lf 14564368585)) (lf 1153060609204256988)) (node (node (lf 105014032031887) (lf 9297870665461944008728) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751532957909018) (lf 9297996781644673400884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990851) (lf 129752305074196) (lf 1990851) (lf 1990851)) (lf 3162407))) (node (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96218878664843) (lf 819754091852234780) (lf 96218878664843) (lf 96218878664843)) (node (lf 1613893) (lf 116007603994632) (lf 1613893) (lf 1613893)) (node (lf 140203773485263) (lf 1071953475719856176) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155279) (lf 9297996769550045495326) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656526) (lf 6493893499862860808200) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523800631) (lf 8781713156148537688168) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136316053) (lf 9371756716550672252944) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 1117002670293975084) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 9445498654650347634700) (lf 1810643) (lf 1810643)) (lf 2105473)) (node (node (lf 4362280977) (lf 9297933715856727310360) (lf 4362280977) (lf 4362280977)) (node (lf 35738356244535) (lf 7084387493895012302902) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443613413) (lf 93469494558756) (lf 16443613413) (lf 16443613413)) (lf 3162419))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 417827) (lf 7600842268271616311320) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 105565330604086) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 8560081973902582349860) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 810737552788455440) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167055019) (lf 1144013269854748700) (lf 129205167055019) (lf 129205167055019)) (node (lf 125908377215173) (lf 14161117196) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144045712696983758) (lf 129754184122416) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113811198828687) (lf 139654621061246) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384971431) (lf 7822284265248361283614) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465169) (lf 8559955857719852957704) (lf 5436465169) (lf 5436465169)) (node (lf 17114783987) (lf 9445804952201567518828) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087049461892) (lf 9297978747454954586128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325255864341) (lf 139649520484396) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 104463000387596) (lf 2056403) (lf 2056403)) (lf 141304359002361))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 7600923333064909127704) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691405487) (lf 9371810782835944980538) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047274569) (lf 140748495257636) (lf 7047274569) (lf 7047274569))) (node (node (lf 11476770955) (lf 10201096216) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 14227767324) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 116009483042852) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726417) (lf 130853829984306) (lf 7315726417) (lf 7315726417))) (node (node (lf 1140957193) (lf 79167521783824) (lf 1140957193) (lf 1140957193)) (node (lf 26941189333009) (lf 136350984929320) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726246480931749908) (lf 8781397851398063046664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8389615675)) (node (node (lf 1677893641) (lf 139647641436176) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 7822257252446690033710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836817) (lf 91268994875406) (lf 14832836817) (lf 14832836817)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 86864103194652) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551833759) (lf 1117009268706017344) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906726091) (lf 104464745218086) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 1597480) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 6641602572536254922782) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262142083443769540) (lf 14161428530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224480056519836713138) (lf 1071984262045827128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114910844559501) (lf 1116979578670399504) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318457409680) (lf 12482723880) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728711) (lf 107761266884616) (lf 1728711) (lf 1728711)) (lf 14020102025499227619420)) (node (node (lf 10671579283) (lf 136349642620952) (lf 10671579283) (lf 10671579283)) (node (lf 31339772813337) (lf 9298086850338686091310) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 93468420816916) (lf 1925349) (lf 1925349)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061833) (lf 138546786926620) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953567408) (lf 139652204838996) (lf 12953567408) (lf 12953567408)) (node (lf 138554371817644) (lf 114360618450986) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 81605370723245044590043142) (lf 837769597188259894) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61027123585063) (lf 1116991674238009374) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 1071972722542493758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 130857453863016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004497941) (lf 6715398548333900709904) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816619585683) (lf 98967589650476) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777817) (lf 9445399575458545303564) (lf 1777817) (lf 1777817)) (lf 115457138711701987074490430)) (node (node (lf 104464276177038) (lf 864774695634141208) (lf 104464276177038) (lf 104464276177038)) (node (lf 105015911211163) (lf 9298023803242437673012) (lf 105015911211163) (lf 105015911211163)) (node (lf 7047258181) (lf 9003074038853966594068) (lf 7047258181) (lf 7047258181)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 34638576148527) (lf 109963377180726) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449927719) (lf 11006312484) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 878307490117713936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 1135007169977434140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670170696942895236) (lf 1071972719321268238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712428351662) (lf 9445615768031868780592) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842271574581174406) (lf 5829855753602429288464) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 109961766567966) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 90169080578056) (lf 14027448465) (lf 14027448465)) (lf 16577781943)) (node (node (lf 3691241495) (lf 9297996761853464100880) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 7084360467899201519662) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056347) (lf 129751768203276) (lf 2056347) (lf 2056347)) (lf 141304358969537))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 9371810764144247308312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691372703) (lf 138550948364346) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117020816129425608) (lf 93469628776486) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624270987) (lf 10939072540) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 136353669611548) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 1071972720797663268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8657903665) (lf 12751192120) (lf 8657903665) (lf 8657903665))) (node (node (lf 5435957261) (lf 864770297587531792) (lf 5435957261) (lf 5435957261)) (node (lf 3288703017) (lf 11677319208) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406084) (lf 792708304966385672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599027)) (node (node (lf 84122774184073) (lf 1144050654458658832) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322675) (lf 1116998272381616174) (lf 135802505322675) (lf 135802505322675)) (node (lf 14765719760) (lf 9445480641351349747726) (lf 14765719760) (lf 14765719760)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 864777994168942620) (lf 31339370061863) (lf 31339370061863)) (node (lf 9371810785588751483038) (lf 116561655005256) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040943787) (lf 130853024677926) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567664820362) (lf 11543085091) (lf 94567664820362) (lf 94567664820362)) (node (lf 26941189349391) (lf 9297933719155262193694) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769480) (lf 127557509644344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727329169461) (lf 127556100358206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936845489248256140) (lf 810727101253877776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 12885426216) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 130851011411976) (lf 1630359) (lf 1630359)) (lf 141304224719085)) (node (node (lf 12550627467) (lf 6420178589958019465240) (lf 12550627467) (lf 12550627467)) (node (lf 35737953542185) (lf 1144050656471924782) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 8707664924895688933396) (lf 1925351) (lf 1925351)) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 1135001672419213340) (lf 1400875) (lf 1400875)) (node (lf 140750441922736) (lf 1135043459364651086) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449960527) (lf 134151828045866) (lf 7449960527) (lf 7449960527))) (node (node (lf 87420906365063) (lf 13087752250) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510375) (lf 100066161770526) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967751) (lf 1071986467847127148) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298276040563618513108) (lf 140753327095916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801187861) (lf 1116988374763552784) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 1116992774689177644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761931) (lf 8707601870102859120652) (lf 761931) (lf 761931)) (lf 141304358887615)) (node (node (lf 4362330141) (lf 1134990677302902808) (lf 4362330141) (lf 4362330141)) (node (lf 855786745484361882) (lf 116560312827956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564549) (lf 747687701855387684) (lf 7852564549) (lf 7852564549)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 100065759117336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 16644489270) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257831) (lf 1071946878650089508) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609028) (lf 136352529252368) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131661) (lf 12885426204) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893181639) (lf 950357387842568212) (lf 13893181639) (lf 13893181639)) (node (lf 7449976881) (lf 8707908134668730171440) (lf 7449976881) (lf 7449976881))) (node (node (lf 1140973581) (lf 6715299469142098378768) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 16644292638) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1745107) (lf 9445471630853560107016) (lf 1745107) (lf 1745107)) (lf 141303956185305)) (node (node (lf 12282175639) (lf 9298023783451228373008) (lf 12282175639) (lf 12282175639)) (node (lf 134152566751380) (lf 7084369475098456277038) (lf 134152566751380) (lf 134152566751380)) (node (lf 6241820701) (lf 8781713105571002810380) (lf 6241820701) (lf 6241820701)) (lf 17249050817))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200686117023) (lf 1135043458022473786) (lf 140200686117023) (lf 140200686117023)) (node (lf 136355080077512) (lf 7674638259462424887334) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155085) (lf 1335324) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 783713199668396062) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 14161330214) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380159482652917808) (lf 15838576696) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 79724190736521) (lf 1134986279256293392) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 12080021544) (lf 3288670225) (lf 3288670225)) (node (lf 9003002017000365523092) (lf 9445525674049088651272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816747)) (node (node (lf 118757524684948) (lf 783709901133414424) (lf 118757524684948) (lf 118757524684948)) (node (lf 855784546461073558) (lf 1117002670428192814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 1071934784022183950) (lf 843877) (lf 843877)) (lf 3293453))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 1144001175226662940) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356228145) (lf 9371873840927309676616) (lf 35738356228145) (lf 35738356228145)) (node (lf 1941613) (lf 8707908129171172032550) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 837765199141748782) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 6862972508620426952734) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214667) (lf 14161576004) (lf 5302214667) (lf 5302214667)) (node (lf 139104664576213) (lf 114362363281476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 9664004112) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406334308386) (lf 2031656) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5973385241) (lf 8781695088973470040072) (lf 5973385241) (lf 5973385241)) (lf 1153060609606975708)) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 11511025036863824265240) (lf 1116992775226048564) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1990891) (lf 1153002877057695764) (lf 1990891) (lf 1990891)) (lf 3227941))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 927837185984806940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 950340894362599432) (lf 1614019) (lf 1614019)) (node (lf 69826438324271) (lf 936845484885475376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 113810124972175) (lf 13423370312) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155303) (lf 7084387480700872769566) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 76974940848136) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298262528114529304756) (lf 8707908152260916215888) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 98965710602256) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 1116994973712465964) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 765688906225369100) (lf 614427) (lf 614427)) (lf 1153061709118554302)) (node (node (lf 1946361873) (lf 94568200896536) (lf 1946361873) (lf 1946361873)) (node (lf 1126002723126591642) (lf 1117005969365778484) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443580645) (lf 8707610890496253411364) (lf 16443580645) (lf 16443580645)) (lf 3211569)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 1116994972370288664) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672799) (lf 1144050657008795702) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 810737553325326360) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 13422362652) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 950367283447365652) (lf 13893165191) (lf 13893165191)) (node (lf 8657952849) (lf 1062947375842525234) (lf 8657952849) (lf 8657952849))) (node (node (lf 26939175854089) (lf 1116976280135467024) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 1135043456143425566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 91268592222216) (lf 1744981) (lf 1744981)) (lf 1121531563521933528)) (node (node (lf 12282224791) (lf 113259361976336) (lf 12282224791) (lf 12282224791)) (node (lf 31339772796967) (lf 9371765740242601426990) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353237) (lf 6125057700878335901710) (lf 16980353237) (lf 16980353237)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 1117009266021662744) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 105015911243935) (lf 16644571200) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449960491) (lf 855775192826708006) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887580933094851559428) (lf 810737553727979550) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062946280693907620) (lf 10603528222) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668971721) (lf 950357389721616432) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846332147) (lf 1071961172301299768) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 6641539514444890226704) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524526737) (lf 12214255656) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777875) (lf 1044909887320424456) (lf 1777875) (lf 1777875)) (lf 9372081034555501134010)) (node (node (lf 1269787) (lf 864774695634042904) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 16644423726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942187) (lf 130851414065166) (lf 942187) (lf 942187)) (lf 3260687))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128485) (lf 102258474024988) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862534705) (lf 138552290541646) (lf 70922862534705) (lf 70922862534705)) (node (lf 139104127590573) (lf 97867943788586) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 837768497676632116) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841409253391) (lf 9297942726354516951070) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 15973638254) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 127557308317776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013723795) (lf 94567664025616) (lf 12013723795) (lf 12013723795)) (node (lf 100617462112403) (lf 138555109113896) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711885013) (lf 6124958620587021942796) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 105014031999119) (lf 9371657641756916432920) (lf 105014031999119) (lf 105014031999119)) (node (lf 11585104751532957843482) (lf 7379562419573154644020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 130851816718356) (lf 1990819) (lf 1990819)) (lf 3211559))) (node (node (node (lf 79791760605869320014209028) (lf 3539327) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 129204361732267) (lf 864790088797028380) (lf 129204361732267) (lf 129204361732267)) (node (lf 55531042054213) (lf 14161084424) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773485231) (lf 104465416306736) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198697611) (lf 2031811) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458762415) (lf 9371783745845017919518) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416623758) (lf 639585917635510280) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712130803) (lf 9003074085033454960744) (lf 16712130803) (lf 16712130803))) (node (node (lf 117110136283269) (lf 6863008529720864587792) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 113261241024556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 96766418878476) (lf 1810635) (lf 1810635)) (lf 8658083965)) (node (node (lf 1297071879068254224) (lf 9371720692151699734552) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 35738356244527) (lf 102266795671606) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676933) (lf 8707628904894762926116) (lf 15906676933) (lf 15906676933)) (lf 3195187))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 1116988375300423704) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 1116998272918487094) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 8707655926492527198244) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 819744752043212816) (lf 110511187370117) (lf 110511187370117)) (node (lf 6862972516324592599178) (lf 864791188308672540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026937276696404162) (lf 1062965519932293132) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1144045712696983726) (lf 130853695766576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6420178585566483398790) (lf 139654621323390) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 1116998271307874334) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 8707529810309797806088) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 9445831973799331790956) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813060) (lf 9371765723749927010320) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 1117009267363840044) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 107761535320076) (lf 1728667) (lf 1728667)) (lf 17249067261))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405471) (lf 1117002671233499194) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047028777) (lf 8560145024297365651492) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 2031644) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 14161313828) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726385) (lf 134152364916786) (lf 7315726385) (lf 7315726385))) (node (node (lf 26939175837705) (lf 783705503086903312) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719401) (lf 819750793317302312) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771141) (lf 9445480638052814864392) (lf 134704738771141) (lf 134704738771141)) (lf 8523833403)) (node (node (lf 3825410069) (lf 9298086833846011674640) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 1116994973846683694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248788689) (lf 7231871352502177021966) (lf 17248788689) (lf 17248788689)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 783713199668314140) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551768223) (lf 1135043458425126976) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906726059) (lf 107763280150566) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 810742501865848876) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 94568603549726) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 1071972721737187378) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007157) (lf 1153049056546455608) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559497) (lf 9297870661063897497616) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544912) (lf 136351924568104) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2023635) (lf 114358336749576) (lf 2023635) (lf 2023635)) (lf 14020102025499227553884)) (node (node (lf 10671579275) (lf 1134990677302804504) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 1117009267498057774) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 96766955749396) (lf 1990885) (lf 1990885)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 139646432772124) (lf 57728186064937) (lf 57728186064937)) (node (lf 140750441922736) (lf 16913465468) (lf 140750441922736) (lf 140750441922736)) (node (lf 1135037413930598572) (lf 127554758180906) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87420906365067) (lf 13087719478) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 9371756724247253647390) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1062965523690389572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664461493) (lf 140753058660456) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190542357) (lf 6862972500923845558288) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213631667) (lf 1116991675177533484) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885001) (lf 6272631652368769122316) (lf 16711885001) (lf 16711885001)) (lf 115457101795695841518534718)) (node (node (lf 855771350710796430) (lf 10200875032) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138001528610987) (lf 9371810779537410097204) (lf 138001528610987) (lf 138001528610987)) (node (lf 7047258149) (lf 9445795896623801139220) (lf 7047258149) (lf 7047258149)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 1117002670965063734) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040927463) (lf 855774093315080228) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 10939924496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 864793387331960860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1026937276495052932) (lf 950349691261059092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976937) (lf 8560226095687728234544) (lf 7449976937) (lf 7449976937))) (node (node (lf 7600842271574514024582) (lf 684626310882066448) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746023) (lf 1117002669354450974) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399313) (lf 7010501413119470108680) (lf 14027399313) (lf 14027399313)) (lf 9372063017957968363702)) (node (node (lf 10268893331) (lf 9371783738148436525072) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 7822230230848925761582) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020867216195738) (lf 130851279847436) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 17249067201))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 109961363914776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200686117047) (lf 139650460008506) (lf 140200686117047) (lf 140200686117047)) (node (lf 136355080093924) (lf 792724797640802342) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476885643) (lf 98966985670684) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 138555109113884) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 950356289538883622) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047094321) (lf 13153894456) (lf 7047094321) (lf 7047094321))) (node (node (lf 3288473609) (lf 9663905808) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 136351119163432) (lf 4362477613) (lf 4362477613)) (node (lf 8117540287063797563540) (lf 96766150443016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980599019)) (node (node (lf 119307280490633) (lf 9372080975723843518480) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 9298023799943902789678) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181671640) (lf 93468018163726) (lf 17181671640) (lf 17181671640)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 10603446300) (lf 26940786663433) (lf 26940786663433)) (node (lf 9371810785588483047582) (lf 16644636744) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16846250155) (lf 134151559610406) (lf 16846250155) (lf 16846250155))) (node (node (lf 94567463469188) (lf 13087637548) (lf 94567463469188) (lf 94567463469188)) (node (lf 61026184060971) (lf 9371720695450234617886) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 129756532932664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13724904574675183108148) (lf 129755123646526) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936845489248256136) (lf 819734300642836496) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 32439284441139) (lf 136352327270440) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023575) (lf 134149546344456) (lf 2023575) (lf 2023575)) (lf 141304224653533)) (node (node (lf 837756402512576650) (lf 6641539518842936737816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953542169) (lf 9372080992216517935150) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 9932570644) (lf 1990887) (lf 1990887)) (lf 3277089))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 810743593928343580) (lf 32438747504683) (lf 32438747504683)) (node (lf 17181450416) (lf 1144050658619408462) (lf 17181450416) (lf 17181450416)) (node (lf 8523735119) (lf 140748897910826) (lf 8523735119) (lf 8523735119))) (node (node (lf 96216999387271) (lf 1144021520219095098) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015240155307) (lf 1116992773749653534) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 1099008065611399276) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298276040563618513076) (lf 140753461313646) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 83417800140907063963435012) (lf 9297942718657935556624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929061900174174208146) (lf 9371765739143089799212) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1007709) (lf 8560036924712169029644) (lf 1007709) (lf 1007709)) (lf 140204578824383)) (node (node (lf 2080579601) (lf 1143997876691861528) (lf 2080579601) (lf 2080579601)) (node (lf 1126004372998078634) (lf 16644472884) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564517) (lf 91270471270436) (lf 7852564517) (lf 7852564517)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1116992773347000344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705567) (lf 138550679928886) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577847527) (lf 1153011673150717988) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 1134996725959720976) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 954868679756480540) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 116008409301012) (lf 15503794375) (lf 15503794375)) (node (lf 8657952873) (lf 8781695110963702595632) (lf 8657952873) (lf 8657952873))) (node (node (lf 26939175854093) (lf 6862873421732043227152) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651750) (lf 138549069316126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 6494001586253917896712) (lf 1728707) (lf 1728707)) (lf 9445854497302812360920)) (node (node (lf 10671546515) (lf 9371810759746200797200) (lf 10671546515) (lf 10671546515)) (node (lf 134152566636692) (lf 100067235512366) (lf 134152566636692) (lf 134152566636692)) (node (lf 8389369885) (lf 9003074034455920082956) (lf 8389369885) (lf 8389369885)) (lf 17249018049))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 16644243480) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911309487) (lf 109964048269376) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925227) (lf 8560081975002093977638) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 1597468) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577741) (lf 810734797835272222) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1044951123167608870) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990771) (lf 15972810808) (lf 1990771) (lf 1990771))) (node (node (lf 97316511015053) (lf 1143993478645252112) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477585) (lf 136351521865768) (lf 4362477585) (lf 4362477585)) (node (lf 974937) (lf 801715504221143048) (lf 974937) (lf 974937)) (lf 17114816699)) (node (node (lf 972861642219094152) (lf 810731499300290584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220161190) (lf 9371846805035894243374) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942181) (lf 1152999578522812430) (lf 942181) (lf 942181)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 95660598951964) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592313) (lf 1135043458961997896) (lf 4362592313) (lf 4362592313)) (node (lf 8389500973) (lf 8781695105466144456742) (lf 8389500973) (lf 8389500973))) (node (node (lf 43432789811215) (lf 13087653934) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994319) (lf 7084333437505344225310) (lf 34637904994319) (lf 34637904994319)) (node (lf 12175328513094792527882) (lf 14161674320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104664576181) (lf 127556503011396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 136349105848336) (lf 10134659219) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 16912449576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973286937) (lf 9445777875628221857800) (lf 5973286937) (lf 5973286937)) (lf 1153060609606910172)) (node (node (lf 4228112399) (lf 86871619387416) (lf 4228112399) (lf 4228112399)) (node (lf 1531963) (lf 9297978767246163886132) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 104463537258516) (lf 1925315) (lf 1925315)) (lf 3260709))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 136351119163420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 950350789967396872) (lf 1630403) (lf 1630403)) (node (lf 69826438291535) (lf 1044931877552980016) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113811198713999) (lf 13826023502) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524477583) (lf 102265185058846) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656582) (lf 8707493781512778776584) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298276040562678857908) (lf 8781695128555888640080) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99516071190661) (lf 7600869285471334072336) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 105564659515436) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007643) (lf 93467883945996) (lf 1007643) (lf 1007643)) (lf 1153061708850118846)) (node (node (lf 4362313753) (lf 7822194189957278826520) (lf 4362313753) (lf 4362313753)) (node (lf 9224227823600260169882) (lf 1135043457619820596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 9445480653445977653284) (lf 15638241477) (lf 15638241477)) (lf 3244337)))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 9371783742546483036184) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216607263) (lf 105565599039546) (lf 69823216607263) (lf 69823216607263)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 878301993096364056) (lf 5033517067) (lf 5033517067)) (node (lf 26941055082509) (lf 136352864206876) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 1044951121959649300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657952817) (lf 104465550524466) (lf 8657952817) (lf 8657952817))) (node (node (lf 44531361898505) (lf 9297843639466133225488) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 1144050655398182942) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 7010510420318724866056) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315186392)) (node (node (lf 12282159239) (lf 116557896908816) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796951) (lf 7084387489496965791790) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 738668407972724750) (lf 778319) (lf 778319)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1135043455740772376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 140200551866527) (lf 138551351017536) (lf 140200551866527) (lf 140200551866527)) (node (lf 7181262891) (lf 1044926379994841126) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652990688889487364) (lf 13087522846) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 136350045372446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311039013001) (lf 116010288349232) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443662515) (lf 1044949469739221048) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559503) (lf 6715326490739862650896) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783057) (lf 136351656099880) (lf 106114751783057) (lf 106114751783057)) (node (lf 1777863) (lf 1062924286098341896) (lf 1777863) (lf 1777863)) (lf 2072701)) (node (node (lf 2080612379) (lf 900803493189877784) (lf 2080612379) (lf 2080612379)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942147) (lf 90169885884436) (lf 942147) (lf 942147)) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 105557411561500) (lf 31338833158153) (lf 31338833158153)) (node (lf 8657575985) (lf 139651802185806) (lf 8657575985) (lf 8657575985)) (node (lf 138554371817700) (lf 11408965674) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 81604190059559036492267526) (lf 136351522775092) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049810471) (lf 9371729702649489375262) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139599) (lf 16376291444) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104933028021) (lf 129756331606096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7748434236364146507923) (lf 1116987275251908624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945179827) (lf 139654620758056) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564368537) (lf 6493893502061884063756) (lf 14564368537) (lf 14564368537)) (lf 115457138711704186634747998)) (node (node (lf 87421510402190) (lf 810731499300388888) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124557991190806554) (lf 105565196386356) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943))) (node (node (node (lf 84122371432583) (lf 734170311808974864) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815948431499) (lf 12080021532) (lf 102815948431499) (lf 102815948431499)) (node (lf 11953940559313576148996) (lf 950363984107126792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203773452495) (lf 107763951239216) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 7379562407478526738462) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 78074452492296) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114800375) (lf 9003083092232709718120) (lf 17114800375) (lf 17114800375))) (node (node (lf 810731505810817156) (lf 100065222246416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 116559775957036) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 8707655913298387664908) (lf 2056413) (lf 2056413)) (lf 70927023841345)) (node (node (lf 303139) (lf 6641611576436974796824) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 1116994974383554614) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676901) (lf 792723698129174564) (lf 15906676901) (lf 15906676901)) (lf 3227955))))))
set_option maxRecDepth 524288 in
private def p28363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xede17683b5876a153c1db50718f8e2114436506f8e16415a836c1950abe06d282bc78920ad3efe21d8fbea0d713bc08550698b024002833c0891e514196042807f004d200e401906390ce2032830c7231fe1417e01d80caa0bb19f482dc7050e12177a40cc81b1031416643c883190aa20c282bc72b0ee541562a781e0a0a71e548245051869e06ea827c6a11d09413621f8f12a0971e1c824c59b0b5d14c60bd8530a00f168420f9006a08f0d6c1ca50458c2a18c2821c0a3004d41063968754a07f1c0c38d503d8bf2088281dc42d2076015c0f2503b885a400c7e39039838a009a81bc4271e2540d62ce85309e9f14547a75033804e40c60e381de8f9b206c3e6502f83be40b609e81b8900b2174402502b8e021bf42ef4fd38e621d52438cfd310e140a621a87730b1a0782813c7350e66177a812c04302fe408e00e80cea0430b84743501f8e6e10fc3bc501d8a2a14c2296c5150a5902560ad83688127024c0058094a037166c3aa50198c1e405e2f98630a02b19f434085dea0271b4c37085dea0230d6c1f6500f8e4a1d12806c34f1d3d402e1ad83f0a01315ac0da50078ce21d8a802c3c50749400e2169001833a07827ffc56b1fad3ff60e380e703bd201e40d88069ff721cc4384ff98e0606747fbc35b07713fd62d086fb080e1d827f9c79708d13fc62d086fb083a1d827f6c55d0b323fb27f7c6fb080e3f927f4c49509992196433886490d321a47f48522906f20dc3a2885d10d13fb63cb85ae9fd715ac7ed4fe990ba20da7f3c439033a3c4a7f2c5a10e461dfc7e787611fc721947f0c86710e93f7e39b86ff0f1a10a43b94fd58ac63f527eec5630ee615fc2d74fdb832206d27ecc60f0ee13f5e0ca81b48da31b4436d85de8f9721143e547c590ce1f127eac59b0f2216ba7e9c87310293f460ca870b07713f3e3bf8fcd8e461d127e5c1911e253f262ae871a9f8f071c0f0421580720852781c0a5060a3c0a7e2c0770fb71f6c42f87a29f87187c30e85509f8319343434fbf8e6e3ef638587728e43082430f87209f77010c0674fb984fa177a7dbc0a5018d3ed62f9862e9f6717d43174fb18be6198a7d7c647014a0ac414642e5874218341724fad8bf6199a7c7c0af0b1d03461068f8e819b033400680d09f57159c2a84f518c3619347a882429e9308347a44fa98c021bba30cc61909f13e9e31e82e1013a09d27d2c2f70c2a3da27d1c1eb13793d260ad838d1e913e8604e82dd04e90b960ff824705ca08ba7cdc0ab1f353e7e05180ce9f3b1f943e84f9b85e20a2a7cccf650fa13e5e0ad8f95808605fa7c9c499004d1206238851f090114a629481849f2308342e685d50486005c1b84f8f802a007412185cf06e13e362fa86309f17056c025852b03091c8603382408c97012c32547198e3215043904f89839a072c01347b190c21ec27c3c7e90f3a3c027c2c12b06713e0e2ea86869f030c0c030828b0b9a090a7bfc11706713dbe3078f6e9efb1f6c42f87f306713dee2ff866083bb07740834f79808a033a426c85b1099120e23885ed0a3e120a3fdc0a5019d1d6e42f87fa8ea71d4c2bf875a9eef04ac05d4f7580920e527b9c0670aa13dc6326860f06123dbe3b686869edb183c31848598c1e18ba411c823109e2162247c475091d3dae08880c89ed3018411f4f67847608f400a85cd051d3d9642f87da8fbf183c389862e8f3b1e743ef47cf909e1f3a7b1c47700c613d430c849e9ec3190c322858e9ebf1f743f3c8610fcd3d4e10382ed1eba088c2e185c51ea53d76005800d047e17341454f5b85da0a221a9c15506a53d6623a804d0c0a122a7abc475009a18142464f5588ea0134302848e8fcb217c3f247fd90c21ff2003c205000e013c1ab839904813d4e11f8f51802a0a2a3dac8430f693d3e2cc85309e9b1ecc7a5c85b10413d2635f836e9e8f081c026860504453d1628f89f68fab216c3ea4f4383da29aa2f5c5eb006a0862784c65101620a32424c79d10921702781c64d051519a62cc85590b59199633285c50cd13c06101805505ba08c277fc60f0c5904362fe87508217042c00a810c9897312c2838f0898973c242828c4a9dfb3bf477f49a992f226a436689aa9dfb3c0c77e86911e013bfe7818efe9e132674281899896f7014c3058230964b2c943138b7a9e073c0c351868f1e113c0e78186971e0d3d06056858e961f02ac323828e8c6b18d45874f3f8ac2143c2d646358c4e2afa319c6350b8618ca79ec5150ab2154279dc3051e7319343444f3787c20dc42ea828e9e6b193c1454f339e661abc3548ec29e6739dc3528e789e630fd4797c73b0e72177a796cf1503ce133e0e380268993133c29f84c88c9711d42958601091d192632586490b1d3cae2b481b69e5315a40dc4833838e02ca3d0c7a110653c9e2b085091e3e3c8c2be876d0b553c9613c83f29e471424790c49509f93c7e24a850909f13c7639b87749e371cc43ac4f199a2e34b412a8d329e2f1934147468d8b9e175436186890ef11a2e34685cd0d150fbe2b581b8837707041ed41b18376150c0d843ed87de16341f64f15832e07140f3465d8622090a32dc65b0cba177a789c1c903c13c4634c86931dc5029e78880a7180e0f145f14f119452285c1e08a10814f0f3c1e48bd48147028c053858e9e1f056c1b64f0d83fe0852785c0430191) (q (ReplayFast.packedGroup 6 0x454630186eca29f1b34807514d8e061e34844842f0e3e1dcc3bb86e12297183c81351498e3e1cd439991478c1e17d42ef5145882a43a2805c1c92015450e0228226a28317ec89fc6410bbd44f62198772a1131e34844513b9e9611fa33fc6150016090233dc67f0cf6177a89cc5fd091544de0139135838e03ec0ef51338cde1c8c7fd90ff0ec6034c1fc81e4a26321cc0d8512f893e1542896c16d1bc144ae2b281b4a2531bc4893c6cd02da377a892c18d20c2448e37d853b10ed44862e786eea23f1804243486f87b6203e407886ea23b1e2c84446bd8d7a1bba88dc7370ef144660ca806b0371445e24a84f6a22b06540dc511386163ce2888c54d1e51443e0238488a21b03c4013510b81f203fc013465d80c21972884c6ff0ee1441e273811d0d690d9e1b386c4a20b1bec86751038a9e06e2880c191037143fe7fd882f0e4619bc3af853909cd43f632086629f7b1e1c7de50fb888a078287cc047091543de2d0818b0df620ac43d875ea0b3138c82c875ea1eb0284065408d80820232879c70b088a1de2878c43f21d943be00b817ea1db1cdc3b950eb90621f22874c6710ec5439e2a5871ea1cb3fec41350e38086031a870c70706be1b1286fc5730ebd217e2ac885e8e771cec7cd50c9803a05fa324c199219113ce32484f309b5437624a84f8a1b7010424450d98a9a13e286bc0a1019d21760cf885ca1ab069469f485789ce41643b147a18f42215a869c15903bd43460cb8026a19f1c8c2d150cd83be072422550cb8c461c72864c35d02bd42b6300848a8def19cc27346f18dee171c378503b8bce3c327e7c19702bd20ee3cf883a9f4717dc2454fa18b2e403a7c0c04d0c0a089a7b3c72b0ee13d761ad83b49eb7012c2454f518ce2106c3b24f378e46401a5bdc7030e3921ce01e80410a5d219e0cf886180ba154242fc5990b5521760cc802690b7157c856484f833a40ea003c209000d0e9e37d83a6909707bc7d14847841a3cda10ac5f1042921162cb8fce9087082c7b3484184163e0241fc2011f4120f61058f5086a708141a9482d84ae2dea40dc20b1eb91d861048f5a8bd707fc2f5422d840208b232ec2090cb90d5e102835686ab08141aa4359840a0d62118c201046108d61008234845f08041174275840609d2139c20304e509de101827688ff11c423f421383fe084a10cc1ff0431148e28985228a43144c29045258a2614922d1c5a10ec107662d181d88ec716843b1475f8b421d7a3b3c5a10ecd139e2cf84e689c7167c27144e58b3e139210bc1ff042d08460ff8210901f206c407482b908a20aa3e3c8450f8d002642d80088f83216c3e047a790b61e9a40fc861103d1f4e43087d28a77217429d482590ce20b22bcc8730af1202e439880a8fdb21cc3f648139026209226bc84309ad1efe42187be8f57210c3d54809909e20223e1c84f0f85170642f85c09023217c40847b790be1eda2e0c8470b8120ee42585c08af320fc2bc482d908215e229dc83b0a7520ae41e853a89af20b426b479b9056135a004c79b001108ce1008232a18f0f8414485d5050e00741b750c5832207823b2c5a10ec9425e2b59096812b083404a4483806e120a7d3c2031f4d3e6e1058f9a9ed308247b44f0384163c0a587c20b161d3cee30d8f3a9e6b082c79a4f1784163c5a113c207044d08961038224890f11d4243448d88ea1232362c5190d89057e28d815e8443081c1104223840e088a10fc207043d0906104824084870824121428784160a1a11fc209047d08f6104823c8477082411d45358a2a14d2297c5150a5d14ce28a853289b711e426d448988ea1222245c4750915127e23b849e851f082c147428984160a22146c20b05190a2e105828a86df08341b74371841a0dc21b6c20d06d90da6106836886d708341b54f0f841a3c3a861c19507dd41de21c9076a0df10bc8374faf84163eba7d2c2091f493c261058f089ea70a9c7a950c1831e06ca85fc5610b5d42f62b185ae892f125c2a850bb81e642e60e4843d03c542de01d808aa16b173c3174fd98e123f627dec72b1f7942ce2a781b4a16312542a850af870a0e1c70650ad836a06e40b9906490d312d42a8484d8d9a21a2410c84d104142ae04481911e5121a6289859710d142a641c886ca14f17e431850a5832a06da434c74502da21a2851c0e701da009a850c17b20d940f6103903ca13f2064230509d90e2118284dc33308c14266397872d0bbd20a642e88288fff216c3ff4fe18e4e168420886fb0ec120367f0880ca12f1c0c38f50518e4e10448285095829e077c03f8085038a133a849c787212114c62af85309f7b11147de50918b3640b2847c8510d6912b624884ac90ab157442a508d840e0e4a845c71f0c261542844c6ff0e3542161c9908507291e7e00488430f3d14c63748530a10f17cc2ef50858092088a841c0f71e3d20e64228838a05b15942d74d2580c60422689cd551a26092c692482f90e620ba805c7312015380e0c8902c874f106c1d348558a2a380a429c85510a542062a1854f0e3540d637f87729c6710fc7e54e038dba40d2698cd311c66092470145318a2a1674298507f8322077c0dc81b501ce41fa78cce3704d63c6283fc17120c90e9e11583a6a0fb21e43f7c8550fdd41ee28a8530a0f305f40ba8026a0ef067483ac1c903cd41ce2a6854b0771) (ReplayFast.packedGroup 6 0x468c79452a9868211ba1f2c3e50b1d4a9e90382bca54b1cc43ab52a38a2e11dc75bc70b1d6d4a862b5851708ee1c0c75bc1950aa13a967528eb706ea38828a4d2170cbe190c3b84d099a1247548a48e1104ca34428a4d1d51c0914ae2cc852e891b14ac2464ff58efe3fd23a4c5630f161bfc88e877722921dca3a1c331254115be3a1856f0e914a8632b86b2902702ac3268812a53f1dec23740cb80160054065529d808e17f4247440f931e103c4c3529b871a06d294cc287051200349445297841a082c1fa482d8ca6177a100c20110594a561ad844ea2af05048ab529380b6022a948c143018d4a3e4388764a51b082c14685d7004d4a2e2fc82229193011446452898b8a088a943c0a5050d4a162fc9283808a088a940cf9d245949fe30a823ca4fb1e9c3f4527b8bf249e601f8222a4ef01dc93ac7ab0fb149ce2e68662a4e318547da4315862a186c342526f8982023a936c42b08c949ae30a8240a4d316dc1ab52678c2a499602d8240a4c718ec13a526187120fd292fc66f1789497630d823ca4b705c4324525980c208ea92bc03d011d495602d823ea4a7016c11d52518c2a08fa561c11300a201ca55ccab9158610645a04ab9883e106c55c524f86821192926c35d0771492e38986eca4933e6491d52478816101c2008ae8a2ff45fc05d4b51882e2d42922c1d701bd490e0299234a483186c11f523f874208ba119c053046548f631e8274a47701541739234a473016c0135237835601ca91ac60d046148ce48c894103d224b2918c0ab1e2d48be30d8f68a45b00c41084e278ad61c7a6a9c3811c45343e687826104be354a687ce2704d6343a915c5670ad60242914c1ad22e9489e0558303051502f6019847f1e9a02f2912c02b1e19488e32382ab1f35488625c8f5890270c2c14547ad90261eb290fc09b059209d2401c3c5100548763cb85b3028e11ba90dc6790ec5486647d88f9004d471619f8464a27b1afc1b64e9d8bae470489e86849c1700ec09a91c486ef3a741c083771c153a76709837b1d39485e320865ea3ef01640d691f6a42b15742ce86dd0a59484e25d85f700821232908c5f30bf61c5a907c1590152009a8a2c727228948360ce842d03c9482e2af808502f206ca904cd7d1c020a94742520785120a3c05282c49d7f01042fb84bb091539d67608e750d4e3afa902c6470bfe0abc3314f79855a3de2901d20307860f144f5520394220f2c59b52018456106c71e51ff85e60a2a235c33b08d547f68ea8e111be6094c68851d5a3aa091c12f8d20a3ab34f41248e3e9a2f17f430087529a13345c12e825104d2342268bd1d504c6092c68b51d5a3aa342a8fdc64d22b147e670e8d8b053e3a0a8fbc03d012136067048e5d053236028fac39723e7056c1b84b5b8a3e2d6a8f0d1f323c235dc14d8d6aa3c30a748f051f39b1a387c14c8e68a3e304dc0a284f8a3d7003400e81808e13002c00b81808cfb1c2411e82410cfa47aa8f7c24b04a238026c2cecf1cc20a746c251ed839e163a8f5c0190036416a8f4c03f119317fc11148c79192231a465c30504792326464834f1195479e3018220a3cb2a4405c8988a3c702e44bf51e1854a37ea8efc045043d47761ec8d84a3b7004406346e5860a475a086c59d0dca043429651d985e6475e3268288a3ab095c6f55057a0ae150482951d3803a06128e8c5ff0441473e02181848cbb186c32e51cd8b3215642d751cb8c221c3a39dc1c907e20fb439d81e2a393012c01340fb820203ec01351c7808e471605080c8a3870124026852ea38317442eb8688a37f171434451bd97e2195c5b24573841a082c1f688dc89c715cc27151b78ab216648da86bf1e1e46da8ddc5590b3246ce29691b3203946e632d8756a36f1bbc300852ea36b4074296815b2367012c0bf51b18afe16041f951af84f20af28d6c00b019146ae26c8026a353010c023852ea147468485184cfa34207940f1819b099d469e82d8776a34b03a40778026a0bb028408447758ee641743ba51a38a86153426540f1893a03c427c51a1838a065c0f04fcf838a3f3a8cfc42703c546760cb9036a33741444068fe0a33300ec064519782d22712868c19b21a146560f48b1ca32714342d850298f1e40a28c8c43101e60792814d0550b5e15042a19028a0ab16042bf843520aa10d43b9518f886207928c6c5610a1e16ca8c5c10503c546262ea8662a30f136c2c75185869e103c74f50eb81ba43ac0ec51838cde43da8c0c10f0a1a041a8bfc7d50f6545f62a185aea2ef45dc8bf917d1cb145fe149829f1aed45f614c8d7ca2ef38048bb8dfaa2f70a4c1508e68a2f30a6c7425177852a35aa8bac157034145ce02491718c06089a569cad3083e10545744ad395a6105c5c94ad5a2de104420e8ad4a2df1064206841b15f912f6025848e896312f42588550a2db184c3088550a2cb28448b28ae4a2d742a47e6516983de268a8b3c00d051545960f78978a2ab027416682729e4b10947924807900e21f2401c18b069e104437d905110060e922d1d1550989061e39184171f423f8c2d14183830e003c0c151638ac640fa8b0c8650e89457e3388764a2bb02ac013479b90921e6a420c0ab10812136391884c9ef7191c7bd50eba1d6139a2d5c57d0b55456e39384150b454566052828aa2af016c85b51558082123a8a9c4790b1d))) (q (q (ReplayFast.packedGroup 6 0x2f0e3378bc2a7330f2c1d3521b883e486a9acc04526b1454e28b9152a2a345441c852fd841a4bf29cbc725134f195c3a3410381ba269a07ec0fd02054e56385842f0eed4e269c48874a08715240c99042a35f0cf48d75393836206e42a684cd2723012c263538f831e05c40d9538d82ce148a9c5c011004605fa29ad01d0a6a156c7ac5389a0c60f72246c04b0919440e2a09102a70f012410f41cb82e2072a9c2c0ad02910efe1068209077d300e2058c02a707093c92151318b3215640bd913121594e060ca9066a6ff02d40e9537d80c209029bdc5fd0bf614b29bcc5030922037433987a08827104c5d853778b9a198241bc593106d1bde24886f6a69b164c9a65161a2c221d29bac057004d4dce04281b086c300ac10b41cb83960d829b8c329066e25ba9b7c17703614a2602280a5055a4a241454bc5978a035c4b7536d8a9a06e29b5c27f07e94da62f88218a6cf195c2b75365866e0ca448853638f3240b29b0c1f113814d7e2c9900ea6bb143c334535b8aca16b23d0c6b50f42139a7d4c52f1f52407224bc70d092d4d661568fb6a6af1b9c36b85dea6ab194426d4405880a3b3a9a9c5c30d113d3e2ac8f4e9fd3158424a8509098d3e4e23b8f928b47142424a85610b463fa29a8c70b08861de2078c50d01e14d3e2868668a69b05a441b534b8f3247329a4c7230e4a3092316c5f30c593f1610080531f894a561cb85fb25a50fce1fa929507e54d1e3cf87e2a68b172c2ee86eea68705442778148a683011498651218b86448299fce0d1d360dec6e7486f90de403a99ecfc304814c762e1931ca67717442ed870f25dd4ac62e884770bae11e4958533980ae041a68bcd17090d4cde2e285cd0c5d4cd60248224a667130431943df840608141ef4b0f860e2c3a8fad1f507254cc60508106a65f17142e3873ca65b056c1b7532b8b96176433153298d761bbc2e1870ea64f08ec11e80651f8542b62ac8f4f215a14aa984c4b910e6122a8c4c5c723114356103820b0575341e68390d4a60b1e249844fa38f1e4c1225bc4b71f454c960ad83f0a647056c1dc44eb89d6163a990c5ff04494c7e323865ea63b173432f526d867649b298dc5410a860ee298cc50d09b54c5e2e285d50ddd103e2078417083a25f298ac05701153b0e2e285d50dd9384e30182b3250537467618e1304c634fa683c1a70356341a6e6c1a71bb537061d483708c0308dc1de43ad8c02011c247437786ee37446e083751b990eae1d683ab0aa14c4e15b8664a623171c2ea865ea1ab43546e84dd59baa06946a1530f8c8e0a22886c0eb22194c363018224a617127427f53098e561d5a081c103004d3c762148f1ca60f1bc46e95305885211a2981c42921d912f62fe84bca603125426652ff80b6023a97ec20707214bee21591c4a5f310cc82b52f784de0f72923c8730365205e19483fd0ce6118435a8853102d300e20283ff18053cce9238f3315f94bd6005800d020d3fa62b085091fd14bce21b8f5c9987330c674869b19d94bc67678e6907b23a8a977c4770a2e1542976c0c3018a009a860c55f02e64302974c2ef05da0ef21b0c36125d14bae29e854903654ba60c7815ea5cf14f42a481b4a167150485952e5841a08241dd4e899cfe3a2428f8dc69d173aec22d8e8aa5c74b8c22b845b1cf94b8e75684591ce53cce1ff8f32899b133426385f7091d4b8602b803b011d01f643a906307b501ee03d800100f94b7e1cb83910d7e0dc2789c43d1e2545f60f181e50b0245f286ec50b21b94b762b085090b594b6e0f281e30a8616042d652d9833a11040f2521f8a1a16b429f854309f2162c0ef43178ba6082410585d90d0a0c5a799c3fb08022bca73acf331ce943fe3be90fea2f3051c1a54f51852a487a33ec70b0cf91f7e2fa87de9aa71bec7a84197832e077a1c2c3851aa52b56149917895a72b4c3ae8ad49e6f1df479b44d788e6135a425c1f310951236300848c9feb1c8c7fa48cb8c36232a914c059245147fe32691fe9ef302947bc5163807e087a88ec79722c543ee2b1911ca017067487d42158872402a0ffc1ff042920f6182883c8d1b1b0434652d7832240da295c5590a554b562b29052a2e70e3c8b951ab832a44aa271c66f09c61d8a27ec4fd09f612748d544f38b1e02b427944af80ba12bc24f52d3872e0e4435f86eca5a307240ef52cf832206e47fe9064a59b145c23b856b0dfe1542965c79523994b263c986df0ea54b1e75a8eeb0706387a467c8cf11fd20de3668836a58b42a42914837906e148a961c875258321947e648b9917223f295ec5590b3214b2959c4790bae11dc2e8850d256613e274ec47508ee17442e485610a1e18bc26248b98f2e158c2d985af0afe22e43359109257a1434481866f11ed22e63cb85630b5e15fc2d988b91d3a143495e48cf8cae233a74ec5d70ba23a7434248b98f2e17442e488b9257a4afe8c68630a57b22dc0f5889091731e5c45c8ee51dde38a63518ee89a27344c714826b04c6385245cc8b90bae172432f52bb8dfe1e3471352b988ea176c2e4855f0a5e14b40bd86ee9d3b174437f878d1d394ade2b59088a56b06b42a84ef79dea3a3c34a8ef6a56703dc34384f6a5631a1c27f52af8b1a1d5a45cc7950b3640b47ea88b89d3b3a743b848b9915207a445c4e299aaa395c1248e28a55b34441298e10a557) (ReplayFast.packedGroup 6 0x1634879485781e64b6233cc67910ad32be65f8cbd073a32baa44c6950d4e33aa7edc5651fb5413621e8fca89e7105497b41e3a09a10fc39b854f09e6078aa43c1c90b1d4e362ca938ca1e31bfc8785485802a0322a41c7950b6152062b187970b6551fe37f878b21e142f63cb90bca0f341e480e547d8ad641faa3dc1b1216613047135071a0e2074a8c7c191231d51e620a887520c64bda9fbc1911ffa4fdc83254778546352a38bc5c30c1e1bd438b50b18ace42c2a3ac4150cf21c9c3b3547389de1a2a9f2c19127c94cd63019334a8e3256c3be8b551faa2562a37c551096a06e27eec6ff1fb951b6106820907694ef62f293bc800b183431e82df000920fe7b287e51e0216ec41f546ba4ae06d404954698ac616caa33ceef1cde0b7c7285465888e04143bc85890b1a13fc2a681e6a8c71c0c2b590970e3617d49d65461a7363c3c361858e864b0c949e9545f864e19cc175545d831e05c4804542f86b6108c7ae942f07d93c2678486471f1e0a329b3c79508d14b162a98593258a4d9a619cc331869516e00c801f0211516602d9256a8af06440ef4baf86562ebaa2ac6cd2831514e19a899097eb2fd43398b90a8a33d34572544f8782260aa26c0ad02113d3658e86cd163503067a680c099e7046c08a8cf2a897129c05e54498c4e266aa23c19310c151165aa8627189d37e614e8df8a6ef170c9bb4fad9d863eb2a21cc47188a1b345f1449f8966017424f43618bde0d826afc20904160c6267dccfb024a357a821c195032211227fcc18f208513ae0ed84ea887310e47fc4fab8c6218bc3818faa9dc33b84788cf111dba1a3c76f4ee19dc23b943528ee8a2f704dc0ef4ad5a88645ec56a8e58a887380470f82971bf54b3e75d8e25048e3942869c19103724b3c09d90d2a883003c1b8543f84be094c6f7543d87c24c3a75cceb91b9d42be857837907063822857ce0d06fa3a6a75cd0af1d710dbe0ad8f0f08460dbaa1dc42920ad4ade71385f5256d50e62b586ff03221e2c816857b0afe16042a891091ec6077aa1bc19125a150d638183b8a86706541dc54318b2e269aa17c393285b3d4c232542b9ffe430c01e8184a1d71244875542988621192a13c19d0856431423281e5241e0bdc2a083bca84b15ac0ca8703223a1e5c81688231c4e15ec25894238bea42268b686308d031e343bb90890ee61c7c34085f5204d50862bf902c80fb0d3c03e8fe0a5ef070497b541f8e4a4bda0ddc725037543a639190e889e713cc3bc53e58aca4f949e04ff78e063fdaa0ec067047d506e2e786f490df1c9443754198e4a0d3c43746118eaa1c6438d86112131505e0c980831e5150564388fe0a8273bb4712829b1cdd50462f98718a81f1c8c3be875ea81b0a2c212828c9f0f3e1c41f540b8dfe1ddaa04c3030c2a3da2416c5170a32160c2c2882ca80f3ccc3bc48238aca16ca367c2910cc5120628f848110461b3a924c4b10c65125e0ca8569092d3a9e30a8e238e42090403285509b97492410b4387802a0034047437f870e36fc711837f1c110e1e1c38dcb06fa377a1c3c38706f63a9aa02c015001a022aa01c5ef070e00d410b53e9805a4fa403b5401813a3e9c07187bf0fd54ffe00a800d047e09ec11140058462001413a53fda38e382c26353fb8efe4e728c5c4312315139621a905689c73fec417866f09ca075c27153f9832206e496793f7827a07140ef53f58b9e0dba9e1c50d27854fce0c980ed03bd4fc60d893090cd14fbe0aa816ea7db38946f0837b1d514fae1c68f0ea78b005c00e810882b305640e74e9d884a4f12247c0890682123c2878150891f02247948193031e123c74e92ec891f4d742e585d30022123c044862f25554fa693a81fea7cf016c12147ad8bca129c03d87ad08fd4f9690781e0a7c715ac907c1b9036a015c01e920ea7c300fc9efc5f904494f760558286a48f146c28a81848bb7176c009836f030a42cc1dc41798abe05e492353db8d7e0daa84ac19121294cd61c79334a6430144014811300ed2c3e99082c5161e0aea990c0492642089416085c501560c1c14753a5801a0422904d209274941ee2af907aa47f093491f464f8c9e0a329eccea71c460dd475c44e5905e3fec27253d7885a11a29eac78f23994f4e11582ea893b13dc27d849d020d4f462b5871aa79f01541698230a79b016c04853cb9bfe38441288deca4134f2c904829f1b194f2e15282a11af94e9670f93a5241144be7e1912ea7931cac2cd87870ea94f1e3278288a78b0cec23250df82b205fa866c5150a321bd229cc191219a4f02272c4e709ca14e486f53c381ea487c2be858109f215340ef53c1832207929dfc7370ee14ef6253847ea7770f8478b53b98752197283fd07f276f071496753b58ac61e2c2d74fe58a6e3f92328c65105151c361da83b90e1a4ed28a8d15107294ed692a81b8a7671e3c234419f833e0ee29d8c1950e064b92799c62b0c52409a601cc031e650d9e3838366a5c304d49704f91838a065a068c3a906020f840688f91051d441e2829106a2671df489951258b4244929d7c38b275b1afc37a50e78a7e439a619c6cd18654eae1e68e72a7530f3c1e28c08a1971b1c86553a785824c8415d53a5854635aa9d1c049044d4e86314871ea73f17ec37a539d8e461d1a9cdc51b0a320db241dc6251075138e3b2853909c5)) (q (ReplayFast.packedGroup 6 0x1c4476253a5878e23129a6d2b912054b3620092aea5730644966512383f6220a0c5c18b22463f82957c7270cde1d8a474c8e9033a378a8d6c1f7116d454e23a8013004a14ac95e86e302fd378e3818de2978f158c5e350d38e62434a883c555269914ce3718532a1a707248a9455f8b324ae2299c55f0a65378e2b192ee988710546f14bc98e062f1e0ce92ee97831d3432f4bb98b0a15425dbc581255d2ece621867317612e8e8d490f4972716742964a09817226923cdc2f71ed10d861c183608d97180c9d74677854e49e231cc63b1ea1189602482228a771e4c23744938922124c3cd43df88620f7c29d90d3176a2f2c2b090528a7710d421883df17821df45d98bbd0f2e51a4284868b177219bc77743df886210d45e083df08621df4a6043df885a10c45cb8ba31fc22edc29d843107f2189431c896b07be29ca31cc53b086252fc0d18b9312dd189621886250c72281c7ea8a088c734b545df462597463f84250853b08621894488896d032215943cb90bd28d21604288910128d604040ef462587f22e8c5db94bd07bf141c43a88650b264e5c43c8853106221dc41490630e4e16842a98513038206ec7d083df104a1d1c1ee86b90d9611cc31c809f04ea1fa43f5884909ae124c33b8625220e12b25dbcbb708622eea5dbc431086a3fb45e68ba3239a1dec7f6842d08620fe45cd8bb7140e0644895817b14ee52cc5c84bb7886214ec4b681f514ed2e8e213843117452e966978ba1824233fa5cec0a1235a41725ccc18500164e925c9ca7903ea282246cc17b1fd514ee9e194c3084e10b4218843507f214ec5c98b9d17321c9c3be866f0ec621d443294c5173514ee9e194c311b2109c218843507f214ec3be8bc08a7714ec5d2910510ea21945de8797231a53145d04ba5979a2edc3cb918c8a77062c2ab8ba51782144c2d086fb220a21dc29d849117712e965e4910510ea2194a638ba5298a2f1aa63cfed17792f265e68fed179153163cb90bd0b224aa49cb8b60a98710c4a60cbbf086252fe7ea8bbca1a73f545df48d9886223645015085a11a421246cc8d9296a064421684350aca4cec86948d9a96a10c446c54b5832215ac90e81b8a1a70644895856521a606442b281b9010a44ac96a8427086252d483f8135161e19945b0821f241152f62188a72a97734341278deea97352e46e781ab1a0552e60d381a51a7152de2b281b8a96b4fe48699094a9670704393807ca963104437d90051fc140de8298543206d52b6337908ea9472e0c7ea8b80a86b091c73b539388824f92276c4ed0d154016403818b069e4012299c17b0a654d4ea158365286944be223911f81e64f027b9d11f090e17dc38c4f438f2e11b25bccb791ee644bc9a98b771e8607e45354f43a6a62ddc7a18ac7215625729a9d2d7158e4afc95bc95d03d629aa897cb791ee644bc53592b726a62dc49c981eb25aa15944b08b83170a2b1c5be81910a0a44cc4318fa117021b1ca4087970372130438c53938a12208c3cb8b80a57f4d7495f5353a6a64d744ae535392ba4afe2b2850f01124e4a95bc78f2052463495f512f96f23dcc535912f16ee07e44ae512f9e7e166c2c08089231a2ddc53581ed225e1e2c8558acaa25f1e648618ac7032207840ef80f30895436e3cb92b69ee727d47b98b7703ee29aa811c043204606027b9cb7914d627d45c094810a1e528a4b0cb8112c21df47ea8b829717122486d81b0959b14344114a6d8c824d4c87e4961a95a25847ea8b770f0629b24fdcf73225d2586a568b770f0652c45c58b770f063f544b08b770ef62b348c6943913f52b363c18acca96352b40fc8b76a95b52b45c2877b20524adc95fca6b158e07ac4ae52b7a57640b42bf8fd90dfe4adc95f54ad970a40a49f5c9f514d607a4563505185e24f72406c6fb0e4e41444068766a77b109423653998b2652b235fc6bf27d5194e2bf8652a71708ac1e18e3aa42b10ac92a4fc9885611b242ac18b27311d46218846c87ef0a141fb46dd8b3a145490a86dd10aa1c647e484750bee012c9c587010dfa437c2ef90990ea147ce8f98371072e003c11151c981423c2a6a0c08920ce505c0d8818f239134a601693bc99fb350469482e119f952be71f825d1c5d52b62a98522a81750fc68e514b8dfe502c8a58772a95715fc9da54a99c6236c416e8e58a94f4974993858522115296187925c8913012c2444b8b9faa2e2aa51c1f512b952868e891e70ea527ee4fd8b77294207dc53654a18f062dda4fdcb770f0627ea3a8cf610ea12b360f68acc9e030b7402a8f0101be1efc3f1549f83b602a424ec49d021552760a280cca9370be492054998abe14b2a4bc03b028243d2a4ac39906e1524e01493bc933304a44cc5491938202e448d548f8baa1bd2a46c51f14694ede4d080b9154d3af62ea866692032aac63489031202158c7ea93c318d6317c3c18ebd10ae2f0434583290ce652347ff90d31d0d3af663493c31206240460c948f03ee28eca3e8bf30782524475e8c69120624042b181ed163203cc0fb8a3b03224edc0ef4ebd98be114c5e0844b0d1619cc75e5491a91e4f0c62f90bb17820ca43398461102a1fb40fb8a3b286e034c175822b16b1523e20183fb178242ec6174f2da2163cb2a46c1f71475522e7a38532a1e707e44d245ab8ac214242d591168aef15dc3b34cbda016) (ReplayFast.packedGroup 6 0x27de29e8549036e14544fb8b6b18f6069464b4b6b8a7a15240db851513ee161c28b854707960f4c5b58b8716ee4534a1790030e36118c5c48b731592105c63f4c778a7a15240db8515197e324c63c8f4493d30ad46604127890631f424185490a7a049c0db8c990a2a52340d48cc8824f0e240938cda9093094c1f341278bda00cc65d809b0c76331435c81270f66049405f412788e217e465d82031091001e24185f91976145418f8295000e049c40e822316fe012428f8c74903b02d41604127816a32ec14a831f058214541118b23009209949d78c96800f3324241881d000e0e2464c40078906081c9c68cbb052a27a463e81270066026c1b98cdd198a48f41f386b90fd232d43ff87a70c2a001c80b84a100ed27a6103938d052a17b4019809b0bf209941268c8318ee48f430a87e91e9618c4250847e903b147c0b0853d0a9206dc28a8cc918fa4b3413289e8890732ec103927b05224eec15a938d2802330404d8483103a1f9491e8cdca8034eec93d80331976026ca00523d859e48f2a00c207271a0ad414885ed08e217e41018c99198233741c482cf0c7a331413a86b90fd221267a5884908fe181c2508630a77749ec36380b51976161c2c285470a9215ec1608759286a336c6648c99071233141fa9401077632d41ce8c1717fa1d041ec8ce119a6118c6028a8903f24eec4bf54358a3e14540e88aa4a80317e410385470a92185492a9267105a0c3c1dc50458bf241129fdc5151ea94f662a4853d03714f2e30593cea77b051c0a182bea7070b549c1538d8c1e4e329ddc57b0a7a051c2d653af8a3e2dfa9d2c6cd170d4e3628c85170be644fa9bac13f06914d562bd853d0b5d4d36028811d00ed1fde16987f6a5df00ec28b851b01424dd263fcc9b035231fa966cc99035231f263ccc93035231e295cc53d0b1d37f6270923b1af31f8c3df80e29adb3a146be829d1cb1359e6b3829f05460a546fe4d679ace35b41498d789acf0a5c1508d66a5670a7c1518caaa5633d6499a852ca5230f4c59b46878b861714343528d803600840834eb98f021e0c6394999894a2662278c54509e2163a1c2ceb9070a36fc1c18ddea4632abc3668aaca15f42bc9ec522f832a0eea913c1ed15c5487e00b801d020d48762a583baa42b17d43794f5f8b36485a1f3c63d05be490c7af827487cb0f9c1f24bc582b60602081cbc501aa040a561c2e128010ede23183b68f5b00b43d6490980522b0a189c31312112036208880c978f0a5c5e34f7b855e3dea1b0c25f06c13f763c58fdca41704e48e3514f8aaa4e32891c03f279943a618493baa16b4ac40c5501fa566062a7bbc0f5243d3c66159928491930ae44644ef381624d52328c0b10ca139c61818f690b9a489a71bc563243938be2c9914e9bdb185490a92669bd7064490590a29b9300ec87a43678e720d9a6dac03b014a4a426cac05b293534b622583df08a12f26188922e978f0b3404e926292131db4a394903947e07d455744818bda120247fc8ff12063c6413382651a41240e47f8d1b1c5e09a471f48ff91fe240c12782511a79240e47f8d2d04ae39da47fc24d04aa094c69948f791fe23dc9e5824d04aa381247fc8ff295e09641308e3691ff37b46f582671be523de122824b286923be10591a111d24a34143801b01fe133a476c58f0a920782475c5c5291d23a6105800d004202ac26748e78442087c2e2800d0519231650a89c11436466c51d437b9ce2381c1bd8dc8917f021c0d947f7848a048419c87f70faa1e7478685b5279d22ee1859230917307447bb48b38b8e42d2458c783081243a2455c68328c922362b59100911715047b3452f8a5a0e3c2974883a4122c8a0c5c18b117e22e45e388f29103164c474418b911a2314440818b110607e445848839102448c0fc8db49103062c4459123110207dc441488d918a23f4448888d2052062c45988bb11de07d496b88aa9167062c47b866f11da158c82985c90bae197c00980210192174481486850036467c96b81091d3a022c4678d95024a3562446c8b3111a062c475912303ea2282462c8fd118a239c481902911e5239e2b18bc91faa062c47b85d70ba21d7434288f311fe23b447384270f2e19bc3be90bb1de6106c46b48c591fa407c3ae85631faa2f2447f88e712124ae4203887d1032426c462501f920623f40c588ed2176407a685c26704c2342a95cc9031fea239a90cc66f0df61d7a8e0c627095946b619f93bca03f1bfc8e0901ea33f07248cf51238042006ca1b904d0211062e0c588fc9d8b1e049664db5a246226a6d9c0f328ad36ae29591732579229e6d98db5073a36aa235c43308d5227e21984668317227c479818b0ac61e5c81688230b02229c45c88be914f008400d90c50322440421881df027a04220c5c8a711ee3b1444f88f322a6062c47ac8b703ea22420c5c7970ac6167c00980250042006c85e9053231a160447f88bf243223d480190290a26155424888e712061df40c54ec5913e22e445081e91165227e44f88bf178f07b445b489fa35a227c76248e98d9a3fba44fc40107f623a437f92b9178e227a762d1ad114e23dc2eb85d125721a14762509b878e426a762d2b91faa24249508ec511cd24263c0878312113b167ea88ff269a19bc45b8fe110ea219443e88190ad60644977859727f64e9423086a71d96)))) (q (q (q (ReplayFast.packedGroup 6 0xd4e117935502aa0d4c2f983970a321454925422f812e08ba1d0c2d50eb50d660aa8ca686a71d341cb42cb82aa001c65d82912566191c7d88155012e0a7c656869b19510a0e1518cda84e73284677851f19cd055604b8155045f336c0f3c69519b9055600392051975013e0038cbb009e093412781e7045e0abc0aa422f809e09141268ca483cf013c126809719a21a546674155a3d231ea027ccb5012e001c65d837303ce00bc117804f281218540aa92b304e6096466785eb0d2a1f6464687b5059509ce30a8155195a1a5465541558416146428b8154809f08bc139804f195109ce12c825d199908be0f380071976082c28a822f04e60d4c92a828304f64ffc7a3860319b6337c66a82a3275d0d4e63e826519910a0e28b851b007e48e2139c20b0a32145c32385ff0bbd08be30a822f04ca09a4666422f8c2a08bc640826718f508be30a85c3000e32ec01f8223055e08bc6748267199d08be30a809729110866973912283cf079c30a8c9f04ce325a0f3c373000e32ec10c809703ce31d41328c9683cf082c2c385850a2e146c2a38549007e495402d802706060c04141827b27fe1de40f38c9b0bfe32841518b71158e105c5c242198a2a080c647829f04ba096c64f8c752812484c6448c9d0132045c2f881b7043105563239086812f025c664412784a24f2a04bc0071976193410585470a9208bc1a98291102616dc093830923ae0a2c1f08015012e32646458cd9198a49040178267040a055465a83bb05a601549e5839d11a64d1a093c0071976082c326822f0b6e0d4c1518291024e336c66c827306b1049e0038cbb0416193411785b706a60a442a3853d024e1c741d084828b6f146428b860f0bf2177a1d0c3a119a5120e2a3854904520ef41268b3e824f0e5465a812706b620f21a9c22f000e32ec326820b0a32145c1a9861b060a177c10e86031196411c8eb4353845e001c65d864d0416146428b83530bbe08742fc827716450d4e3078277045e2c8c0038cbb055e197213bc24d04ce32da117c0071976082c18f80b504ee0a441cb82c50b7a181c30d822f0722001c65d837307c2120c1a98ca689071f447b28cb519a60d56168923e845f0c7c0038cbb041619341cb822f04ee02d416285bd0c3623dc303829106e622ec65383530fa23d9464593cf19690b2e04c8117017d09de0038cbb0c9a082c18f8391072e049c1ad883d045e002414f8ca6845f146428b9146824f146428d85470a92475c1b8830506120ef2004c8f71645001e64c80b519920024003829504da0c7c1b98127072e0aec653896106a61f443f28ce1045e336c139c6410bf61d34330422f852a026c31c9263178e0b2c1174127816a3324004820d000e09b418f838b024e0b049c6853d0a8e1c7428a8cdf27f6336466a826716b5049e004838b052a09b428a85470a7a337c9fd8cd50a3e049c38e8b86845f334c65a93b91915080e018802f191d06de3ec87b5017d013e1338ca480130024662400780120a5404d8007198e08bc64a40078406013c1c58295013609b428a8cb519ba337c664824d036e0f9c66c8c7d000e484c66a4203852a026c1018c8f195a08be01783548407013c1b9800904060a5404d8cc71962328c91e82452501080e14a803104061f441a987b30421080e14a809b0a32146c7b287e5247a334465c825905923d4413985bb07ae5254117404f993200246628373009e080c14a809b19ba3324653923d1f3a0d4a101c38b19bd013e1368515036e013c66c80071eaa3352027c009036e00bc14a809b06e60d5410482950136146428b8cd1195a33ac1a986150fa21f9402786370c76177c2f98cec809f09dc13a83d70596013a0dbc69b19b9013e28c851b198e37046724009993206dc01882950136080c1b981550b7e002491e87e90fd61f543ff82110432097412285b70b720d5c3cf8399009e32cc9358ccc801316fc0db800900620a5404d837309061ece1228cb2801316fc00483d9199616fc0db8031052a026c1b98cd10f66120e241922c8f670c3c30d825b24aa31ea2dfc1b700620a5404d837306a6120e24187d88b7b146428b9140836f329c664800907b20d3414a826d063e02d428c85170a9214f410385bf0b7a1ecc1ca8cd319ba180c187861b0bbe495432081b7259a0b044f847b3859a33745e48c8a8cbb33643538cda8b7b332414a809b06e616f41648c91005e22e40d381d10f661f049f745bd99920d342a38549077616fc65a85bd073a0a54136831f016a326416081d114d116f61ce820706e6146428b85ff19ba19042ef86070cba1f743fe87e71ea216f41ab815519311d6e306822e8cbb09341ce822e8b7f026c14a923d0fd61ed432e435586aa48f21acc6ad19c100260048c97052a026c01785bf02aa00bc14a809b06e60d642de827706ab120c3f54009852a026c1b9800906aa1ebc32ecc99005e22e21aac7e50eb609dc13991550b7a0b241aa835907320554644865d192100260048cdc8b7f2004241c7b511710d4e01882590421002664c809b052a48f43f487ff04060dcc017815506a60d641cc839d0b7e0024027869b19b249ac65a41278906049c29e85490bf20a441118049036e14544f4851f19924b340e889c293d317e411180491931049e00384830d8e17e4103812713d2088c591804918ee27dc5b5c51f1931) (ReplayFast.packedGroup 6 0x333e88584ce999b01249b94ccb8b364ae48294cc7879648025c7cb8f14de059c4ff4c759ace31d265fc1c10e4e09bc20a938922b532e601f927b22e21c6263acc7519720a946fc4cb99ad20a6c6b94cb7801e033a659c3751d5532c638183bc995b3f0c8b688f6995700348e94ca58ad640fa5c4c5bd21be461a593c61524aa2c9a445c88b20912c9e0ca90c31e5218ca533c26d05d129760bd81b094b7015c0858109038e4314a0247679f8649522d1c68710b21a2c34385a28b5732948148a5b06760d0418f8a5d1956064496b92d50aca44ac593910114ce15ec2c090c51922077c705846300ae208c92b850128e616ac26084b3171215445ac86f90ce22d5438c838f0586195465688790ece503c3938b48995b214c359877d16ad299e2b29101032244ac81685ad08c64f0400d8a6728b532ae4f3895503ea298252ec42d20d242f45aa401ba7ca159400d80130316440452e85ac94b7296c652c34112aa329455e4b4ba39a061252dcb4b08c60cec1a091cd14b6208c81681910aca160489581df03720564533c03d00ae2976284808e94b72cd45a58435085a109c1a08cab14b6278c0fa8a5c94b70d045a58427085a10d459a8cab07be0fe452d89b313de2784338880c94b707d452d8a670df619c439390050ecd32aea38895112b6253ca58890e9953173c7c14ca583d629820cfc23d047e1c2c0cf4b4b88d22d063cb8b549677012499685c704492cc6206900c87073ab470c8b3107060e047698f491bad2cc67568e1906ea3a7a55bc94d14b207ac55b4b29956e277c0f48a58964f2cec5938b2908222cc259dcb3b082a10345a04b3b9676106c5a54ca3a18a16048164ab99572328c4e54ab995723286651890e957307bc65045b7957216dc5934ca3994607bc0f48924994724e40fa8a44994307ac4d94bc1858a0aec23785fb0c8e2f0264fc35b046e0ed264ecc9d04be09947024c9d9cee096c7084c9b8b5a16c42b187989733418c0dd46c186d64f6c36093d082b34f145cc40a98b0e056405180a90291325e2b29100992b1e3c23747858e561e143ab4c93832206ca648c3df218931d66b38e071cb60a646bf482193f60eea32cc5e918ea208432c4c8f83062f141c941cd8516194414481cd0b1d323697c943b051132266cf82551b39320e6f98e55054a35ba640cb3f07a60f1c50b4c7f879a0c8c2304c7b884e11a263cd2bd1eb63d3a63bc30b00ae13bc09e8b8898eb17a4019847e971302ac0844b3f93d62d3c1e48b3e8fb701cc3ed9242970f179c1318f0c96e718f416f827496b7170c9394ab58aa215ec09f85ac955b00a47e246c5826e41721b1c3630d8928f60f48a6e93ef15440eec05f03b91dbe2fc862e8c77159c26344858dd64072101c33f02a1029e2bf93b5014e1dbc10193d50305120e95e84850a21080e10180a7205227dc3b784830e661cac2bf863b155a51440f48a3c955b15fc31d86f1147a05946ef420393ee1dbc24182030e561474366816d030652ac3788dde8e6b1ccc39a9015234d0dfe37a837e952f0afc00449f7814e40a43b784830afe283c0f489f6950f42f450848bb9176273a534c385265a42ba3a0cd4f1aa21d046a549f7a76a2b924f8c559236527a600590ee91a707a40f58912917707d449e47f583ea25123b7c57f0ede029a16cc2d91a39029ea5580a68f6747340c1476b82da059451345bd801a43222c6d23303ea07ac4ea40a7814e30f2241c58d090615fc3c7902d276a27122c6c0a7153216340538483284226f22c6c0a7090626f453e8737151e16343b587b30e6e1ccc2de836a8f673f445439185218a2932241d4ab15021cac3d986f103462ab491884828f674f540538a988cbb05a454b43538a86197484042038e560d4c101857f205a080c39580a70fea1e2c623476f8f1e40b23b4c5f70bea14b2101c8bb0ed21e3c9ca82030ede1ecc395857f276a4f540c186f111a6270e1e28c1a91a705940f48f4d1ba522ee101876f014e1cac0f48b0884071dbc3d980a720521cac39b8c230e661634805836b18124ea4101476f8e5615fc9da8a3e8ed315fc39587690ede40b451c480183d22bea3b7c769239a1da42bf81a303061ecc0b2876f014e1cac9da8469100122e60fa81e9128d200637894431bbd1fd63c794208f83003c04747b38afe4ed43958bf6814f163405387b30f821dac86247c1a842029e053857f0f824ed454047c18afe4ed405381f714211ecea5580a71502029c913479f8dfe158c87d865d8bea1c7a241c51d0306377c0b69196814f1cdca55865d014e1ccc2c6900b06d62a4c1178a8a814f1cdc399858d20160dac2bf848308a6029c74d81f7143a0d3c50b465da95619743adc1ed16291976a558aa685b30b64724463b8ab23ea231cc71d27c20e122f5c597038241c47d045bf8f1647322dec7370e6615ac0ca8fd1265a06d22dcc1ed15f5145e16e82e11c99120e0c8902d0ed607821acc80b10290d4e2bf93b5155d0b661318dee859744cca56422f8782080e1a78e9a82ab060c8964097860e4f72027c5470a920ee2003c155012e001c65d820b0a32145c2a28547045e191c1a9804f072203443108482809f0d4c04b804f19ca1a6c671404f812e013c16c8cdc809f0dcc027815504060b2c1ac82110fa61fd418f92e31f0916de598841d1569120e2ef85fb072d)) (q (ReplayFast.packedGroup 6 0x1cf60f48aa48db3065497446bd9faa31822bac565222a213c01e91aa864715d41918bba8aeb12ac42b85748a5f19bc271908e86470c8c2978a34864707ec0f8899f06462c4a297c3290ce214bc2bacb130a6b07b455243238ce223ec47c8aa503ee28d42b28535063e0c8c5dd80f327f24252191c32316a514d655281f7146a14be3bf87230a5e1d8c43e909f0efe1c8c297876310ea2194831856511f623e429a8575154a30a40fc8fe7133e304c83f83c117d915d62b288fb11f216b42c88aa5201e07e40dd899f06f241fc5f645358aca23ec47c93f9095712ac4cf452f87f210047e58c28895707e455243af8b36520a1c6c30d1ed100269ae85590b3200240bac52f0a6900269ae8fed0c6615d425593d5203e19a48e692cb00120cfc231813f028e05141a0866502ea0e3410484cf27d61aec1d78b548d773b8c70e82a51b150ebe3198635075e098433cc2631a710ebe1d78d9f03ae383a1d7c26b1a1e075c67c438da6ba3fb40048669028e0d041d7935d1fda473400484630cd204fc0a3814525960d0433293d5203e12ac19f817523c2082c26789a70c660e3431a867904c2098c1258d1a8cf332240eb8d0f1c1d0e3664191d5255905d633286690a1a16649ae8515001a0e341d791e11de60a1c1458f350b1e17142ea83e918f205d437743af8c662c8c59291fc871b002c33285590a2a4c9c40d823f23c23f0c5b283af02eb05f41c84009a6ba3fb42cc92cb0ab2002443991a902920e3433c82c502ea0aea33cc6330cca39c463a8b23164a32746998d3d04b234421c6c5990ab2002443991a926ba3fb431992cb1a1202a670380a9058a05d69bd931e815319944414009a6ba3fb431985752596002400c85cb0412082c2ec80910cbe0af433c4009a6ba42b40548fed0c6615d49ea92cb0cd205d41c6814323ee024402d805d1e7a1aec98e82c5241200221c6c17526ba42b40548fed0c6615d425586690a1a4f5496585590a2a0e3436c846516524c9c35e843100ca45d233cc0090ed61fec90444af9de60f921c6c6330ab2145489093291c46342459b4175a6ba42b405485750b3219a428692cb1fda14542578175262e19e20bad3d5203e12bc39e935d215a02a47f686330cd2143496585590a2a05d41c684650856108c4138829178204e406192ed10ba487403448298cca00243b5928724111cf69ae90ad01523fb43198575259619a42ac85150286024400a805b10ce1c1c377838d076a23dc5e08e070856108c14344af8cd214349ea85990b8a02a437585c726ba42b42ba92cb0a2a2e2439e842308c902a62cc93d5203e19a428692cb0ab24d7428a8f4f0a5a31e402585c50b9612bc4148c71285e4cbc73780a90b1e136c05193849cdf10b48514c718ab212bc9ea935d18f2170c2e38fed0c6614543878e23165334244d3cfed16a920a6257855926ba31e42e385c31fda18cc25593d50a2a20a43878e2311fe2cd2414c4af0ab216649ae8c7926f6171c2e285c30a5a3d3c0258fed0c6615d425586690a1a4f54965851502fe437c5c4801720061cf441491af047e3424594482996ca409490444af8cd214349ea859926ba31e42e185c50ab2172c2e3852d1e9e012c2ba901f25963fb48fb8091095e3cf400a80170e1e136c42791b30a2a50bc99791ec904f0ec41d989fa8a5f3d6429746bd93f63f0c38746798d7a2e222bad35d1fda12ac8988bee895712ac7f693d518d112ae7f686690a1a12ac62d456d8e463fc443a88650e8d12ae2ac91cd0cd24f5480f935d1fda4b2c1b98e5b0cf24fe473b87230a021dec3378c4f162a124420f8bbd0956305437d921920b221d42ba856d10ca269c5c08fed0ab2473433493d5203e4d7496583731cb64fe458a841d1cee1c8c3bd807d1d3a30aa255cfed239a1dec33485011cee4d7462784910ab216649ea901f25960dcc72d867927f22c5488a8aa700d62d542cb862709c6209c43184ab1f9a11ec36394988cf339dc39186690a0247343bd8fed26ba3a7c7558c4f146e12447698c2b10522c5442b920d177a034c20a8678905339bc43b882918e22d52769cfed1d3e3f9c58a8a3703d22a9a20fc41f01ba19e2755cfed0cd2143462d4e9f8cd214347f6935d239a1dec2808e7718b61c8c3378c15189e28dc37d84910aae15c682c857121ed39de9658fed18cd39be20b92ae98e3155c03891c094872c840f48a42979f39bc6388673179d39be338925e8a6b470c958930d0a69396e2e5934518f1324e1a0842708c913c62b28c9280c7018c2a2858f09e25132708c20b041a10941f646c386da0da49cd86c3290d381e8bb82bb1645381602293de9bf34e945b349bd849638ea3b5cd0915aa2c8a32ec76b0cba26f26f9cd631bb60a746e24ded9aa238941318ee69ba7364c776829d1cdd1b4636887529b8336741e783cd13d53676508929117c5007600e91ce9aff16041fa4d738a2a46a47cf46bb8d761c3a6b7d25924a605226b6c00b002a033a6b4ce6b05b636ba6b3c61526f9353e7398d8305463ad2677c0a51f5e193c3ab4ce5814a3392676c0a5051933ae055814c99d30294a064ce7a61e4f1c3ab46d58b3a1cb436a8754996f0044011818125f90a566b68cb719ce0a546c64ce79cd232de15182971aed007600e8cb699cb00ec0674ce385a638b2668cded077506be0d792472569) (ReplayFast.packedGroup 6 0x13f4335876310ea1f1483181d307ba02d413680b2904307b45868b11157a154c31385031d8a12b687284ac9037205c5f5901f08a64f0c40d840114022cd42e9c1912786407c2b5947d2202174c10485d913ce1a1429c81df1abe16040a38c9a90374f0c3bf8bfd11023fd4203887d166a2064a3e909b1181188e9e181910ad61c0c40d8fff285642ac28d815b1041137e244887103ee28e40fb8a1b03da07dc4eb840103821dfc39185a10ac6165428993c30c3e1c0c0ce8bb911620ca4338887510f2418c43288250fde214c0dd8845069a1b1c51983bb0e3a08a431182eb09be1ad230fc4010efe28547fa887d1032187a5dcc857140521c606d81f703da24044ee47ed888240022bcc71b1f1a1c7a244c0db0a3a07b43f6856b10e21c0c7f393b121861224042807f07f210dc80f8b1716322804391877f15b222c443a886528622b1c2bc8ae290e31fb40f68bb918b631ac58b901f08a614e47e5925907f2279c3c08bf1177e305c5ab8d5310e231fa62dcbb903da42ec58b4bb98fda07b440b8bb9152d2fae0f68a978efe2bb455e8ff5080e2a5a5dcd01f08a64f0c85d85391f9649641fc89e714022cd6391877f17d62cd45e89219152f21c484d4a018efe16543668fe51099279e2b5947d215644042e585d3040e082c2ec813b25c2197c3188c75152d205e0f6890116311fb60f681f70fda3f9c4eb47ed83da07dc51c8a3b13ae42ec2cfc59f0efe280c458887d1032285430fd09b13cd167e2048407140115e67c4819506b6072c1dd802724aa09fc30f8bb907e9148e8b5852288071c0c0ca946307710ff60e0945481b7036c64483fd0eb6159495181950e164b9422293e487fb322484983fd0806036c3c181f91355100e1fe877b1912036c81688230b02100c2b28191205d100e3c181ed16390ff606d8c1503f2036c4d08d2501b62d541e38c890806064471983fd213620545de822b18ce1fb49e18b550b2a144c6158c5b03821c942cf945f0af2034c26f81df102e160479f9444965f0ca41998b2e9a4b036c0f681f919122c548978447112622549f2440381b61d6a1fec3fd17fe100c5d34d1186520cdc4b64cf98a3a1cfc36693069913036c641c1f7146d1bde28186f698e307e448e45c18b821e8a632c16714212e3e0b68b8e87fb0ff41fd8b9a9157111c45591a10316333a455c447115604142a781e498c736c48108e5898c307b449e4c5980760e1c0644c3b844a0afa517c2bd26820b0241dc4b113f5036e41d80da914b173c62c479f8f161e7a435c6830316405241dc83b03f221ac451c1ed128521ae37f878b0ad61c7c3cf902d231a15fc7ec863090771e2c2b586ff032250e4411902d0af6154425890e6905f409c8844521888e203a273c58703bd13562c081de81b7036c0b144d393b607ac48f416b83ee07e448f416383ee07e448d40db987651fc7ea878b278646347ee8447088a07dc06d87831471036e3c585630b6614049da857f03ee3f741fc8a1b03821e2c884866b0b2a43ec3638c6102c605ac2898a391406285451988a5114628bc392935f10de0ca42cf85530922218c436886b06a220bc2bc883910a6139c26984d50a421ad406d847d1075318651c8a2f26be42a49cc4c598baa1a22626c6270d6930ee0fb81ed13ad1b7e36f90fa963744d40808026933f267c42b8b1a985303b40344c1389de34925f6cf6504012f06286814e8e0f1c1c1dc4bbb828e208a1fbcf2f07ee177a5cccb9910e92e26042936e96ff3f8c8a245898b12162c7924b538a1a51a2594c00b29092c4e28485b2954b10c4082917c946b1bfc9089148934f15f42c4875491f70f7c8be46f58e321bf437a48f98df615c2441c6991d05107e20f839490e710b4232486787be4f022bac42d28da15d23a1c1c10b2e1d0a427d479228920a63cb846e86b30fec1a7846106b20f6a40dd3b1254251f2407d1a1221607923d0c5d9004d1dae04486308e874e5c407941e8def037437b473d9ffe4c8ca1546bd886e122229ac5f90c061c72255c4ff031512260ca8ff726a50c8e082818a832f065c191878b18c10c8e0cb832318761e5c630441f82c24dfc16043238d7a318c63283231826101c7fa887d1032065c3bd909b16a5065e2448a350ed6065ca408c60832f107c5898489146a065c5dd83df22fa03cc29a41978a021af4631841f162640a4632877d091228d416386710956467c8be8c29085a4514609887710f220144298855032e1a2c9e1899f0e862dfc0d3c5ab08dd065e20f8b130d7a318c8148c650efa122451a8ecb034e06ac6308de91ab642f401e8581032e0602255c41f16261af4631902918ca1df433882c728e6122451a8ecb0356356c09e85348913107c58986bd18c640b40c888230b02077c0f08489205232442188c6528e619c43be8eee8913107c589902d0b0206440ef80d3104614042b286bd18c623ec47c8c3b0f0612ac9e1918d27ee03cc09f8c59189a06cc5dd84910ce6122419487a11d1a129c69a44ab895630ea29ac81b133d107e20f8829133d107e630884f0a6a30ec39e8a350d7a318c85e879728d2436c2c8918d0a0214346328c4d18b21c8c248841f17760cfc23684251852138c431939725522dfa427c73d146a14d461d86bd18c63184414899f21b61df4632482983d62a9240dc1f515491dae61d81f71549))) (q (q (ReplayFast.packedGroup 6 0x304460683330c4e0b2a28bc7231fea01f443e87a1168913b6001819681b7065c4eb86690a0247343bd8599276a3f542b1851d0b3e1c0c06d84ed122e247c9b289111242165c338914510ea21e443288531f9a432c35a44ed8e06067479e8599276a19a427691cd0ef614547ea856327864d744fd8a3b14721c8c5018a1b06521024338914503823a1c43a813f20c636f428b83dc81b716649da915310ae110406d89171242243c4898401079a3ab22cfc51d1faa16649da8a3b1472187c50d451d8a3a3f9c2cc93b51faa28ec2cf8a388a3b3f9c2cc93b522a63f5485d843d1e2642e443f891f122a24848d0819b01f2165c7f7851d0d8e27c21acc1c10e4a0d623d0c81921351ace2cc85151e7e4d3c4fd4367886e51b41b343f78b323d3c4f891b502ae0eea1b3c367086e4bcc64f82391f120fda2e9c791239914ce3c586ff0ac648447af43f786b64bcc21b820907ed137e2b586e302f614cc0d890b309bd0efe221935128da21aa04fc1910b3205e433488d90a2a158c3818de327623ffc8618f3d02e6027c25989fb093e4fd41dd417d8322378c9d8939281b71c0c0ce8441077e1b8c06d817d1e9d14762ae86e320f113f67ac82be89bf3afc38e4407880e0e6451c88d909fa466c4108b38877306447fe81c90e620ee49f9858f0f42136a174d3b12542216a076cbbf182e08ac5ab40db833a1c0c114400381da036c00181f70f021dec52090911d7108560fb8c7081db03b42e98003042a0ba43ff8b2f08c32d541e68461102a3fec615914517790ba641984df042b03b42e98003042a07b458a8fe7177a0bac60a421590664134001875a81db000c5f781ed03f2174c001859508a60854174859b106615942d68501108a1ffc076894512da34444c581910ce245140e0872710ea21e43e2906310a60f7497b86b304da257c32a81b502c2074c1a4881c81db000c2e988450ffe0ba42cd88330aca16b40f680db1e7e2c5480f856508a62d54597863301da445483f81470412081c47b40ed889614e48d080ed027a04fc92c851d040e34c2422c83309bf07b40fc85d30006137c4498895128a262c9c98401130620845aa44df83da000c58a88330ba6000c88f885716aa0fe4615882118290ba60f68003162a000c174883303f2036c26f46bd89aa16b226fc1910aca114c3cc902d1046160486281df0896445409e89a085d3000c0f68b15106607e400180db08a61e6481685811b66268210ac1ed03f207dc2e98003108a28dc4388b1509be166c2b285ad0a021cc410a81c9286e064435e80d312da34444c186711aa621e43f7885305d21acc136865507ea4a6c78d4871a09a2c52422c83303da000c06d84530f322c54816857f03f2000c35e89a089bf0fe47e584de906707dc0018a3690373fec86747ff881210045d346c982da319235ec1cb286e072407692970a3918fe0c591a48a3b06447fe93c3031614722e9c00301b631a228ed065004e05dc27844df8812102c56d44d982ee086c1c844d78b720ef2268c409080e259204fc191226a2c6c04f80268913154c42640039faa000a1edc51d171d0ee607a943685d710243c083291aa60f0484e42378b720eea114c44107720ef41ae82371e5905ae203840112f9058e0c9807f0371000e0b1848901b61654289800309ae4dc40b584d909be07e439384010f0216840e0856308a6225c44c896f0ce2451443a887903da1f1483188250fde251c1ee83db09a20644136834d20124f948808161089600f40e98703016a0eec114805b05d6034c0ef88332071137e0fc89ae89b307e44c644d78006058c24480db02d607e41abc9af131a225c44c8357130a4e4c2e9435788021e047f0887d1032426c4ac400383f2137c3c181630ac6122406d800309b226240f6835709ae21d48a2896a89af0654381840120c621940dd8845069a1b1c4aa83ba86af13642b184530896250c29c90c503222244447920e8007122435e800327624a849c988a280071af426f8163091207b44a18871080228043c1800312e620844a640038322100416387830ac63fac0b8910102c205dc0018875219e220437c80ff013f139ca234003880228040e087230b421e0c2ca85130f8a418c432882503a606ec1ee8845272e027c31f86c904ea1fa43f587ff0f6a135c05f8ec5000621f41ab8819103522067fa8ec5110e222489b898090e31e0c4be84071fea21f440c909b12a11af624484d882c7058c24481f91345174e0f6894682c7058c24484df03f2174c4f386bd10e210245008c608d7b220428e86bc910307b449f88811279279e7e583f9140225d22e9c5630ba61c0c0ca8fe706b63fdc1dd843710e222c443a8865108a1b1c4aacb270e3921c60f6893a8ba7228c3c1904d1f960fe42e9887d103225fc40dd09b12a9174e7fa88b112c916e62a88fc32839137e24480db21e5058e244816289b307dc48d448981b6147424484df09b216e431181ed162d16e62e98c03103616e40f68ac115e21e04410d4152135206e0f68b208ba7114c9e185d318d61e0427e8c17102f466c5f844fd8f0230c45a48c010cde0ccc1e384070df64a3c23044d989be122406d851d03da205c40d819527623ffc861906702c2188c57b8401140201ac3bf872303da407c2ca84531042143464d858109b2496c57144d983820214832910d09b2) (ReplayFast.packedGroup 6 0x284c5158a0d145a27542cb8723087a42e48d080d3020a289406d8a270d9a027c7e640db8b2e166433489f10a021b1c7e690ff10c5027e7f1921880fb01f41ed80db038a027c012942515c9027e0018ae1013e2f8a0e2c1c5004a509458a4025832a10b42ba8de30abe00920e2c1950aca000c0e28af515ae2c2c226841519a62c1c38184d6838b000c04f8c47013e14c40e2409f832a159404f453180062eb46108415081a4d2c622440d909a38bc29b881b10c507160ca85650006312404fc703013e3ffca15851b02b608da06dc00301b628344e790030b022a1a06dc3db0a2e07144ed89dd139a274c4ec911d0d8e2dfc06d41c5a00616040e290bd081a28fc85e8597143a281c8a2887510ca3f3471786c713e2065a206d0030b0242f452043db9fce06f421184690f2e2c520decfe702e7000c580407d82e601f41ed840d08a206f47f98aee837b10340de8ad315c6466c2988afa837b2c845798adf15ce2bf42cb916f0382506436681bd163d1036206859f182e2f442cb8723182a3fac3cb8fed02c2328c0cb883707f20f7c36685372586457a2cfc40d0b3e120c5f7459fa336167c6168531a336165c2989105032e21d436692c08b3f06441fc841b218a4f045d388d711aa4f8a298cfed1855103660c834f97e631ac0c885970a42065c3668c2f03820d3c43783f9081a43149e088d7179a236c9f145219fda31a21edc17307b513f64e889dd139e466c4e943db918a283a0decfed032d01f600183db00fa2bac57a8b0b23362b8203ec5650896000c9e090c50b0206f42c581c50b5a1b0ca3984fd00fa19c4768841508362fea03ecb95173e01f45c644fd88962ec45f38c0b166230921edc00314322834509919b145905ce0b983db25ae2c54241c5650f2e3aec2378ce10b564c9c9678e5104aa094c77393e11aa111d62318e7287b705cc1ed89d9139e1e5c7f6815582aa065a1edd19f147628dca4087971fda51cc77781970306378433883da82e7000c58080030a2e3f2ca1b83f902e64f0c61f859718821c8c290887510ca3f343a386c70caa13f423a41738006147461f8fcb07f2000c2cb87230a4221d443287471f9a1954363817308eb2f7c366819682e70644a1b8fcb0b3219a40bc8f4f293205cc23a920b09064b7458d85cb18f1120e2cc81790cd214542578483069230ea290c723220a1d8c3388b948a3b000c62045178006288a27ec5150b3219a4a4c935d095e04fc09c84fc89db062c07a90b486bb05c41ae8fce89d7007c8ed44d58ed218ba138c72904e20f72268c595032d12de220946d06474f0419193e4895741a49b1449f89aa40b2249c0470191120601b848080fb1c9c03e409f9fce027a23cc4531b8111de38186d888e7114c64044618f0e222a222c3891675101e0158b8687f704d46e443538a9e0d4a1dcc047096d0dae17f813f20d50d668f9836a804b00942ed435788e6124a174c56928dd08be37f8680842b11d46a041f98dfe501a03ec41100f907de04e8f0083db46243a941e38b16527a0e4cdd903a2362a06dc5971f9a3e8457e40639f0236aa001c003032e018c33481ed0b32156406d8b150392064483d817b03661bac984852a8393036c641406381b62fbc06d81f7239a1dec1ac855903c6412c17481f906ae018c05683fb032230ac99d8669233624149fc40ad943a28448cd8a4080c7156482586690b32145439890d30392163c51b8fcb209a0644a1b8179015a13ac26d85cd0baa1c3c2a88063093e43041dc41e381b62fbc06d81e306ae0ba40fb8359045e16640c881790abe08549ae8ffd1cb6216a117ca1d142246dc11741e388a6473406d879903da166428a81e316290d6617480db1829085606d82e903f2513c10a81ed128a06444498983112a47343bd845313561e647198521131634441ac41e38392078a174c0db00060ba420381f903da267a203c59905d2036c1ab819d0882215c0fc821525b246840bc8893112a442a1fdc0db13410d5e06d875a85d3000c0cb85990ab216bc2d681ed05d2036c22983fb033a1e64385900b197a111479e81c703ca0d5c60943fb81b62c521abc445033a3cfc65e8f6303c90ba6001819701b6320c83680db0eb614c42cd90911f7a1dec0fc85590b5a145406d82e9135a24145e689071eee4d746f593f70d1631bc4138b5f256218cc3398d1285d3036c7f387ff165e11845f7417588ee11e4255416b8e6a1dd206dc1ed03f207dc00180db09da05ac4a180a91faa0ba458b40a9a6ba4d3c2cc86690a2a3f542b18703032a430c79e8143028e05d424f8cad01510ba62cc93b5152e2c62165d34f09be19a42b18703032a3ffc86186b31e7a0ef41dd849f086e173c996416b82d607dc16591cd0ef616649da84df0cd207e422982e906ae027c225853909a251cc768867112ca259c8cd896286af3f9c0fc81f7059605ac17484df12ea25ac175897e85d316649da89a482d707e40fb82cb02fa25fc7ea8599276a41341ab84df239a1dec0be82e902d63fd443e8819213625448cd894c85d3165c4bd8987131e0f040e083fb069e50643638f4f012a3a6a165c59903224ed4334856308a63ff417482cb1c0614e2165d11f07f236cc0de84df0b3206447fe82e921763f549a791cd0ef64ed448082cb080e305a165c19126ba4d3c3348501239a1dec59a8517167a)) (q (ReplayFast.packedGroup 6 0x199406791e12412082c1a182ef1bd50f6e0c882910cca03341b491e124123634105834705de233c40743c58cca376a1b4c003017226421a7ce211b1e0a6473540db80fa036c28e8a3b18d207ac5f98fed032e4b544d292bf18d605b436692c518a5036e5f9807d0522147406d834f0f2e3fb40cb816d147650943608ebb1bc23aa41bc83751de245cc712434f8a3a0d3c0cb8a3b25aa1bc463992d50c3e0a4432b86651dd50d3e06d851d14822c7c96a85990abe06442ba8179069e10c48d0880f06d2081c9a290ae869f4b541a78c1c81b7147451d92d7163101f603e81e901b50e961e28c1c835f0c9c74140db80fa036c39f94a302aa1e5496a81af2552234a0d7c79525aa17aa0aacfd50379036e03e80db074a05542418fed032e06bc5c18b790aa621345b241af9fda15943cb83f7035e07ac1ed852108db305c8cd8c2c87b706bc7f68197037e148c4ba83db10ea41845e843db8f2e0d0423683f90e4642f42c894810aca418c43283db0e8e1b1c32a8bd90e321c6c1ee910304da4f849de4523909a1b3429b83db030e218c7fd906117f9120e03e8483032e16543408b8316f237e42a983db109a148c43181611ff646ac8308b628d03065c2b286812356445401e818502b607ac3598c6717de213436685370aa6061c61392bf13151ace0ca85651d3a108c38646818d02319a290c52117ad1a060cb81eb17de2134366855307b6218c7fd906113064afc607448380fa103e004840383d626820aac0db08063fb43cb8155141d100e50880db03d6100c0cb86f10306449c51f4403801224721d2cbf300fa036c63485630f2e28ec8e681eb07ee0e945c243f7832a1c0c88a840328c6334484b43a5835e31ac3cb91cd032e40b42c881bf0d9a0e941a0846d07f230bca0c8c18874b261c4c7840f283106be74e848281b7000c5ef800316ee036c0de8517032a1c0c2b183a51ffe430ca158cab007a06bc28d815b20e60eec7e18237071a0c3c18082f5274e03248338143104e326c2be84fa874b02a41bec00303d6264206dc0db0006301400183c31699036e001851d0a2e036c20e8c0481b7000c61f81eb00063014001818d20c21bec43a887710ca20141ed83a50d8e1b341be8991032e16649a7935d293230e463c8f590cde170c2e286851c2901f603e80db07ee1e549658555834615522f5d2cb02a90fde06d800307ee3f545f143f781b601f40d1800302ca0fdc61e45898ce219bc5d54571800607d44a043f78f221b740c18de081b701f41fb80da874f21dc40283a68aaf197c95344fd8ce639321fbc4fd07ed15560cb8183096513f60d18fed030613f2290c81717b513f63cb8fed032e12ce0b38de087ef0fdc57283f7163a05941fb85970966065ca2885550a462c7a259c3f700121fd2255c1f512e90fde5f783f7170605940d181f5096610b47f38c730956060c4d58c352786215c636868b179619bc62144b398e6122464989aa895700244d544899836466c61a43f783ea0fdc206c723220e065c00489a087ef068c1fb8197030644a21fbc0091349036e03e83f701b50c5e281831687ef000c580800307ee2f7a18bc5570df60c5a1fbc00307ee30fc28e8723220e065a1fbc3f7000630fa1fbc599000612ac0fa84890a3a000c1fb840d000630e21fbc6690a021c0c0ce87230b2e14542b181a309ba44cc4fd88630e8a1b1c1fb44ab8a3a166400181f507fa122679f899087fb000c61b800307fa10369e1899087fb000c334850118720c8e2ab8723000619bc24888f918090c5e33784910ae1036e03e800303464d2c0cb818328861bc40b38dde80fb036c03e42cb864e4f4a0e2c33b2851036e7ea80db25aa06f60018c3c81b7145c3ca90530ab2065c0c186c91bc101f603e8b8300062ddc06d82c7038a1e5c0de91cd205a16045bc8c91059507164fc8acb00062ddc5bc84a1209a009421891a106d22c943198323118e3a8206dc07d1706000c5bb80db0f2e06f48e68b790596065c96b81c50cca154c776884d23790b2e5628acf09122b220dec00316ee27f44f98fed16f212240cb40db81b627e45658b79170606f40cb8553038a21345b341c580062ddc012834f16dd06f65b3800316ee00940de8b7523362db20dec0030a422dda06dc00316ee27e496b8aca80fb01f40e281bd062e036c19d87971f91036e381800301b6275457a8ae116122c2c0ca82cb160a10341fc873c8597065438185630a2a3cf48618fff059619a4a2384b324ad036e381800310ae0674220817d143228ac5068a2d1232036c51381830cba1b342f5812b022a0ef46e382f71b35036e001817d08824b648d080d3020a036c5124317a4da000c58384410956000c51441bd838a10dc18b81bd06763d0a18bc1c51d3a000c7f38b06838b0b1c0e28589067613f418b87971fda11b4268819707f20f7c1fe8ae30d022bc42068ae88d03466c57d87230d9a458488243fd95fa2c8457983fd15cd0c5e340831715ca2bbc8cd8af88d032c7c18bc2c710ce10c408283170645187e3668c7289fb13f42188f43015b02b450b4589838a162428e45db8d9a0f6a298c003184614c45f245898006167c2c48bde8b3f000c60245898006466c60f4531a33630221edc5971f9907160e28e9d209a05ca0e2c279038a162421291b107da0f6c85e89d887b7467436141c58006) (ReplayFast.packedGroup 6 0xb34671470b894e4d32375c03f25251b7642e83ba8db300a403b46cd800e32120eec0ab060e0772364ce4f1c8e147c6e146c3811e024c2b594468d83337c5b58cd48d6b1f9400246b38d6635241328eb28d6709a41338d388d0304bc5d042cf9ad20b3c1668dbc8cdf0a84771425d84ba34341348e1c84bb097412d8d488cbb52ec12d82451a39188e25085108c3f04cc76f45fd85aa48d22f5c1ff1db1179632082ab05e64c3c0e687310e6e1a1c330436b828e0bfc277836b28e60d2421a8a5a8bc700ac91287d90f56014c2edc131246d174e179864d0ba5047e028811f01c5174e15491588b7b185417692548a47015c2914595898214722bac05b0abd15c60a2856d856e03322afc03b028649ba2aac5ff056a49e229bc24b0a6320fc3e881fe818300cc060847e8a4b026409380551af1148e09e808e8a3b183c85340bd8946179405e44e38bc6512a26dc5fd21f113565398aa301ba293a268c099022602ea259c4ef22250cae1958a71066e249a195c32b065224b2255c5611625127e0c8849e891324940f789b281af035c49880dd124d035e06a80d714e911b64b580dd1339107614c8d9288232a540f9892e881f07bc4e2440ba8a62d321ffc40b18820ffc617440d881a293449181fb13611036425892d03e2242a205c40b082e307a1fec9370ce2249a1fbcaa90cae29aa1f5c93514a607bc4e343c59382293c0f7892e876f28dc1d2c1e916290df605c89a286d324740f589d88697000c2cb8c3e86473f842088b98815b14ac2ac859927e10076056801d239a1552056c0ad00f905960bf90df264902b63c88795037902a6148834a80fb007403e80a9015a05942aa800905220c8c0668d92864702e44ba4165815a02a400e81a3000647340c184b317c102b6054801d034605943d98de0815301f400e81a3015202b43cb83230012060c0cb86f102ce377c0f4945127860da421891c486d31a2c5fa8ddc864702a425540ad80062f7c054c1a302ca02b4054818306461e5c0cb86f1224e377c30f81f5135207a4a28842d1fce215c6eb8c33082a2f2a054c0ad03460a442cc855900c60c8c05481a302ca0a440318665001203341fb85bd241247843cb83690ab2166428a9121262e0a3414583b709aa0fa41f586bb0b1e136c96e81e90c690da6004829100c61664216819d1fce46847e389f10cca033498b828d23c10c8e001832303d22c02191c0ad0522000c28e836910ae4f0c1be40ad82ca068c056818306461e5c0cb86f1224e270c6e74323834602b40c1816500060a4424183c4815b068c056879700120c8c1d281e903ea10344a343f79b7e376c1528d62874b0a4406683a51412360a191c797236e0024148806306461994066920923c2118c47490af262e0a32191d1b7084e1cec23240ad8b32147405683f70a6207d41b48f3f07f902b628e8599000602b40f48c9b1e7e2c24280850d15fe0c8c58143f78a3a0a440018369278642ec1bec4830cca16243458ee881b726b40f58b1e815b0df42b8409fa2c6087c02481b0804b171c75e401d81b601f404f801d25aa3f5451b401d803a00942b280ad0f2e3fb4a4081eb07ee14042078975159a2fc4391943110c63fec271906117a5103ea4085011fda065c85e85910f2e06fc20792bf159a122423691ad179e314460b8c5d177e063420e90ea891321342ed855310c63fec8308c0c881f07ac148866513460a4406686570ada478c6cc40ad97de103c0cb80ad257e319c4268553189d02b60cb86f105221994056817983d6268a056c291019a195c36693b71b2d009650780ad0f2e0a440128009032e060c332815502da379a012c7971fda065c0c1816d004902b65078179032e060c37880ac82f30a4400480cd0cca05541ed891a815346d4857401d803a3f5400e92d5142200743ca92d52596065c0c1816d004a414c1d7850d0a8602a48c889d881531a2c6f486710cde2812012c291292203346b2401d815205e40128bef15c60a44332801c804b05e4148866509a2009458b801da17a16043cb829103224b5c7f5888d1946077c00e8cb9012e4782012c4d1162e4b5c012848889a30a44332819702da1594366865709a21e5c1fb8de71e0e3b248b986bf196638aa268c6f11dd505e62cc91cd0522018c00480cd0cca05e47f68b170cae25141edc0b91b1905e6148819125ae05e490491e108c623ba054c29101520f6c3cb866502aa3bb21edc19703061bc450780ad852219940b680ad1bca055632b8a38815b1b3451f40a99fda00240548331123502a600482910cca524406689d70522018c05491e11afa10b47f3819d20a20792054d1b7015a00242ac8599084e1cec8cf8ba31af9027e06d807d013e05541488003037a199424180a907b62f7c14880030a4630fc268856d0b3d148e8618fff28563ad48b1815b08f7387c1ba8ea287b7000c50681830cba376a054c00306d2120c28b80a9187e000c2cb856d1809027e06d807d037a145c7ea83db0522000c04f8ae116122c142cb8723109a1b342ed816d0a6e154c431886d15fe3fec41c875f0a4a19ac23d866f16063fa479180870112458c1a590d70a431994904409f86d2188c9e18003187e2f7c0cb8c39180a1c8c04f85da86d30a4400180cd06d219946c684838cae30fa1edc5d302e60a440318599032205e41ed901f1ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x7a448e48bb91a622ea490c77d1241292e0f58af8948f1df44e448b39166485227dc4f909f6126c7e0494982b62d2a1d3c77d074d0fae1f5893b83de29545258afd148d22e60f488b9129224ec49f8afd8efa201a390d05b21d9187611e823b0e42187438480651e79201e42a841b100e44121d3c18d074e418257dd28d21692bde59b862717d12bce1cb8af307292bd6a3b8d2e95e70e24a454af1858a0b0410e8fb88f83005c3e04aeb82ee06c401f803d072d226699a889903612ba63a58f0895cf0a440664a8f951e354a566cacd03612b8e6ec81c90a3e443c76b4ae1841a4232434c71110d12b7e0138f9318512b4e4d6919b13052b3e218898e888708ac22142e98c6622cc8e582e8959b06d42b4808f001e00fc96f4acb8d1e3a4a564d25909ce4c9a562c20d0b96081c2ee86ed07252b0620f8027163602ac345946680db0f440368d008e0f52446c9435f86be1c1a556c9571306331c4b649d38f8a418c43283dc918f262c7f089828a4b045c29244018f021002279c72709e50f3e00183ce90430f4c4e9430b8616231a268c02909a11b1617b86c484534b94114463986e618e2200c40110412a6e593927e952f1c04845422f886608ba548c257155929460018a50883f04140c5910a87bb1c8c0e081bb1f9a4e741ee834d0d8e1954136841e951f41f4165419ba4b208ec0cd90748ecb19c43b248bf8ad222fa543c19128ba40ca53dca5500062c2a4d2c401134929d6190832d1655110e71e8df104be347a1dfc44328da18ac79983bf0da64382532d14f032d296e0f48a3694a32a2c1e38a62917f06540bb88be935f07ac4d749d783d6275a519c7190e3613048814a2b83d2250a513c77d1345286e287882293bb000c4ee8b0094271df461f458d800616321e7c3cf136e0f044dc49f9a05a15ec8c68563212e32940ca94228e6f27e439b43cf87920f3c53d49f393e62aa2502c0031321280654a9361149d27f6381922e93f7070c54749f193e22c724fcc7810f0626ba4a3c9490efa251a4f9c7830efa2a6a4f8c77d163d279e97292390db91d963b187650e461c9c37d8c00862b0c5418d49dd83d2288a4edc00303e6293a4ecc1eb12a527560018aaa9313262461e48f3983e000c54848b791e6000c45b48b591e2000c45a417382e6293a242c1e9163d05ee4278adc815b15942cc817b090a02b24e9c3cb180d273e0df8af4881f24cc2078a50939b07ac4ee49c3938627340fa81ef14a1273649981e91289270e1b489c4935326a46798cfa935304bc090812b19e1269620b841515ad16262c48bb293432aec5a88b42933f1c9c9c4499795022abc4e2816919f1263e8d08cce909f1c9c427498d80062a224c4c003154d07ee00181fb138125ce2b2911488a7000c4b944118006114c2088a4e92fb000c497497580062aa24b9c1f1149d259e7e1879a80df259c036806f1461259e4cd80711239259654f80711389257e2549277080d25562ff8624929b1eac2ed49179efa08c2413c827122d25060018952927b398c6e2851f1cd924c6578877d15e5245e76e8d47094e3b5214cce67053238720e6c647039a4c3a144c42308560a22489c0a520bd241e6538cc1053e32120e6c731039924166a482531d6524063668cc091f3358c6c3851f1b2123be2fd941091d338746c582991ccd1d7e1238e188cbb1d7c32e8e30854b0a946c948db8bf2222e445927e910f221c78e93951085221e1828886907b186c1828fc0859f0b3c63146b38d663a0c739826b1a5d097612e8e011a5e098c74146e5907a108c37248d9898200fc97f488b8c2a4944033888a8e1b170c2e2870d047d125e01f805b0dd6125c04748d784d63ad246ac2611d69233e1ef893a8d032e94340811b1b61232e8818e26918f183c2778f38918b25a4001892691470244430c05910c10b2616494a8913300fc986489784a20934759475f8cba1d7c70046d980a61b6240bc8171ac2046c67a488da4f249ec44648959c96352c449c2531d691866328868b1f82204c30c48918442087c2e29166911f09ac12b8e3a8ee71bfc88482fd0ee522363018718911701947d548878c36232c443823e911318543b74887802a3efc78b48818bf21c620d4c1a902a921fe6958d4b053a33d2438c6ff102921be9668cc890cf1a5c714484d828200ec97f484b848e3ad2422ce5f1d6a0a6c706483985ba39a23d9c7b3281638ea3d9c7b3049250fc70647b39a1a091c69c424b8f66092c75982471c3920de70682491c751b1603086c490673b8c733829d1b15209e4138ed709523512413c4a3094a3522407c80f1dc5092e12587b28eeb1dd476f46798cf2207670e8d0d04d6383233cc67904be09846a4481b88f20f4451446798cf23aca40cce611c320a6c767424b84aa092c7064817822a049467f47ff847a08ec2e1800b04450b663ff82d8902b1dc49df93c6901f387414d8e668fff47f412582571a191fd66d0829b1b5d1ece7248def04c238ea3d0cedf1c360a946c447759cca0a6c70d46838c9a183c2fc86830d111da65328a7904562a32271c0990226138a3afc2491a5d1a0e341818b04160c248a5475b8c1e3f02244c48914891d168e686f28e7b183c30b871e8e2f173c38b473b85220a2239bc9970efa265239ac5f910b11ca615691fa8e1b005414542c98e1a36bc1648da48e1b) (q (ReplayFast.packedGroup 6 0x150437c8967076a0d3416582e903ea42f451f90bd140e0aac50e42e983ea2902165c9ad135625b44c582ab882a2e648ad41b982b2006c0dc81f513ad06e600d81591456246a0acc0dd00360f142169069217a2a9a084c3bd179201847b485b90212126c2d484f682170374081c42f276503b61e88a8081bb006c06e85ab105211bc232877b0f1e03b408181f512ad040e1fc89ed121e27844f78597220a21d43e2906310ca07ac4e5842713c6466c1ee89de81db298406ec10b0676119421883f908de1dec414810301ba03b400d836903ea231a085c0dd0372042c0fa897e821706e408180dd01da0f2c0ac877b08d234b4115810b03ea0a02085c10b21790a0658489ac82b306e408180dd01da07d40ac8b03135506e600d8a15020603b400d81b9147628e20dcca3702b31e5c85e856308d215ec9938d2d04563942081c0dd01da006c74e810302b207d445c842708d21e5c4c1419b83d207d44a34103803603b406e8e9d02b2040c3cb8469084e07d445c4103803603b406e8e9d02b207d400d80ed01ba3a740ac88b9084e066c55683cb020625c20acc1b902b228520dcc77b08d2109c0c6c18d139a1df4269418d9242247a0acc1590f2e11a421389d7123505661b4919f01a6290406b8a02820708ac71d40dd9512006c07681031382037419d882908ca10c420740dd879603743bd8aa708d242f4696822b021715ec2b193271c7503760ac83cb08d203741158d2c820703b400d8e9d0206042c546818d084e11a43cb8a8a831b24ec495410b8206042c21384690ef605663cb8aaf14e6201c555410b87960fac4918935126e0e9c49341039216271c4dc89c9136a291c06b80d301aa467c4d840ed803640a43c793d508d603b4081810b03ea07a449f410b832e059c23483cb03d207d4467822b1c7618746e74103a052040c4e881eb1229040e814878f06d21bfc85e94810ac61c7c2bf94a71fb244242bc906b0956275c486891108da08ac6d240eda0520f1206ece430c3a494c6ea40d98f1e40a448589bb137226c44da818d038603544e281d9217a1f242bf87ef221219ac16540d7883619c4547401b8036035c2d5882881af006ca12801b0f2e11bc19d846907f2520485e857b0ad64c9c06b815901b211446968fdb0322325c24f803d00ae034ca39808f095613040c5945b278a389c56086f901ba31ac6168c5d01da51d483e945e81bb0374115877d183103763be84fd18bd036600d8fed01ae056485e857b0f2e11bc19d856b264e11a42c0857f0afa520414892d715f60a040dc84a1095651ec174864b0d7e0fd415482ab01b2105c58b868b130a26bc081822b114e36a46d38d5d0cea196206cc79725ae0564237833b01b22b64237833b064903663cb846f217a16042bf948128f6042c255833b25ae2bec140857b0ad64c9c06e8353128603645884353960e3694115893085d315ac51941b98a2206e41744281a5ea100c58c875e83734a5c2b584d90d7e0fd414081b90a9a153c1a984ff1eda1c7a0dcc56b03722a5c01e87c120262d2a26cc71b0e32152c38086310d0e13fa174c56b216606c480493d10af213641a9941a81bb1e5c237833b217a16042bf857b0ad64c9ca4084ab28f6042c0f580dc82170a9c93082e881bb4b5c237833b021651ec57d92970ad615dc26081ad0e322a5c35f83f50502404c29180dd160e3694115877d130d15de237833b0d164b5c0858afb0ad6440c0dc875f27a2063c89e852301ba19cc453897e8a4725dc9c5898082b342f42bd879708de0cec2b59327290215fc3cf9029257644247ec863120d612ac0ac441795ba07ac4b7415982b22b64192c1eb12d505660ac8943162203646d2822b15d905660f5846d1b4a08ac4bf40d7803642f42bd879708de0cec2b5932708d252047f6832501ae11447ed8c97093e00f42919473095613040ac8719071e105c3b48bcf1c99105e555877d259d035e00d90bd0af61e5c237833b0ad64c9ca40857f0f3e40a495d91091fb218c483584ab149e035c6d28a7304562a22192c01b0f2e11bc19d846907f2520485e92d71fbe105c49a8a8d14a62acc53c818d0df6035433883250fe21fbc3e588790aee076220bca4f0af615ac993892f15f616042bf84170ebe2aac26c8a7301aa1df444c44d9a8ba15ac859947b0d860e1c62c857909b2086c423931d058522660bb8b19160e0a9c930475fa8ba4a5c2b581b1220606e40bb93d10326009c35f936a882f0ba455584030efa2c1c06a8a728807487c97a8b19169606c2174c56b11321c6438d93e12205036e434908880372d541748b1324da006c2168b0c803746ac4b98565032a4ecc00d8aa70806036c3af8417082a2b6a3afcead19a61d9c1da8e45088a1d7a201ca4b1315006ea36906900350ba65aa8c1508062c540c8856520524cec569843115920f7c1158cb51c760ba4724826704c238c46f78463056a39443518e4a95a73f6c64b803d032243149f2846527823f1c2c080190676042496e808e918f26ac4c589ad118e2b4c2cb887513a625e258cc10b0a12148a589d2d7161b100c58a4b098efa26aa583cdb71b5a091c6d1440388062a9a4c2c1eb13092c1629f936c960725b440389ac8f1b1e3482a4aff8e4a441a57ec77d16b129564f6877d13dd28ee3be8a3a8b47143c84185a3222d05b60b68d0291a7) (ReplayFast.packedGroup 6 0x81c1068e5d1bf60dd472f40198032006c05b85d90416081c2e580d50cc22b5416181452902237a06acfd511bd00664428107117a07bc00c88d101aa10cc471801b016e176410582070b962384330877d15aa118ca0940d58032234470888dd110a006c05b820b040e083406a41078032234470888dd110a006c05b820b040e08341ef80d5915e13ac21a80b923ba360200cc01904de2374213857280330b1c442801f003222f408380d508d6006c05b85d90b96238433086571b7511ae44288bd03df07bc96a889c84df006c05b826f086b221400d80b7041622bc27580b91aed10b62e191be87d7004c105915c87bb29bc0018b8c874f474410f804505290e9611d8d6d1add0e7e39893c686cf4b547ea8be306af000c53f4351a3ea4214a2082228317004c3a988ef0b36158c30840c7828a0b0a036c00b03224b5c0bb8b891599004e00988fc80433a1422d8eb48027004c0c5850d203e1e2ca34401380260d4447a88a10006226a009c01b0026008406385c900da006c2eb85c90cc501b6111806c86a30d4445b801b0316175c2e885c90f2e3f5433384ab00da223485388ca80db02dc2eb802105864824036828a852b0a54160c2c1016d0d46009802101910ac615887fa8647075c0fb42c38586478405b427186b60e4c21b8367263614d2066c2471c9102de5c08a6b00062ddc7f694a314d6000c5bb8b8112c2065c2898b79217a52042a98581074a02dc2868ac716fa1e34a5a900309222e144fa8b690e46460a05bcb8114d6000c5bb80cd074a42f42c0819716f2154c25085132946165c3cb8961119a2b1c4ae878d20062e145b485a10e461bec63d84691ee62dc41fc83df1db607047f0832308fa21d443d8d931d760d441cf9063104a20ac05b827106ad0e96535800316f22ddc5c094810f2e2584237831f256e143419f8b2316c22df4313937886d310cc9d941a7863e069c0d6434180062a8a086c72b0b3a1e1c3ab86d5021a44fc7b3433b93b22aea174c8c3000622b20e5cabb000629120e2cb2b0006295a0d7c1af1d1e3a543498e96835f06bc35286991d3106be5658e90835b3bdc35086a91df5069e34d86af1df1061e904928715a905d69048fb715a905b62fc8efe80db0bcc1788174803701b400d8795255101b600d83411052319c00d834100da493c2138431086a13b40b681870012065c414846f0ef60fe41ef842d0b26069c0d68a37035e07144e988750ec907165ff8807168d06be00d806d249e10d41a0882918d106b600d834110522a9a0d3c01b068211bc192801b0012065c1a0806d105211bc3bd924f084e069c5498aff14fd069e00d834100da493c2138431086a13b40b68187105227120c3cfdb192e06442b2907f27f21af409a8b0e82db172c10385d90aad05a61938c4c82cf189c25692ae80db01b400d8341105103de07b863e82b31c54844406d80360d0494f8aa700da0eda076cf3f0afa168a036caa701da01b400d8341091e11940048565032e058c0ac816708562d543198bbd288a06ba0b3cc67162a2d5463486331856313c359862719b23acc741824d182a392437d933d030e06b45714159803615940b18009158a407c1a0846507f22e24212842303963e2401392ed04fe0aec160821d263a3cc432f83890c8a44ac059818901a6319c634815915de2b6c06b8abe82b31c8c0df81d90f9a21f48829007173503b600d878f255101b600d834100da11ba037c01d14fd01b63c7877b00fa2a9a00dc01b1faa006c2cd92d501da01b40ac877b02d21394829853d0a82150c2ac856108de069c23483af27ae07149248cb7012601bc1fc83df02ce1b5c373816d05d207d454583a7153d0ba650b8a41115228c411584170ce2189c6aa861b1a4105b648e8983074e266a0b4c01b25aa270a0b3c3eb0ea503662cd83af217e1442036c1590ef6006c23692d50b3601b406c81a7259642fc0cb81831166024c03781671a0a05b457b40d980360564235833b01b203b403692d50ef629045088a1d140e19c44068a1727ae0da2036c59b25aa1dec540893314c6271496590bf032e060c049816900d903b617480ed003640dc1d242e981da006c81b92d506d103b600d903707b90366235833b0036166c96a846d02b21dec272943b20de415c98293db07f20ad40d392cb0306036445d933f24060f4450b40d981b203b499f82e888db006c0ac877b0b361d543968fd325aa1d4c23582b5056e29a454092cb217e060c3198af7039111ae94f815887d70ad41f54417a13246e2201c7ef14cd0fae82091f4878b1b1c3748a6482b3006c7ea83c502b2006c2cd8795217e069c049806f0c66355c3138a9f03ea28c21e2d2d5003505661e2801b128a4b542cd8795217e069c2348633123a10b40ac94491d8d0f1600d8fd5078a07ac00d81d507bb4b5420743c5803624cc96a88d2877b189c62b43a7879601c411580931a76346c42194a524b233f21a9ce431a4e097c6fb43258ef61e3c03e42e9925229240f789b685971a947414095a15e02541c242ab8dea1c7a0cdc39702b60e4a0c6c8371a7105661e5898282171c042b393a0821310641e18b9081bb091c68a401b82b20374084877b0216006c234842d033606320dcca47138d042608580dd0036056493681b91fce10b40ce90692006119423481e51f8e42f42c3858b0212))) (q (q (ReplayFast.packedGroup 6 0x95468e40dd803640f42fc8b89044500960f6810d067e006c0128b8901ba2a6c94587b281bb07b40bf80dd021234e4131881c821303740bf81ed04d6098468640dd82fe043406e846303da00940d8910317120cfc00d80b704460e2408485ff076a159482983a904d6095468c8d231a3e0e6c14d43a9876a38ec12b8d3f1a7634dc1d1829a82ff07b40bf89051c9105fe086833f075205fc11d43a983da25ca084c38928661ffa06ec025171207b4086833f0036037411185f91dce006c086833f004a07b406e8f471712088c2fc92ab288900960f6810d067e006c05b809f01ba118c1d4881d041e0094759825f1a91009600d809f15ee07b40d8810d067e006c9c092ab20ce42ac325802506ce2f5433291bd1ba22b940848d0e87534afc31941ed821a0cfc00d81ed075215541e18b5b24aa0fa61f4826113790fa66f782551c190f0e2aa801b0cca2d6c3c98fb524aa033675980cd1c390ea608681ed08c604ec0448147003602dc2b28e3720a64b6c31983a91dc60dfc3198db903ae3b321d4ce37011251121b7cef51ca6095476041ed9776043206ec0dd153637b20c6ce1d0cde3a0a0b2c627153d043600d80b708de11940b2809f1712088c2e285ff0bf206340f6836f021a0e941d48e831c62095423a426f9cf209bc74a43a9912e0ea472a82671c810ea614b8e2c874b006c674410d8036043414a436f91fe006c05b8143052a353c184836f04ce093472a86951cad0dbe74182551c610bae3b6868684df095471c41ed802609bc0b2801b013e2e2411185f9031a23fc2ff820708ca11bc05b856520a61e3c83f868708a207b42d381430a1a0a541f084af065a330c657829a83db006c0b2809f1712088c237878f0bf21a1c2ff81ed016d09be0b2801b013e2e2411185f9031a23fc2ff85c508ca02dc21782890d0e0a540a181ed865a06ba0c6c1650036027c5c482230b86063492a89730ffd06360b2801b013e2e2411184650b8610ac120817f8aca058a0b2c465003602dc0bf802324120294a0685c50b9a063431788f7060208f42118164831b02942b58163030e23dc3b58fbb0361061e180823e82ff006c332846508de1d340bf84250856061c04a8366830f11940bf842b084a11bc3a6801b231247d20bfc46f0e9e1d343a5853b08ca006c0bf836717120e4c570943d0026119400d80b722ee3fe4833863311ee0ea41d2417f88de1d34232801b06e642bc1c2918906dd059600d8187016d0436675940c80970f0c603402580960e141b990af1e1e006c08681ed004904361c28373215e3c3c025879500360092025c38500be010c1b98095215e4b1c16183e907c2012ca30859b021a006c23483e307ed0436009838506e60254857805f00860b0c1f4804b28c216640c181910b360f84963803d00163c3c2ea85c70a9e00640b293d10e42043405b82a51d72120a086c01306e60e1400c90af1e1e175404a85c705860f8439085cf02fe09e40c6810d1d5906361b98095058609e485783e100260dcc00c8385215e3c3c2ea80950b8e1c8452894430b9e171c654862f1df90596009838506e60254857805f00860b0c78785cf001605fc1f0803d003205943a48b55031a29441e18c0482cb0dcc04a90af070a017c02182c307d2012ca30859b0f320dcc04a838500be010c161854d0a8642bc1f4804b28c2169c1378f0f0b9e171c2a786310e39012e1b98095070a017c02182c302ca02dc13c801b0afa3c6c02585430a5a42bc1f0803d001a002c78787390baa153c0c18191205a16b43bd9181263211e403e8817124e24ac49682eb126d11e63bc84e90d1905961b980950afa3c6c1c2805f0a8642bc02182c307c24b1c006854f0522059488d85af05221dec1fb837300390f8e1b9832482ff0b0c121827905da482405b405f86e60e14857815b00be05fa0b2c0b7058647fc904410d831a16da02fc05f257a004c1b98019070a42bc0ad81931956009a02fc01306e600641c290af02b6064c01380951e1e1ce40b2805f0a52004c2a4858f1ff202c4161405f870a0dcc8578f0f097a4c44009838503220dcc8578f0f0b9e153c2a18019021a017a0b2c01300320f8c7c4819302c9017e0098373003202541c290af02b63c3c39c859d0a862e4c025805f08f248a436a877b1e3646d47fc91391e7e0dcc40b801d1265017e009854900be3e247a0802688f30e141b990af1e1e1e4436a4413934a104c585446d88f22d3a235d111098d10d62b5871c86a70acc7a340dd86a610d412980dc886b350c1248e16883b004c9bb86610bb2190441743d980360bbc33282c28707107471242a59c4a0a94776437f8cae2c5a1bac4a715210af630583228537195c60b426f807a4e42106c6ff0e06112a0f7c32908124274458410781920b0a00cc01911690356105820721aa45dc05b4023857a2b5405b40198bba081c01180110b96083400c80d5020e47345a5837e820f035400c85dd040e172c10687970dde42ba06ac0d50032081c106810708c642bc2ee85cb1faa1d12083c01b016e082c103932b15a9035600c80d5020e082c10683ed003602dc10382091182083c70c8def074651b44724107841608341f6801b016e081c704820f1181035600d80b70416081c10680d5020e382414d932b25e1041e06a8019041608341f6820707b20e0a06ac0190416) (ReplayFast.packedGroup 6 0x174614891fa8b930a448ec45b78522475a2d5c291102516a614890f48b470a448b145a1852246f22cec29123a1165e14891728b270a448634579852242122bbc291108115ce1488f9a8aaf0a447dd454b85223c0a29dc2911e8d13a6148876082cb059405b42b9857202da15ac2b5016d086e10d80b6844f0a4411342ad855a02da159c2b3016d0ade15b80b6855f0abc05b42a7854e02da154c2a9016d09f613e80b684f709ec05b422185220882111c2910445087e148821e86870a441a1434585220d12143c291050d0d1e1488346867b0cf405b441785221992067c291019d0a36148828c85170a4414542c5858a02da15fc2bf016d087610e80b685770aec05b427984f202da061c0c3016d031606280b684ff09fc05b429b882e02da11cc2390535122627480b688a300ec0218d068807100c3e44435886e18021b6d13d06da171c2e786fd0c6210d2036c45100da1362233d031004d0a4e247871c851332ec6608293194d073600d80b7039e02d40e68489051239cc700825f04c2091c69791f924ce38c2144c1cf039a380400d80b7091202d490482890f2639cc130824723f249c47184289803602dc05a91772412191c14484668a5b0d6c1c94489839e006c05b80b522ee48243238c8d01da122400d80b7016a073c4839177241214b43a78ae88a5b006c05b81cf016a45dc904930f25aa1d4455c4489803602dc96a9037194202e424441cd8f2a006c05b832d016a006c05b81cf22ee482432389070b3607343a88c8d01da4b5455c42a38546065a294cab9279203b2291c9050d9111f68b9860324f206c20e7c20700361e542cd9053217a0ebca50846908de14f429f85410a8649242918431084a0bf417a8621039e1d4c3ab872f08f9073ea5082070bfe088c1d4800d001e1d540e78f6108f9148e2cd801b0f2a0d14076919308c229b498245218a7e15342a5823689fb108c808942d1eb913b60d581fc89d73d9435a42a39d1223e41518ddb1db2147c77542718c9a0432009c01304e1105e0098416845f004c11744e980262bc207ec01301f903ee00980fa89b3004c56744d380262b7a1dfc013077d133e0098a86897b004c4f344af8026263a256c0130db912ae009882e8453004c114449b80261b42247c013205505ae009816a890b004c9f2447d80264d5a23cc01321a111d6009947c88a3004ca1341f9802607e2217c01325d90f46009885c8797004c85143c38026133a1dec0130cf50ed6009885a8753004c84c429b8026404a137c01320c906e6009905a82f7004c79841658026196a086c0130bbd009e009802681db05ec086833f01da1a2c0b280090372414c7ea83af0b361e5429e8633028a051c13794451dc909be319826f1aa21a5c6a4426f8c66345c00d829b1dce1a4477181cd04dd0a6e34b8edb094e2ed4338867318a909be0e48d8b02c209ba0dcc01b0cca06e211dc3bd16b906e611d817b003602dc0dc8c66847708ec0bd810d067e03b4345801b016e52040a3829b0cae352c1cdc1ab1d690a6e5e78c5116ae01c46a6423b804a08ec51c42999462189c4f5426f803602dc6ec8955053108ee00d80b70cae05ec012866503721e5c51d8eec8373195c31994451dc505ee8c6879718d2043419f80ed231a1e543cb801b016e19943458c670cae3ba43388bc281db0024286948101da14341d7948118ce006c05b802502ca1434a4083af278618cc33286571dc6296c31a416582ca1434a408aa682cb29840bd8aab021a0cfc012868b03723f541d7863302ca051c53b867112ca35520dcc10d067e1a2c530817b1556009400d83f70cca08eca408797028e29cc3388f051ab21df40dc8071154108ee345863302ca3bec3388a7682f746343cb8aa6821b0094237846510521dec086817b04de08ec5af801b016e0cb423a8c1d07962902137c46f0f2a20a4639817b08de1e543bd882908ca009414d417b88ca0fe423787950ef620a4012801b02f602da086c46508de1e544148009032e00941cd810d04de2aba086c01b1d863eb41d4810d0c06088c941800d281a0a52086c01b016e043490443a9803602dc8f59173281a2b52137c01b016e00940048197105211bc3ca839b07521c24531832d0cae0ed402482230b8617fc2fc826f047e4bec12043b588de1e540048025003602dc64780430a410ea600d83971e8e006c05b8a63065a3a221cdc18314c62a044e283d1132d05ee97d887308460e6c1d48a3f100207a40bd43a9875228744278a06875307a456d874315f10e6e521848514161d0c50f429b803602dc51f8c1b0df60a6c65f81e9186a109c58e429b87be465211dc3f9003602dc391943110c63fec8828763142e19c40f483df15dd07b6774817f8d363b8a012d2d5003619940bf802510522d520bfc00902fe4afc4b98c9717164afc19f80250346006c05b811116ae195c6a58ed90f5a2cf45968abd1dc6106431990db003602dc32b8ecf08c62bf4776417f804a38dc5aa410d803602dc1cb92951d860e9456a40dd8d5e3b7a012c01b03da00942b581630362043419f90c30476440c3d985350c4900960f6810d067e00943bd80dd27b225cc2b28a1b264e18cc16c40dd999a037400d802503da043419f82230bfe25cc3ff817f05363acc35182571a7d0a6e71f86a31c8105fe0bf826b04a639220bfcd490213)) (q (ReplayFast.packedGroup 6 0xdbc25f878f0f2e1a3428481970e121a14139831d0aa20a3427e870e80e3006c39685a30cb2073c3cb807107c62abc32b837c87db15242a2851b0ec50fa63cb8b55067e006c1f48ae70f410fa600d824107da1e5c31a82d907d219d435d4635a6661eca1f6c24108c6006c16188450eea20643ca87970c6a2d043d9866326660fb48c7880f03ae09541308b1d0cae37d231ac7970036090419f8b550f66024c26083e9101d0fb63fa8dba8483118c3e587950f2e18d417b82f905da0cfc00d8801058614ec444824123464aac0f28ab90e1a0df677188d71a95090600d824107ee195c1be94451b150906161801b0482088c0248d0703620e9a120c01b058614ec34685c304820e9ca5c83ed00922f121f6c3ed25e21fec8f28d8a90030cfc3ffcae7003518d617c82ed067e006c31a801b0c022b9c41987fb95ce4edc6c6868f1b1d1fc642692ff007e0b0a3f7c5ff0f9b012411142418aca09049ec910312e6388a3e5c1cd00351f163e2801a88c3006c20b846120ad1f2600d878f0f8b03b4573479f992a03b2386c37f0cae45a40aa46dd8f1e03b41a244618dba1182322c4170c8a269c2fd86ce8dbb105c33382fd0bf64f2434346a5868a006a33dc281154e07ac4f842878c420f94143463595ce0b0a2ceccf704a635c226ccae7190a21bca484383870635ea1d3c41715ce52440aa8d8c850f188431a8f8f050d0c961ab8bde853f2a0c3be8a84813f28246c6407180e2168c04f829f06ce0c941d385df028e1e5c1a283d908d10e9ea4094690ef61e2c1ab879e864b0a7c03893330c6615842d9835717c60c9453f43679faa0e9c319429f813e01c414f8fd506ce0e9c57b8093028e0ebc2368eb2874f166c3e5429f813e01c42d1841705861aec14f80a90686051c1798ee0853f01c42d182c3013e0a7c3cb8e3708d20cb61778344853f01c42d182c3013e006457b829f0112021c1a282ed09b20fa455b429f8b42284475a8dcd007a27a40c1800901150906049805b28b246ac120409f80e2168c1628357013e11bc0e6c795082d027e5f18fd5082d01c61d38071013e073420b82c4839b018c7bd865b0ca21b74151409f874e166c04f859d0ca23c6c33d409f80e20d5c19681cd1b06027c67a41cd853e07347398d2f04be2cca196ce011ad60cb40e68b32813f097c0d58b3325aa277a038c3a700e2166c35287c505de0d0c386809e8f8b4d9c3e246a580e23f541d383570d4a1c34177936717c51c361a183451f4603b2352c59b0cf61f241a1809f8f2a1a92038c09f074e01c43e687ef297226dc192846905de1c341a287b3110e03b23f7c6dd13d21ecc33c82ed24a11f36038809f13be296419291cd030652e2038c09f074e02a41a182f10296143c20b85a100e21f161ab8b3280e30d5c5068bdd00e2352a04fc3a7013e0d5c3e2834316661f2617687b28f8b0e9c012834505da027c64b87b3156d0e9e1d3809f05860d9c20b43a7874e1f1416184170b363f543e48af70f973cfc2b0905301511f263e282c3082e3f5434d8fb511d11f1636e87ada972283a1d3c3a705751e7e00e8a7c8d5f006c95286af05890f763cf89630f5a27fc01283dc8f5b1e7c4b18357171a03b48148a3d15a11e7e53783dd064a07d44ff902d0b0232440f58ad08eff1e2c88441af84f206ba235c50f0ac2022423542938ed60a4a009c703002507be3bf81ee83171e440c5409586e602523c9d20700450c963ca83248a4b0b4c292478d80724da23afc2090ebd09c610582708dcb1b9400d4787996e0062349c69300350afe63a82be8c97192c00d42bba2ee0aea3b5cae100311c5e97e80188c2f185c38b4229833a08a23b4c3a90ead0b1690482c48ecb15fc6bf447388e61d9459f42979976330414b8cda8ecb2084514407d86e601f23b1c069004d10de1c290af0306056c8dd4435958a00620d7c43728da10d40d783ec8b1b10dc808446d88da3672150cd4b1a5e0a84686440d8b1a10323b0c13b06911d7e0508061004d0f0600183c115151d560018a7284e3183c13846ef8b6e1bba26bc1950e0615ac26b446d86e6206c2364751825a02fa3a4d22b16f51d168bf8f0c8e8732743a182631bfd1d0e1348c9c8dc7000c19c455d803607121b2c02b042106be1b28026835b193414541a7835e069c35381ac8a6b094c718447d8a6a1b841c940b78aba1b8c05b4291852211f239cc29119d90e7e148839e86a30a441a8441d852210721d3c291074d1cb614891de82eb0a440ba40b785222bca04fc291013d006e00d80b68e430a4482f461985221862386c29111211c06148870c8df70a4444646f985223392065c29101951bd614888148ddf0a4443846e98522244a373c29125051b9614886e48dbb0a449c346d785224e8a36ac29121c51b46148902287ef0a441fb46bf852235ca031c29100c51ad651780b68d5f0a4467746a58522339a34dc29116b51a4e1488c8c8d1b0a446d543fb85220fea04bc291012d19ee14888e68ceb0a446da466f85223ec2333c29121f9199614892788cc70a44a4b46618522527232dc2911f010d6614883588cb30a4481e46518522479a327c2912285192e148940c8c7f0a44327463585224f1a312c29127b9188614886508c3b0a44995461185223eda217c42f016d1806148927a8bbf0a448bc45dd85224a122ebc2912531) (ReplayFast.packedGroup 6 0x95410385870a3615142a385490a7a03047a9816519aa08643f89123156a02cc1374219a66a31f400390450a8e14f438e8cd9094e313a0b2cf531976059413b8007043103061358255043a32141538515000e3d5c65d80c1013632d463e8cd504fa2124664427d800e129c66c851d19b90876135821d0a8e15241dd8515000e3d5c65a8cc51992165c1ce8cd519be31f41bc8c0d17a2129c14b8cd884d7087499a827d0c020a0a10ec26b043a180c332827d8036151c2a483bb1992331465a827d073a167a13eca61152a0f1c544427790de006c9758517138109ae97585470a920eec65a8cc519920e744378a1484ab09dc0038cc91e32336412a85470a7a0acc2cb871d16a90956135825518fa213465a42778a2a001c7ab8e130d81087628a80071eae0eba0b2ccdb053a3212027d371175e2652003d3fb0706001c660403792ea30fa003c299000e0e2401b816504ee332432a821d040e146414d826704ca093466c8cb50c2a043463e9255009e09f4416404f8c2a499c92a830f009d0a6e01b801b169a116c664416599920e0c66085850532001c1c48037071e15ec3ac82af0572081c28c81650706012416085470a920eec65d801b0af60a6c9c6862908ba11cc260935a8537006c2a285470a7a132c262871d0536294420542c18b0a0a640038037071e15ec3ac82070a3205942a3853d0c2a118a13bc03704ee0b0465d4277870633046648299000e0e242a38277006e0e3c02484a1040e14f466d82b908c2118e38e8cd904ce2d52230c26d0a8e15241dd804f0b0e160c28d938d0c2a0e3405984bd08c509de01b8461197609dc15c8cda88c300dc160c2af19b509de66482070532001c1c78037070609dc13682c10942151429e8461097e132c98e9264897f081c9c68d6724ce118e66a8c8518fa337464580330136099491e927d269911861c18cc084ef006c2a3853d08c21c746648a51198209dc5a7446184da0b049c6845d0982330466e86a119ad11766608c85196a31f466e809b049e0f9a1c1c299006e087400383890092128410382b3054e0ad465d838308ba030466d445d8a2a146c29e8615105a0be46ca927f222a0602060c01b0a8e15241dd8cd5199233146428cb50bd2026c1ce859f01810e0e14c8007071e0a0c2a2853d098a132c0a38007006e161c15382b30036012410385830a36016c01380b305ee0d22141c5470a7a1c74664838319b100de14c800707120e3c2a2853d05060a5c2658555050614f414c8007071e0e2414b85470e3a00dc66d829d1992336465d8f5307072d5412a8cb4852f17e42bc4037806e3212141c037000e1fbc64281e78506330201bc5450a7a00dc0f3829726b211840a185dd0995079e2a2853d1e32132c262814315cd00de3f78007800e152401b8f2b0a7a1514263850f09b1001e01b80070706330201bc007006e15546604037875e180c3328007075e180c2508c9919aa330466d82b30cee17a46428cbb0136074406040078942081c00381e71976117497788c9193233546458cdb006e17a4231445d8d9a0a620f3c299063e3de4480400785320ebc29e85450996001c3018c850dce31f4664826510de001c64285491e560c7c00d82b913ca079c22e87df19c1118e5e3913b0fd11186103851b0a8a14f426384c50c020204217440f8a2a065a14dc5870b06146c040813d0166009a14cc29b27c2146428a85470a7a0a6430190cd0de61e4438f429b881e14f42a284cb0bf2081c28c85150af60a6c14cc299075d103e29e85450cb2132a14dd0cd0de61c4c314829a875f1454360819687530ccc1938a70870715ec2c3801b0a7a151426385850b061524975836f11da077c17d937486df143c20641e799b6079c660434f86ae283214cc049248d076e01e802683930bcc7e040d98036105c0e487cb08de488c00d86450c8e1a4c1d790490b4a03b406c853d0a7e179427f41c988c6006c20b869b03b63f542cd87cb217e40b4316846f08c203b40e488e9081e4edc1c18697069e199c2fd8529053207d4a2441c98036105c3e5846308de1184076869b1faa166c85f862d205a18742ff85550cce0ea480d8597039252e438341c9a9722714a4884fd0391076e00d84bf03b619bc23186cf0bfe23a402e841709ca3f5407680d9276e2a941c1836f09fb1a5c6c741db8036105c2cd84bf00ba11a432086430036191420b84e50b5e03b466580d90a7e076c27f44bf8f9611ba231c01b15ce1e7c00d84170ae20eba1f4c26b1a150f8e3a7841686ff0dcc8578f9707090dbe343866684833ad414e8d8280bb006c02e86dc839b1e3c076417985323b8a084c01b0f2a1c32038c523111e01c202ec05d0a020cfc2318179039a04243ca89a30a0a31720e6c105231607942c590d882131cfc19f801b0f2e195c08441798f2e05e458a81eb154d05e63ca833f003605e432b89a282f31e5c3ca833f0213006c57393b7082e3632038cd49021234e202ec01b039a006c1f48207039e2d04038805d052201b457582230bf209040bc831d84e63b8a0bcc01b067e195c554817906fd09ce75a82551c9501761f481cf00360cfc02e865702aa2aa40fa89a280bb09045a08895067e501402e408b851a17142ea835080bb0fa45a08071003614ec120833f08c600fc33286010126022c02c805700ba170c2e285c70c06)))) (q (q (q (ReplayFast.packedGroup 6 0x175c94484270852069c4d480ab25ea192c2e28222834f256449c895b1296006c3bd8277124904263cb8889021103060608900821301741bd836908ca0e0c0a483010dca036400d81a70b4e0a1c2a4858703ce321c9ec81df02110e0e00d8097084615da1bdc369039a4d62165c37b0d520b2a1bdcedd0d4e3a020f6c1ed1d090de675a82671dc50da602e80d90f920a521abc06126610cee0d5821c86570b741ba432180a6129c016807706422fb43d140098f1e0022164c017030e3c520e0c2c90382273a164c9fb149906e60dc877885834d6c2d6856314510afe2d6856313110ae6141801c856b0fa43a142af814a155a14ec685034d0a6e05580a1057d0a663f187bf24890a0e141800305310a0e7ea82828533284c6204283837a2a643c08ab084fb081c105802284df120c00183f684d7105c76f40fd81fa4c2c013424181a6035a11dc28d067a0a3a117c5f90446012485241c78a3e24f414e8ed882f71d5c398863e82f32504492416d8322077c17d90c48207071c07c81de818f21143738070814f0bc416140958afa194a025c3c100962d3a038ceb500e20a7472f4071848235d2027c81f1a5100963558eec80130da400486a508dd002602785410e0a40a400d8011231a1e7c0128009067e3e8c82485b30c660364330814700e2029c0638b5480e33b0c376873b0c060b0a027c04f0b8602543cf833f020608f406c918d002218cc2e2807102da180c161814105b22d520b6d3c9009e170c04a879f067e03648c680110c6600942e2902916aa05e43b88689232614342be85b30a7e13e409d816c82f31e7c06c8b55231a18cc012857f0b62051c0b6c0a7018f0edc4b24095812a4eca053c7410476352204ac46f08661a92038d303003601c444f873a809f09bc23780c70a7e15942ac804f2766036404a80710586006c0088433014e16c457386d10afa47c40a092d32972229450886f3086d029e0a28344812b01c41619303205200443b893950afe1ccc2d886ed028a02548fa916480e34c0c00d85c90eee10cc37a404f818e1564981801b0022013c3b893950e661bb41a880a6809f0044063856102da05e42ac8487032e013c00d866500220cfc081925d04462d54024807082f3006c33280c70aca158406c80110b2e52e40aa8178818f0364981801b002247342d785b304aa040c2bf84330ee2172433082c3009e143411088a50dda0d42027c01b04aa10cc1a240118ac60044063804f02f6006c117834482f7031c027817b0691090e502892e82f7013c3c594ab0ee5013e06390fb00221e2c37f856302f609ac14193b50af615fc2c08599206a1dfc02786d30dc221ac1de82990d960e3c13e871f0d06236c14a83f5008a2e7406482431fd650143404299858a008c05290e91e160e4213ec8c50dfe1c7c34188db052a2e74164404fa76a15fc3bf878b206a16642bd826b050605ec06390fb0dfe158c30b804f0c063d5414d865126821ad41848f3905323fa44d48f6d140a0cac13e429ba7c21c7a14cc30909ea02ac4fb427d9a5e09f46be4243889227f4206404f84d60a0c9da857f0efe16642b1878b0c2e40d40bd80c721f60b140118107014a0eb48cc8f0b165243a418487931e7243c47df8fe90486013c2fa8f6c809f342414d804f05322ce214dc29b0676297a14dc3570f064fb214cd3ed06f61a8c741427d9d0a3a0c6d884e31cfd09ae13593b484e334bc29a8e7284d715fc299877e82f71e2c37f856300363f540bd9211083905ee3c5801b1fbe00442b1822f0dde031c5738294818f09f42df879f0ac61e2c13e86ff02f651fc8c693b50afe031c38f417b8ac61e2c7ea8a3504fa05ec1358023276a15fc81a83090efd09ae3c5817b21f60044301816b04e20c241354271a1f6180c3c5817b0ac63f5451a827d00220a5413886d310d609aa138d34121f505ee0bd878b16a505ee7ee85630f163f5451a827d21f6004437f829913f240b42248581277e2294216871f0e7a09c401186cb02f50a664ee8a0084fb1e2c2b1827d1faa28d2141c59b0f0909f63c594690f161bfc2b181450a1e14349da857f0efe1dcc452842d0e3e1cf413890a7058509aea55877e820f19343208022818f1e2c81a877f1eda406428e85c500460c243c940118032082c103878b0ac61b7c0088a350045004600c86df0416081c3c58563002216cc51a80c68023006436f85630f16082c1038011003e28d4083421d843a006c13583a684ef1c8c8038fe3286109be3c4872b0b3603643ab426b9faa247212ac46900ba119210ec9190006242a10cc057004d07860018932830b042c3ae81851faa1cda0c2c10b0f02264a085ca2701b2061400d877b02164b243a98bb71266166c952891d13160f140f48835128a202c82984f30a860f7c0f0410b8ef61d4c00c81850432166c3ab872f12661b6c2b1849b091e1c7c08586150126073c3d98924843306143bd8fd512f2247410c859b13064a94401898a84331dec5db8185123a07a48018944830b4b54513416585f20d22059c40f0af6059405982b50a2a001c7ab853d0b5e105c3a686c082cb02cc02485550183145428d93d9030102ce28a851b016603040598515000e3d5c0b2838b0d81059628a80071eae15ec360858501661b2c3ab86030a321e4437940c180920e240c240b399b6160c28a80071eae) (ReplayFast.packedGroup 6 0x374742413d9d0a3b8c09e8d4b027e06a60a180dc827f3a140258dbb024e1f8c3df82d300aa04446c680990a4a037c26e81d71d9e0c24345876d0d5a3bb209ec06b0c9a3a140258dbb024e1f743e98149014a04f422c8ecf06120a2c39484071c3d04f6052804b1b76049c7b287f304a20b4c0888339064206a476c404b8222012c742813f027a04e46a5829504060a34259830b062616ac2778f3b0c0e3b8c7678e4b04d2116402982d1122d0a3609f813d1a9604e46c6802900960a541628e850222336c77481ed051a392c16bc39b04650a3618188da8467093c02982d50fb5080e09f804b02720a547428eed04061a7c77442039dda0c2c3568ee2827f3b7c0258e850d423ba402680af027e000c0258e8517923ad4725824d169904fe025804d015e008454a404d9dbe3a143588eec809704fc76f804b1dda4634a3486330099027e7768edf051a17dc026c6ab1dc5012e04f8e1f009a0bc409f8edf0276352c088804b00ba3b8c1a1826304ee014c7258bc91dc1012e04f8e1f009a04ec6a581371b1a00a409f8edf0222502472580530492080c00d82bf09421b643d187a51eca1f4c1088f0d0b6a17bc1198eeb07321c4c0258eb4857f18cc3898eb51dd6176c93a8360851b217c8c6848684070bc42b9834329024cda04fc04d05e204dc6c6813f1dbe04ec6a58f53054e392c2b980530b9a027c0dcc53b1db1027e1cd80290222129403a87a5103e524c23f8ee30bda1dbc77583430e26027a026c1371b1a04fc09d8d4b02220b0c103804d058e0cf417f82f7040603cc17d853b1c963b3c76c83751dc617e415f81730afe02548d881b907fd013609b8d8d1cd2026c161813f1dbe04ec6a58cdb051a128425284a91db23b8c026860511b614741118e4b1dd2224c1f3428d826e3634734809b058604ec6a58029027e044466d82d7051a132446d8e4b0736014c03a87a50f6202fc186c0b906850a3609b82c3027e0a3216bca9d000602e461b42b584ca3ad20e3c601038d0a8e1338eb4851b19a47aa422f849a3ad20e3c6f9004506a602380ce83431284253848b1db1042e12782691c96502477140b9815e027e00d8eed001203b405c810b126e2b9c04f40b9801203b400d8ae70036363405c81a1024a352c37d8aa683430b0c00d8d8d06623a140d082f1022a36ea0d0c00901da1a920c5c003125e07cc0b94181865e29d2063c18122a102de03586b30ffe02a2059c2230cb201241ca835b0115003e008800f0ea60a1c6e9400f85860a540548563068617e411186590c02022c2c690bb016e003c00580b315d63cfc0d0916d214d02de2d391b105f6052a045c659072a17e4045810906b244742fc8223001a0a8c04590a70b9a0a3432c839502120d6430985630bf2031c0598601075608bc6c294b908ae288a045c2a30cb202dc2fc82230a761804103856705ae0d0c0cb808b0e0622fc0c592e90a9a06741b7863a8317062c1378df311f2071c775408b801a022c1a880c70d6e062c006808b09420dcc5758df310fe06a415a42d780ba40fc38d86fd06a10ad66ed8eeb09023b62151c659016e14ec15142ab88f24b4210cc03b01420862152c14101510a8602d9250853f0b5c0eb845915ad0a760188744850f0a0c4f942778056257a135c33d0ab903de38180e9061a03dc1e8924c84433a044418e86841f172c2ec865f04f9079e0238610830b264400183fc80c702a400ec01b001203b403180af239a00742b18fd501b22b9c0f382c5054a0b0c0c2820f04aa0aac177875b0b261a44752420f801203b400e8fd503ce061400d8ae701b20b0c16280af239a018c00d8255258e083c17788eb19560a2a107c385275a0dda0c2c01b15ce03642d080af00360a940c283db053d007600e80d9015e09ac3a9401d841e002400e420f80c6006c110801b04ee00240768b55041e4edc6b5427781b209ac00d80630c9e02bc857838500862522135c0af239a018c00c86f10de6173c0e64227815e11ba0f3c0630442006a0bdc59b02f507362cd876880c702bc00d81cd00c6079c0248b4b02ae168ca5b818283cf00240f381cd0c06006c32d806301da065c57393b711f1079e0e686031101073606c81cc803b2fe45fb877d003a2a020c2c18512f5073600480ed00362b9c16282c3068a0bbc12a41a780121f120c6c50f091504262e385cf0c610306858858321b902c639c85c9058902be00d836901820734374805d08ca036402e82c50182006c33285c50b86073c30081cd06d2192c05880ab070e001c08485c50c9602bc058801b050e0f942c78433265d042602e80090b4e3c7c14e40c18f2e0da406c805d01820b1400d82a108ca0e9499b818d056a2d52060c1cd00ba11941b48109034e070c9ac80c0838719347b740c180ba03044d4801b01b2070c10e8b05036204242fc86d714ba4f643ca8369034e188423284ff1eaa159414385a7098e312c4d1865704d5070e0f38d4e8183006c1b481a70c4204242fc805d08ca02ac2d58097084e4bd424e82270182169c14341a782120174232801b034e0da418389a901b2353c2fc81c3043a079e0d58af519e9070e3e681b0834f4d641b441098212017423283f906d209b400d877b11fe069c2198307085610c421281c313520e942e286e68387254449c895b129e070c4cf8fe0834f073c1b4805d0036)) (q (ReplayFast.packedGroup 6 0x1340258dbb02220cf417982f90a76088c7348e4b1db217e41958ee281bb00bc0258dbb005a363404c804d0222051c76f80dd1c96049c774813f027a13740a58e6902d60cf417e86011d9e0af4771416b81ba02f20a5c67705e6170c79c413f8222012c6dd802d1b1a0264017804d028e3b7c06e8e4b024e3ba416382dd05c639a476782a70b6e18642148342827b012c6dd80dd1c960154017802d1b1a0264026811101c61eec3dc879d0fce08c42dd860b1dc617e4300867704ea39a2093c05505ce37f206ec04d028e3d4c00780e4816701340598f53001e03740a380e59b2a3b8206ec02f1a9605840168d8d03a206940d889b2816700bc0258dbb005a363404c804d0222392c02a80b31dbe051c6a581d1034a02e448487a31eca1edc91d8ee9017a0b1c17e822d01be101452f40bd813e392a059ce4b005a012c280814b009636ec0168d8d0132013408881d1013e0cf4300853b1dc602f476c409f817200bc026804b1b760d0c0e282a7107100be0258dbb005a363404c804d0222027c6a580b31cd2037419e80e51bb600bc0e880bb0f5e1f943db8fa71dd23654725805505ba038c06f84dd03aa1352072c04d01ba0cf400d80b31cd2027c6a5804b1b7603949f0800f0712392c75a82dd17520f4c1e38a03172e27f45de40e5809a027c6a581471dbe3b8c34c8ee91b2a09ca06ec04d013e352c0a386011dc602e41a18ee105f209ca059c04d013e352c1538f530c020c7204fc04d013e39a47a9807a813f235c771826d001e01ee4498e4a801f17e4103802d009a336c30a888b11120cf419f82f5044601240078713024d00b6026814100f63c641be804d0282352c03d809f005a0d4c76c409f809a051476f81411a9601ec78c8ee309520acc05c804b1b76014408880770f463d941a182c704023b8417c8e4a80f7027c70f804d0282352c75a802b028a3b7c0258dbb00a2097c2ed87a50fa60d8477580b902220d0c03d82e9018609dc0ff83651dc63b641b982bf0e260854236409f809a3ad40a08d4b1c3e00ac0a28edf009636ec028825f0bb61e8c3db8111058e027c734809d01c6037c27081d71dd20bf4767409f809a3ad40a08d4b1c3e00ac0a28edf009636ec028825f0bb61e8c7b285d305da3ba491d8e4a80f702e402683431c3e012c6dd81411a9601440a28edf0222027ca34918d1db218cc2528ee304c64fa2027c6a11dbd013602681ed1d0a02cc725822f009e352c742804d1dd21a8476f8143058a01ec14a404f809636ec0278e85009a3ba416d824f0d3e3bb405781810ab902ce027804b1b763a140268ee905b6336c30a823f1116495446d80150b8a352c70f80230516096c2ae404f809a3ba4742827d009636ec0278e1f00460b14350869f03da3b7c7768143015e352c12d80b31c960c04767845903ae2aec42b867f078502ce0278e1f058a01347748e850d423b7c0a18d4b0056044416b404f80963a14026804f1c960c64117807b809636ec742804d1dd20b6c91d8f650fe607b40588d8d00f618040108f7e81631774156407b80960522027c04f00f636340258dbb1d0a013477482db0222336c350869f03da3b7c77688890bf241142b387130e2212842608ea71a9602cc06e932080f73a1403d904506f101ee027850f00960532027c04d03da01140268ee91d0a09f466d88890bf218542ee86310036030c2b3804f0e223a9c1e886a109623b7a027ceed09560392026ce8504fa336c0268e4b0c3601ec02788db111217e4182830f0a3a0a547678567008a1774702801b0186049c38880b11d6a3a9c13283d110d2352a093ceed02d603960e682868163159c66d87130e223ad47538455077e004c11489a0809f3b8c03d804d1c963a140588295035201ec0268e4b0162012c6dd8e69013a3a1416681111a960144027830f1d9e11640eb80df0f7a1f3c2768eb4809f3a1403d804d1c9602c47348d4b0096053c0728295008a10b4027818d1db1013e7428d4b009609a46dd8051022200b42538077009e1e92072c269009636ec028809d059a044426e850b01c63d643dd8ed90f4e00b438540b18c360c1479d872924aa4d0a03dc04d1c96186c742827d009636ec01182c5020e0c14052883d0a960314147801b055601ec14f93e708763b3a03dc04d1c96008c79d804b17810136742804b1b7601ec058804d1c3e008c07287f7005600e46a58ebf1db1039622f84591dda3dc4767404d8162012c6dd8e8505a604440268d4b0292093c1568e69107e1fcc0108338809b01ec2fc80b104fa012c66d93e10a3a165404084c30e6a0534026842f0e26036c0ae8157072902c603d8e850162093c1228d4b0c02387a058c07b1d0a012c6dd80e51a96180401182c5020e02c42e8814321760c240268ecf015e11640eb8aba81cb01ec0258dbb00aa0444035814f02920ee476c802d01ca0e6c03940e580f6012c03581490c1e36ec74282d300aa04443d187b7102217740118107016217441eb83091d9e11640eb842101ca1d7426e868481bb1e943d587b10ff21b8c268407b809636ec74282d300aa3b8c09387e30f7e044409e8e69013a038c26e82510c1607dc14a8023008a3d943f987ab0fba1f9c1918ecf01ba050c6a586ad1dda1db409f833904ea07c431b807b0d0a170c0d0413f8286352c7428ee304a2044419081b881bb) (ReplayFast.packedGroup 6 0x12ec2f54031805a352c01e80170032015ca0483eb1c96054c0ad8ea3073a013c74283a10fba00c43fe9268809f02e41788760809b0124771802d1a96005c75a8edf1c3e3d9400294091c960b9476783070d423a1405c8760800b1f947b28017001e39a401180b91f4a392c054800480931a6476f40319c3e084c10b803107f6363200cc0571c3e0dcc23d83810032376c01e815b07d6086416140259d6a387c0ff903b04223b6477192c7070212ec012402d9dbe005c70f806b0056013c742802d1e223e947258eb50f66178c2f885ef1db23bac024821106e611ec1c08f8b1bb501260298e1f005625343ec402d809e3a1476f80170cd6003c788802d01560bc4310849d009236340948eb500d6003c64b833a80933b7c0278e851e2200b400b82f1001e3e9472580531c3e092401591c71db217c42528eb5035601e43d187a51eca1f4c17282171d9e0dcc2c9847a805b387c00b8fa51c9609240158e6907360b7c92187e30f56014c03c850700e5005e0248e85009e36ec0248e85009a352c08e8e1f04b600ac028801700460294007802d034601cc3d287d300aa079c02eced91d6a17c410b83810daa376a016cdbb00923a140268d4b023a003c0164055880e07fc77183b91db101360248e85009e005c01d8049004602947428dbb1c3e003c0268e4b00aa09142fe87dd0fa601740ff84931db10176024800f02e9013600b80490cd615d40f64049802e36ec70f800f0092352c01d804d055239a47d387e90faa1e740318edf00ba392c2ba92ff1dc612e475a85e71db2098401c8f0c80c701246a58017009a0aa47348dbb1f4e1a6477187e90f3a1f5401d8e1f001e336c34e8eed00c6185493392ff22ae065426184bb10d23b647d992c70f19018e6dd8e4b00bb212c91d404d802e003c5734049802e36ec70f800f15ce0aa4734809d05c23e9c3f487eb0faa1efc2038ee3009207fc76c83b91dbe138408f402f801e1ffa016c33b1d69005e6dd8e1f1b1a0b141618017005a352c05c800f069201440898099058e0bbc1768ecf005e392a016c2c5005a0b0c70f800f098216f404987c12666042405c8e4b0346177c1a4805505ce183413c82ef08ee3b3c1b88ea3074608d43f088091d6a11ec12383d4805b387c77188d505860b1401682ed0172012e0078348805b387c77185e71b1a00c4162800f1c9648ec6e587dd06e61f4c031903a804b12346ed40178cd63b8400b8d4b1b76363476f8119013216f40338e4a802f36ec76f84e11b1a046404c866b0d323b8c00b8dbb1b1a3b7c08c800f1db22664790899c802f3b7c2fb80491b76336c0938e4b05da222a007c0251a96012c6dd80171dc600b46c6800f1c3e00c404c8111009a06dc203404d804a352c032830d0099009602681471dbe01dc00b8ee3005a003c161804b1b76363404c8111013e392c0938ee900ba00940e4405d809a00b400782c30222012c6dd8d8d013201dc0a38edf013e392c0938ee905e6005c7718e1f017a1a2c012c025009a00b400782c305e601dc0258dbb00ba1db41a18ecf05c609aa05ec5cf0b86179c105809902220ef430c801b053a02ce0018b4c813f01340a3801701c901de00b8ee3001e235470f4017801e387c04f8d4b002e012612f8eb4802f01dc00b85c3009a0124725823d009600b400782c30b8a08fc00a823b20ee1c0400d809f1a9617dc76c85e11b1a387c6dd8099022207fc14e87d90f56072c0f489088093027c6a58077002e17d4775800f1c3e01243e983611d6901260258dbb005a36340078e1f013e352c12487a50091027e03b800f1c3e012c6dd802d1b1a02640268111028e0a8476f8e4b013e019c774409f809636ec02680770542392c02a8147002e00b46c6800f1c3e00c41618111085a1d6c26e809f05c63b3c1758f2728d218ca04fc09901c61ee43d880bf00120d0a03bc02d1b1a003c70f82c3009636ec04c804d02220bcc1768ee91c9601946a581471dbe019e425812680cb012c6dd802d001e0b0c02682ed1c9601541778ecf05e63ba41638e1f1b1a0264088802f84920a64921401799b6222c725800f1c3e212c026802f1a96051c76f8cdb1116392c016800f0586012c6dd8d8d0132044409380171dd100be0258dbb19b6222c725800f1c3e00b46c68249005e3ba491d87e30f5601261cd8908805f003c01682c3002f1d6c0088858801f336c032800f11b602f2007c065001e005c0168d8d01ba352c014804b1b7601440598ddb009200bc0888ee300ce027c725925d044608941cc83731d6a031c0d08076818f02643d187a50f521edc3d8880901c202ec0f483d480cf012c6dd80dd1a9600bc0168d8d0c0a3b6425393210f4a207ca494065802e00b46c680dd1a9600a40258dbb00a202cc6ed8049005e02640268111058e0cf407182230a761eec2fc8ed90f4e3b8c2538076802f03746a580b31bb60124017802d1b1a01340258dbb09ba005c774800f067a088c10f85970a7617842fc83891dd63ad476c8ee31d4606ac2388609040a1ae4484866d0b81003e05e8ee9005e01340258dbb1ea6003c7348ee305c2219c776805d0389005e0598ddb0092081c0268cdb027a10b434588a5013e392c7a9800f2482186c33e9335044a005c03280670b720e240cf876d0e32073479e8565018d04f606e8d4b0166376c024802d1b1a))) (q (q (ReplayFast.packedGroup 6 0x2952012c02b0ffe02bc00d8dd30012073c33d802b0ffe02bc00d8dd3052a002400e81cf040e0d14140806d004a240a016c02b0ffe006c14a8255084a0d12015c01b04aa0cb411340298e320a5c222808a804b006c32b80b880430e14857815b030650ac1b64019a34208243af83c2802f3e4417d91a0801f47bc74182451c390006000800f0172090a002c0af0f3100060028e850032000400b8e0b1b75005e00281211d09000600b80051d0a00047748d8d052a045c63b8dba803304bc6a54017800a187c74240058172001400b8d4a800b00140928d8c802f005c6dd80011dd20dac0028d8d025a3b7a00bc005022a3632002c00f0152001472580011dd2005c6a580191dbe048c6dd82ff0ec100661598e1f00023ba42e98e69001e00646dd8021070e124c76c884b0a61008626084b91dc614dc76c401980ae0bfc277905c802f0004774800f0262046c76f8dbb05fe13bc5ce400580023ba400780b902c9000600b8edf209e00b400b8edf000a3634096801b0002003c0bc4005802e3b7c00282b3209d005e00b8d4b00323a140978025001e00844c840258032089a00bc0b9004a015c00c8017052a19ac2af81ec804b006400b80051d0a003c0128e4b11b205fa012cdbb1cd218f400080050cd618340128f86802f00a400b8e4a8053001400c866b001e23640f64017800a00a41568d8d00323a1401587dd0f6200bc6dd81170132005a017c019000a00fc335800f00ae49bc0f6402b9d0a0b543068eb50002003c1aa923b1d9e36ec1838021025625a2014c005003219ac012c60103d9006605c800500320a9c00780a88033006473440178002001400789530006005a00cc0191a9602e40008005001e02a41598d8d024a05e200cc001000a081c007803f017200640548d8d005236ec08a8941004900a60598a5f124a07cc0e5834905f612ba012c09b000a3e9c08a87eb0f6a005e05d803324423b62000c00f004a00a405c80a9002e36ec00282a71cd23e9c3f587b50032363404c81150056000450280ba8057009401480b9001e005c6dd80050032363408a80a9054e39a41708fa70fd61efc04c80df03aa062c4c84029804a00140168029054e39a2014c005004a005c6dd802b005a352c6c6802902260144007809d05c23e9c56187e90fd6137427087a70f6a1efc76f84d101be144425081e900e900b600780b9015100ae00782b3005e02a2012ceb5000a00940228e85002e19ac0078cdb04ce09941268ee31a96392c05886eb24ce185497f9255063615a40ca84b507661542012ce85000a081c0078295004a352c75a8267049a3b8c72593e10c02016c37592670c2a061c92a819506be1222012c2b51d09005e00280171a9600940158e8502160a52015c0171a9600ac7d2807a8057005c1be4025801e0ad47428f19016e0aca00bc005001e015c01f808f002e006474282a31dc61304002801700323a141518ee3000a003c01f931500ae023c2b484b527f9006605c82a50565005e002800f19b6009400c8d8d000a005c012800f017202a41538e6901363b7c01f8057011e392c5b987eb0f6a09cc77184bb1db200cc3a84025801e00fc98a8057011e15a466d8e85052a0fac0c78025045e392a012c3030ecd005e0078005007e015c04784c11dc6005c1518e84802f00140078cdb002e006617b879b092e496200bc005001e015c01f808f09820c72002ce1f002e001400c80251a96015c01582c5058602e4178804a8057157c46a8ee2804b098c12d82490049006600c82c500463a1413e8017001e00b40158e4b06ae00c410c875f1a96010c228812f09e20872018c357234203448e48fce805700ac01a80311a9500d600c82c51d0a001470f93831f320152018c019002e0b1414d800f233100b60158019058a008c00280171c3e19ac18183071c963b3c01687dd0fa607fc76c83b903d900b6742860d06aa3ad2015c01700320b140118e851c3e003c0168ed9007200ac1818e4b07f6352c0978233034a0abc6ed402b9c3e003c00b82c5005a3b6401c80231d0a189406593311fce15dc2d486e91c9611446a5812f04650066015830d0032352c00d80311b1a00ac0078125030a264400881e0806300ac00c8d4b000a005c70f800f061a015415487d11cd213ac7258fa50d8a0d5c77180311d6a006c6a58509192e06ac5108003137d00c600784a7238e3b62015ce1f0032352c0158005002e003c16382f705e2392c161924301421f743e9805500ba00b602385a8803302e400b8057000a0064771855f014e1d8200cc0170172003c00c834705e20b0c05087208033387c2f380171d6a006405c800f04261f441a482f705e2392c2758e68800b005c70f8eb5000a09641308247004b3a147718fa51c95001600b802d1a963ad400c80571c3e003c0188ddb0e2e00d40028f11004a500c10b8eeb0be23b6425d92130082023429383eb0093063c0da4025805a352c00b94091c9602ac70f8ddb006a006476f866b001e1f443eb8f650f861f3c1728ecf060e078c6e69339004a08646c6812d03a22492012c1d5001e07746ed815302be05bc1f0800303a2025c0fe8d8d02660aa474240059c3e00c46ed8035005a352c3358ee1004602e400780050fa202a401240319d6a005c0168d4b00ae387c007803d00923b8c02687d10062008c05c808f0152) (ReplayFast.packedGroup 6 0x3c6403d82f50f65008601280a12392471c064852b008a065c3d986151f4a3ecc7444019804a001c0048001003200e4011806b0076009419a80b5004200e403581eb003e02e201ccb29216d008e003806b006607cc05c800700d600240008025003200ec19a80b5003e008601492ff0c4e3a0c08a80cc803f064401d80832332382c00f811c803301ac19a80190d023a0c347802317923a1a00cc06b011601ec15982d905ee0be400c868f1a9a046c6de40199a92046c6dc40078012001c01280210031008e3538d2f04ae38c200cc0090002009400c86b28043000400c8145022e0d4c33c4019828605041654007804a0024000877b000e008401f87150e261c4400c80390f66185431885f70046430c0b1926a80473f5495e80d9018a008a01ccf190a3a411413886951a9a093c7264023991e0dfca5c8397017d00663b58025000218a43158023017a19a42d68fd50022036406280c32602133424c8f9300320dfc0cd806e803315fc3b580011c0a02c478c8363029e0434087809506220062011d0c307de505c935818f0f6617742174021807e008c0a1803b00121dec38a87130e2200842d6857b10d2228a010c14104fa022403f8039018610bc1da945d00224f84010806e807305040e3402380121dec01f871300b2153c2a1814104fa00440e3842f02ae057431c839500dd001e003803e803309c43548018800f009438a8711000e050478c87b3004615242c3917a80473a9c0ce88570b71001e389876b0e221c540048007038e04d47c8803b018610bc23c84e710c1001e389876b0e221c5401280090002440400780450bba17e41e580c308f2001c13886a9003204e47c883ed09a6056200cceb10096351a003d0450c2a0e3406080071076053a007c02500461ecc1bf94090c2a0b240078f950f59003e1cb83930086034400c400991920184004800f0d0201ac0a78039004a197430a850f202d00e60078009024d003e00482b70ada0f8c0a2800f022e136c94e855b26261d2c35f400f856e0d9c9894009801e002415b400f80c2232407b800f216e024c02c805b004a23dc26084c30d7a006a007c14301ee00ec03088c9016a0ac405180c3001e4c74107805f198219a4067929d012217cc80b862f0e2a21a4389921700220f447398c8f059e00e41cb83ce81230094110811f11ee041c0149255007e3cfc071830f0a66125418a405f801e083c464803b0146030c1588025028603dc03080b506660c9c067802d007319a4107931d004a1dec002809d0ac615ec2c0859102420244013805f24ca49541e88869041e0f443818027262219543a481af0d8e4e7c06e80390ade192443681610f8e074c019405f841e23dc2f980db0e26485c1e8805f03360c641ee41218102016c80b824a819f030c0a1803b08f2077c2c0802d0139003e07b874f0e9a00940a1803b11923cfc3348fd509b602449e68709032e18cc00786c881470ac406783e3082e0a243a580a281ef0184464802501ee01ac19a8db10242048c7408b290abd04860928e0081ef159401288c9028602242d6802909b6166c313931d202e047c70e82590241018646480f70ada0094705825d0cba04a4030926b24e21854928838d00361c0c00890170fda41a40ce8791013a161c258412984ba1974030926b218649c2092c1251d0503de4648135026e04e407b802909b6209c80b8615025503de09b8135119204a407b812b8cba009207bc13502721324464820900c22f2493592710c2a49441c681f90e2604d486182090ef60dfc79f83e3018a03dc0374129a6ba4a72093c8c904ba0092092c2611ce504867578eb109463aca08fce811d06128c73f411d9f22119a08cc1eb00d5045608a853b0116362c0a08145022f13244138028822b0acc6c5409b8ad6026c2a84113858a4c7c15d410b892a00a2035c97d00d504267ea803e81db195c00040e59382000c01a40e38ac21312070c4f1271e05dc013400980120a9206fc009050d037600481c081b3002413740cb80120ae2063c009050500de0048036817f00241a740bd80120dba05dc00908e502e60048172816f002410640b38012104a057c00914f502ae00485888153002445a40a780120d2a052c00907fd027e0048482813b002464d409b8012410a04cc0090a71025e00483f2811b00249a4408b801202a203dc009069101e60048c4080ef002461c407580122f7a039c009160101c60048c0480db0024478406b80122642033c009144901960048a2c80c7002450c405d8012113202bc009089501560048ba880a70024227405184f60a52027c0890051013600483248097094c1328e34808f20c437b8028808300240f482c0807f00244c44039801230fa01ac009144500b60048011005a06f454c403380122a52018c00911e500be0048c1e80570024015402d80060044553402b87520092014c029001230da009c35b0a5a3dd4009402980062a72012c0090166298200ec03b007e0b1200dc40d0013006c00480ec803702bc06c801d0036009496a859b0eae4a943978029073e05ec35784e9058e0bc4a0287b311f62ae2014c0d9003a069c1614025803a036400d8ae7058a0d1400e801b15ce0b141ec8254803b0364004801d00561ffc05781cf00360a546e9802d004a1bec12a80710052165c14894b929220d140aa82f50b3a)) (q (ReplayFast.packedGroup 6 0xc200fcfff0e0600f44308066803b02d4059401b84fe00c200ac43f0061004e00183d301c9002e00a809c800300040154003806600060308003001601cc0f58000800f00b406f4001808e00040478053000601dc016803f00061cfc06f800b00e6001c0cb80ad0081001e2b1800300f21244057800b00e601b42898553224a01c40098031007200940f4801f223200d2000c01b0006015400580650002001c411400180020244035809500ea022406a800b00ca159403e80488017002c01b801d00760004052801b0006010c04080550122022c13e8f9101260084013809f0052158c03180bb1ce9010e005801d000202ac048808b012900ee000801b0006021404180950122015200ec037001600040558091003a020c028401d801600dc0008053011e02ac048827d003a22ac063808b217200c47c880a50006009c022807700f21c9c18b8035016a00fa00ec0910102007405140378036000c02a800b007e3f5405380370022031c0018655014a022c85c8031011a1d1c4318ffb008a3f8403c4021812a1af4041808108f1005e2d6857d010e13e42a686bc80030084000400b8076000c00d80550016424424f88231946041417d820f0132010a005c00300da064408185650162010c00b800b00b2038200bc0170322040c2578027083e0bd402f804b00d102c62b28025066a06440818627017a3fac1f7945d016212140bb94570d7a009c2c3858b0132218407e871105fa3a0a05ec0250c4e0cd40c8810300c63a0c00b816d0b02162c9ad8099020a4f0417e80fd02ee3f6a052c0bd015600ec05240bf9fce00c205ec003003612dc02a40b5832601fc1f740b3a8ba009c0bb807d0361010e0c88103008602cc9c781b302ee3dac20f801881670644081804300b2017c024c049004d02c62b180ff01f2325c7f5804903b502be01980ab8036003a024c1710091029604592d88003008c00040a381160062050c50102d2014a04fc07f00fa0644045811c813b021408e40678222019a04cc1110c4501ee088807a80d705440354095829a01aa049c14f00d500a6014806a809f013c0354091867a01aa047c50d00d5022e079806a811303bc035408781ea01aa042c0e700d5020e061806a81030314035407f80fe01aa03ec08500d501d6074806a80df04ec03540678942023a031c4a10c6500a6040802880bf020c0144059810e00a2025c499005101164c68070805f275403c401f8a06059a00dc063008200fc00d801f07ae0b1c022802d00ba000c0598cd309ad007e0848063005a0b1c00d804500ce0184017804b00be006c1ad82c7008a012c0df850d0cd202743c3857b0afa15fc2c0803f01e2158c381946907e20fd400f83b1046d007e2be82c709f603ac069870308fa0eec25681890a9a066427b866b0c9a070c0d68059052610bc10d831f003d01662bd82c707f20eac02e81d908061d92025c50d032a15944b9935b0af61d9c01f8cb10022012c4fe402f805e016202fc00300bd019e03581eb00c702e4022c02f000601dc9e1806b00360184022803b278606742b2835d1fae428489a911503be05dc8cc810101f60fac10393b1086a1dac161874d21210116030801b0b0e018c2b28fd7222a05dc01f87032762011443084ce80c74f0c01d806a80c300b406540538052143c035402f805e011e0848036805f19cc26e801b058e000c39f803f0ac6004438180c70d1601e403e8075008e02e40ce8439005e10549578cdd10ea154483181bb069a1482023c723003607ac0f4921b00d6039443c819520ce011a01dc1f501c9006e01f806301720464033801b0052018c03780b900060094193862726f200ec9ad850d00ed00ee03080630022022c16380530ac60094115857b264e391200dc06700c2018c008808b058e014c2b1801b007601ac79f846b011215ec7aa8025264e110a033c06300cb000c039804183d2039200dc06f00c601840018599012200a4049803f002202e40f480651aa621e4418801b00821bdc2868066812700fc00884df019500ee031803a8123018c2cc8f3f007601aa045c41b083202ba031c06300df00b4063406380c601ac0fa803f01ca004403082c7013201bc06980d70049018e01680631e7e166c8c6877b00c2001403e800300de354c43b8805015201d423a80e510aa0092037c00300f1018e9e18061005200b416380030156016c063800300c621447fd8d5300f1018e063850302d20092030c00300e1017e0f4806280b70d0403b4059800601da025c05306b60172009d2f300261632022c19128ba0fbc804803d01f5004e00982850471010e2b480288077000c0f580728073029405c40218cae042401040238212105a010c975013d007e16285fb022500660a489a900d5003e3aa80548013064408e4007804a001c03583350032002401d8039001e0084388801f0d8633046648cb51e32091c653401f8072007c0354021807201ac319801f803e104403981eb0065003e2b2803b0aea499c97f85ad032a12d42bd859b1d6e21a40024009800e002400d8019004a01ac19a8b2912e649ac0074009992e0064012800700d60cd400485430a92153c0ce8ea7001f09c478c87b280130064012800700d60cd400480210e26008c050800f008a0322007c0250f663e940074023804601aa010c06b004a0084011c68103ca) (ReplayFast.packedGroup 4 0x470006008c00081a3000e00140488025001e004c0f7802d005d001600480030e7e4b8c3c18e8b0152001c000802300161c94006800f011611042238045005e00142b1802100a6023c18b805a801b000c00083291ce60f4c012400b80061cfc97187831d16001c00080bf004e0054022800f005e00141e483290ce2158c73d868b011e005a004c00108a6000a000c0e5007e000c05480010172004401780070f06008c01283330012013400e80830016024403a8019012a013c280808f0c4e14bc02d400b8006001c0548011005e0094004804d003a000405c85650f06008c0078f370ce221e442980a10b5a15ec2bf8581001600ac20084d70089002e00d80328013000c19980070046007c9d581ef0122003a000c007192e002c03e807f013e007400480250002013403793aa801700340c8800a803f0f340124007807e00c4007802503f600447ea802f000e276c00f80bf006a0904022401f866e07ec018807b001e004401784091cfa19c42b28037005233047438039003e042c345401f803e430a018c03f004a07ec0f9803b006202e201dc03b017205f42008044807700440174023804603b201cc3d7013500de1eb80b6806341340184035a86e00c2019c097006100ae1eb805c80530f5c02b4027887a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28363 : (runProg 6 (evenMask 217) (s28363,get4 s28363 0) p28363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h38 h56 h60 h78 h84 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4967,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,Z5661,Z1576,Z1576⟩,⟨(R u113 Z2556 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,Z3976,Z174,Z174⟩,⟨Z1077,(R (R Z5124 u60 60) u78 78),Z1077,Z1077⟩,⟨Z1755,Z6010,Z1755,Z1755⟩,⟨Z2831,(R (R Z7654 u30 30) u94 94),Z2831,Z2831⟩⟩,⟨⟨Z344,(R (R Z4646 u38 38) u102 102),Z344,Z344⟩,⟨Z1185,(R (R Z5269 u38 38) u102 102),Z1185,Z1185⟩,⟨Z2049,(R Z6754 u92 92),Z2049,Z2049⟩,⟨(R u107 Z3033 107),Z7848,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4842,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1321,(R (R (R Z5485 u38 38) u60 60) u102 102),Z1321,Z1321⟩,⟨(R u109 Z2317 109),(R (R Z6983 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),Z5012,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1596,(R Z5714 u60 60),Z1596,Z1596⟩,⟨Z2626,(R (R Z7458 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,(R Z5163 u78 78),Z1108,Z1108⟩,⟨Z1837,Z6218,Z1837,Z1837⟩,⟨(R u56 Z2850 56),(R (R Z7700 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z361 16),Z4750,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1205 56),Z5312,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2176,Z6801,Z2176,Z2176⟩,(R Z3104 u92 92)⟩,⟨⟨Z559,(R (R (R Z4880 u38 38) u60 60) u102 102),Z559,Z559⟩,⟨Z1365,Z5533,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7073 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u84 84),(R Z5055 u60 60),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1615,(R (R Z5767 u38 38) u102 102),Z1615,Z1615⟩,⟨(R u113 Z2708 113),(R Z7527 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4270 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1145 u94 94),(R Z5206 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1882,(R (R Z6458 u30 30) u94 94),Z1882,Z1882⟩,⟨(R u113 Z2934 113),(R Z7755 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z391,Z4774,Z391,Z391⟩,⟨Z1241,(R Z5362 u84 84),Z1241,Z1241⟩,⟨(R u107 Z2229 107),(R Z6845 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3169⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1414,(R (R Z5565 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2505 49),Z7198,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,(R (R (R (R Z5080 u38 38) u78 78) u84 84) u102 102),Z1004,Z1004⟩,⟨(R Z1647 u30 30),(R (R (R Z5825 u38 38) u60 60) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R Z2782 u120 120),(R (R Z7597 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z322,Z4462,Z322,Z322⟩,⟨Z1164,Z5237,Z1164,Z1164⟩,⟨Z2006,(R (R Z6598 u30 30) u94 94),Z2006,Z2006⟩,⟨Z2987,(R (R Z7784 u30 30) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z459,Z4811,Z459,Z459⟩,⟨Z1286,(R (R Z5423 u38 38) u102 102),Z1286,Z1286⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z6892 u30 30) u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3234⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4940 u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1503,Z5611,Z1503,Z1503⟩,⟨Z2522,(R (R Z7264 u30 30) u94 94),Z2522,Z2522⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4977,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1581,Z5670,Z1581,Z1581⟩,⟨(R u49 Z2576 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z4004,Z185,Z185⟩,⟨Z1090,(R (R (R Z5130 u38 38) u78 78) u102 102),Z1090,Z1090⟩,⟨(R Z1779 u102 102),Z6102,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2836 u120 120),(R (R Z7658 u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z349,Z4732,Z349,Z349⟩,⟨Z1189,Z5275,Z1189,Z1189⟩,⟨(R u112 Z2080 112),Z6779,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3042 107),Z7852,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,(R (R Z4851 u38 38) u102 102),Z512,Z512⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u109 Z2325 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R Z5018 u60 60),Z936,Z936⟩,⟨Z1602,(R (R Z5726 u38 38) u102 102),Z1602,Z1602⟩,⟨Z2662,Z7480,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z231 65),(R Z4112 u60 60),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,(R (R (R Z5170 u38 38) u78 78) u102 102),Z1124,Z1124⟩,⟨Z1856,Z6330,Z1856,Z1856⟩,⟨(R u56 Z2856 56),(R (R Z7704 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z366,(R Z4755 u78 78),Z366,Z366⟩,⟨(R u56 Z1210 56),(R Z5329 u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2199,(R Z6808 u92 92),Z2199,Z2199⟩,(R u45 Z3125 45)⟩,⟨⟨Z579,(R Z4891 u60 60),Z579,Z579⟩,⟨Z1397,(R (R Z5543 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u112 Z2478 112),Z7091,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,(R Z5060 u78 78),Z992,Z992⟩,⟨Z1619,(R Z5787 u60 60),Z1619,Z1619⟩,⟨(R u113 Z2718 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4322,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1149,Z5216,Z1149,Z1149⟩,⟨Z1886,(R (R (R Z6534 u30 30) u92 92) u94 94),Z1886,Z1886⟩,⟨Z2952,(R Z7765 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z400 u80 80),Z4783,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5371 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u107 Z2234 107),(R (R Z6851 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u109 Z660 109),(R Z4920 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1419,Z5576,Z1419,Z1419⟩,⟨(R u113 Z2509 113),Z7234,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3464⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨Z1008,(R Z5090 u78 78),Z1008,Z1008⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z5836 u38 38) u60 60) u102 102),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z7601 u30 30) u94 94),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z329,Z4512,Z329,Z329⟩,⟨Z1172,Z5247,Z1172,Z1172⟩,⟨Z2025,Z6674,Z2025,Z2025⟩,⟨Z2991,(R (R Z7791 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z475,Z4816,Z475,Z475⟩,⟨Z1301,(R (R Z5446 u38 38) u102 102),Z1301,Z1301⟩,⟨(R u107 Z2277 107),Z6934,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3239⟩,⟨⟨(R u16 Z778 16),(R Z4946 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1509,(R Z5622 u60 60),Z1509,Z1509⟩,⟨(R u49 Z2528 49),Z7291,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z4988 u60 60),Z904,Z904⟩,⟨Z1585,(R (R Z5680 u38 38) u102 102),Z1585,Z1585⟩,⟨(R u113 Z2603 113),(R Z7448 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4020 u38 38) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,(R (R (R Z5140 u38 38) u78 78) u102 102),Z1095,Z1095⟩,⟨(R u43 Z1789 43),Z6178,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2842 56),Z7674,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z353,Z4737,Z353,Z353⟩,⟨Z1193,(R (R Z5285 u38 38) u102 102),Z1193,Z1193⟩,⟨(R (R Z2098 u102 102) u120 120),Z6788,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3083⟩,⟨⟨(R u107 Z545 107),(R (R Z4860 u38 38) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5518 u60 60),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2329,(R (R Z7007 u30 30) u94 94),Z2329,Z2329⟩,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z959,(R Z5026 u60 60),Z959,Z959⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7503 u30 30) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4148 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,(R (R Z5191 u60 60) u78 78),Z1131,Z1131⟩,⟨Z1869,Z6358,Z1869,Z1869⟩,⟨(R u56 Z2860 56),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4761 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1217 56),(R Z5339 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2204,Z6821,Z2204,Z2204⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4904 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1403,Z5550,Z1403,Z1403⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (R Z7109 u30 30) u94 94),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,(R (R Z5070 u60 60) u78 78),Z996,Z996⟩,⟨Z1624,(R (R Z5794 u38 38) u102 102),Z1624,Z1624⟩,⟨(R u113 Z2726 113),(R (R Z7538 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4370,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1153,Z5222,Z1153,Z1153⟩,⟨Z1890,(R Z6558 u92 92),Z1890,Z1890⟩,⟨Z2973,(R (R Z7773 u30 30) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R Z405 u80 80),(R Z4788 u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1267,(R Z5381 u84 84),Z1267,Z1267⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6855 u30 30) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3205⟩,⟨⟨(R u16 Z682 16),Z4925,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1427,(R (R Z5590 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u113 Z2513 113),(R Z7253 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,⟨Z1057,(R Z5105 u78 78),Z1057,Z1057⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5852,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2796 56),Z7639,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z333,(R (R Z4558 u38 38) u102 102),Z333,Z333⟩,⟨Z1177,Z5256,Z1177,Z1177⟩,⟨Z2035,Z6713,Z2035,Z2035⟩,⟨Z2995,(R (R Z7796 u30 30) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z488,Z4825,Z488,Z488⟩,⟨Z1306,(R (R Z5456 u38 38) u102 102),Z1306,Z1306⟩,⟨(R u45 Z2306 45),Z6955,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u16 Z783 16),Z4952,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1515 u94 94),(R (R Z5630 u38 38) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2532 49),Z7403,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5002,Z908,Z908⟩,⟨Z1589,(R (R Z5686 u38 38) u102 102),Z1589,Z1589⟩,⟨(R u113 Z2613 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R (R Z5154 u60 60) u78 78),Z1101,Z1101⟩,⟨(R u107 Z1819 107),(R (R Z6198 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2846 56),Z7682,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z357,Z4741,Z357,Z357⟩,⟨Z1197,(R (R Z5291 u38 38) u102 102),Z1197,Z1197⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6795,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u107 Z554 107),(R (R Z4868 u38 38) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1360,Z5525,Z1360,Z1360⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7033,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R (R Z5034 u38 38) u102 102),Z980,Z980⟩,⟨Z1610,(R (R Z5761 u38 38) u102 102),Z1610,Z1610⟩,⟨(R u49 Z2687 49),Z7508,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z261,(R (R Z4180 u60 60) u78 78),Z261,Z261⟩,⟨Z1140,(R Z5196 u84 84),Z1140,Z1140⟩,⟨Z1876,Z6390,Z1876,Z1876⟩,⟨(R u49 Z2902 49),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z383,(R Z4768 u84 84),Z383,Z383⟩,⟨Z1222,(R Z5350 u84 84),Z1222,Z1222⟩,⟨(R u43 Z2222 43),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4909 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),(R (R Z5559 u38 38) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2493 49),(R (R Z7140 u30 30) u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1000,(R (R Z5075 u78 78) u84 84),Z1000,Z1000⟩,⟨(R u16 Z1633 16),(R (R Z5817 u38 38) u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2759 u38 38),(R (R Z7569 u30 30) u94 94),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z310,(R Z4410 u60 60),Z310,Z310⟩,⟨Z1157,(R (R Z5227 u38 38) u102 102),Z1157,Z1157⟩,⟨(R u109 Z1931 109),(R (R Z6582 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2982,(R (R Z7778 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z437 65),(R Z4797 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1279,(R (R (R Z5396 u38 38) u84 84) u102 102),Z1279,Z1279⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6878,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R Z3209 u94 94)⟩,⟨⟨Z750,(R Z4934 u60 60),Z750,Z750⟩,⟨Z1477,(R (R Z5600 u38 38) u102 102),Z1477,Z1477⟩,⟨(R u113 Z2517 113),(R (R Z7260 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩⟩,⟨⟨⟨Z165,Z3884,Z165,Z165⟩,⟨Z1070,(R Z5113 u78 78),Z1070,Z1070⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5982,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2807,(R Z7648 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z340,(R (R Z4626 u38 38) u102 102),Z340,Z340⟩,⟨Z1181,(R Z5265 u60 60),Z1181,Z1181⟩,⟨(R Z2044 u111 111),Z6733,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2999,Z7837,Z2999,Z2999⟩⟩,⟨⟨Z500,(R Z4835 u60 60),Z500,Z500⟩,⟨Z1311,(R (R Z5473 u38 38) u102 102),Z1311,Z1311⟩,⟨(R u45 Z2312 45),Z6967,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u16 Z791 16),(R Z4963 u60 60),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1572,(R Z5651 u60 60),Z1572,Z1572⟩,⟨(R u113 Z2552 113),Z7411,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4971 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,Z5662,Z1577,Z1577⟩,⟨(R u113 Z2557 113),Z7426,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,(R Z3980 u78 78),Z176,Z176⟩,⟨Z1082,(R Z5125 u78 78),Z1082,Z1082⟩,⟨(R Z1756 u38 38),Z6018,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2833,(R (R Z7655 u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z345,(R (R Z4648 u38 38) u102 102),Z345,Z345⟩,⟨Z1186,Z5270,Z1186,Z1186⟩,⟨(R u56 Z2055 56),(R (R Z6755 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3035 107),Z7849,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4846 u60 60),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,(R (R Z5486 u38 38) u102 102),Z1322,Z1322⟩,⟨(R u109 Z2322 109),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u84 84),(R (R Z5013 u38 38) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1599,Z5715,Z1599,Z1599⟩,⟨Z2628,(R (R Z7459 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4089 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1111,Z1111⟩,⟨Z1849,Z6306,Z1849,Z1849⟩,⟨(R u56 Z2851 56),(R (R Z7701 u30 30) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4751 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1206,(R (R (R Z5319 u38 38) u84 84) u102 102),Z1206,Z1206⟩,⟨Z2178,Z6802,Z2178,Z2178⟩,(R u45 Z3108 45)⟩,⟨⟨Z565,(R (R Z4881 u38 38) u102 102),Z565,Z565⟩,⟨Z1371,(R (R Z5534 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7081,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z5056,Z988,Z988⟩,⟨Z1616,Z5773,Z1616,Z1616⟩,⟨(R u113 Z2712 113),(R Z7530 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z276,(R Z4274 u84 84),Z276,Z276⟩,⟨(R Z1146 u94 94),(R Z5207 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1883,Z6478,Z1883,Z1883⟩,⟨(R u113 Z2937 113),(R Z7759 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z392,(R (R Z4776 u38 38) u102 102),Z392,Z392⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5363 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u107 Z2230 107),(R Z6847 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u45 Z634 45),(R Z4915 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1415,(R Z5569 u60 60),Z1415,Z1415⟩,⟨(R u113 Z2506 113),(R (R Z7206 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R (R (R Z5085 u60 60) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1660,(R (R Z5826 u38 38) u102 102),Z1660,Z1660⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7598 u30 30) u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z323,Z4466,Z323,Z323⟩,⟨Z1165,(R (R Z5239 u38 38) u102 102),Z1165,Z1165⟩,⟨Z2017,Z6610,Z2017,Z2017⟩,⟨Z2988,(R (R Z7787 u30 30) u94 94),Z2988,Z2988⟩⟩,⟨⟨Z466,Z4813,Z466,Z466⟩,⟨Z1290,Z5431,Z1290,Z1290⟩,⟨(R u112 (R u107 Z2274 107) 112),(R (R Z6908 u30 30) u94 94),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3235⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4941 u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1504,(R Z5614 u60 60),Z1504,Z1504⟩,⟨(R u49 Z2523 49),Z7269,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4978,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,Z5671,Z1582,Z1582⟩,⟨(R u49 Z2579 49),Z7440,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4008,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1091,(R (R Z5135 u60 60) u78 78),Z1091,Z1091⟩,⟨(R Z1780 u102 102),(R (R Z6134 u30 30) u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2837 u120 120),(R (R Z7659 u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z350,(R Z4733 u78 78),Z350,Z350⟩,⟨Z1190,Z5276,Z1190,Z1190⟩,⟨Z2082,Z6781,Z2082,Z2082⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z522 43),(R Z4856 u60 60),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1342,Z5508,Z1342,Z1342⟩,⟨(R u109 Z2326 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,Z5019,Z941,Z941⟩,⟨Z1603,(R (R (R Z5729 u38 38) u60 60) u102 102),Z1603,Z1603⟩,⟨Z2668,Z7485,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1125,Z1125⟩,⟨Z1860,Z6334,Z1860,Z1860⟩,⟨(R u56 Z2857 56),Z7729,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4756 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1211 56),(R Z5330 u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2201,(R (R Z6809 u30 30) u94 94),Z2201,Z2201⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 Z582 16),(R Z4901 u60 60),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1398,Z5544,Z1398,Z1398⟩,⟨(R u112 (R Z2482 u111 111) 112),Z7092,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,(R Z5061 u78 78),Z993,Z993⟩,⟨Z1620,(R (R Z5789 u38 38) u102 102),Z1620,Z1620⟩,⟨(R u113 Z2719 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4326,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1150,(R Z5219 u60 60),Z1150,Z1150⟩,⟨Z1887,(R Z6538 u92 92),Z1887,Z1887⟩,⟨Z2963,(R Z7767 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R Z401 u80 80),(R Z4785 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5372 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u107 Z2238 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3186⟩,⟨⟨(R u109 Z663 109),(R Z4921 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1421,(R Z5584 u60 60),Z1421,Z1421⟩,⟨(R u113 Z2510 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨Z1009,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1009,Z1009⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5837 u38 38) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2787,(R (R Z7602 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z330,Z4516,Z330,Z330⟩,⟨Z1173,Z5248,Z1173,Z1173⟩,⟨Z2026,Z6678,Z2026,Z2026⟩,⟨Z2992,(R (R Z7792 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z477,(R (R Z4818 u38 38) u102 102),Z477,Z477⟩,⟨Z1302,Z5448,Z1302,Z1302⟩,⟨(R u107 Z2278 107),(R (R Z6937 u30 30) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3241⟩,⟨⟨(R u16 Z779 16),(R (R Z4949 u60 60) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1510,(R (R Z5625 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2529 49),Z7399,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z4992,Z905,Z905⟩,⟨Z1586,(R (R Z5681 u38 38) u102 102),Z1586,Z1586⟩,⟨(R u113 Z2604 113),(R Z7449 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4038 u60 60),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1096,(R (R Z5145 u60 60) u78 78),Z1096,Z1096⟩,⟨(R u43 Z1792 43),Z6186,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2843 56),Z7675,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z354,Z4738,Z354,Z354⟩,⟨Z1194,(R (R Z5286 u38 38) u102 102),Z1194,Z1194⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6790,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3089⟩,⟨⟨(R u107 Z547 107),(R Z4865 u60 60),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5521,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2335 45),(R (R Z7008 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R (R Z5029 u38 38) u102 102),Z960,Z960⟩,⟨Z1607,(R Z5740 u60 60),Z1607,Z1607⟩,⟨(R (R Z2679 u84 84) u120 120),Z7504,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z244,(R Z4152 u78 78),Z244,Z244⟩,⟨Z1133,(R Z5192 u78 78),Z1133,Z1133⟩,⟨Z1870,(R Z6362 u92 92),Z1870,Z1870⟩,⟨(R u56 Z2864 56),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4765 u60 60) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u56 Z1219 56),(R Z5342 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2205,Z6824,Z2205,Z2205⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z613 u80 80),(R (R Z4905 u78 78) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,(R (R Z5551 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z7125,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R Z5071 u78 78),Z997,Z997⟩,⟨Z1625,(R (R Z5795 u38 38) u102 102),Z1625,Z1625⟩,⟨Z2731,Z7553,Z2731,Z2731⟩⟩,⟨⟨Z300,Z4375,Z300,Z300⟩,⟨Z1154,Z5223,Z1154,Z1154⟩,⟨(R u45 Z1904 45),(R (R Z6570 u30 30) u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2976,(R (R Z7774 u30 30) u94 94),Z2976,Z2976⟩⟩,⟨⟨Z406,(R Z4789 u84 84),Z406,Z406⟩,⟨Z1275,(R (R (R Z5391 u38 38) u84 84) u102 102),Z1275,Z1275⟩,⟨(R u43 Z2244 43),Z6858,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z696 u30 30),Z4926,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1430,Z5591,Z1430,Z1430⟩,⟨(R u113 Z2514 113),(R Z7255 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,⟨Z1063,(R (R (R Z5107 u38 38) u78 78) u102 102),Z1063,Z1063⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5872 u60 60),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u56 Z2797 56),(R (R (R Z7643 u30 30) u92 92) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z334,(R (R Z4560 u38 38) u102 102),Z334,Z334⟩,⟨Z1178,Z5257,Z1178,Z1178⟩,⟨Z2038,Z6719,Z2038,Z2038⟩,⟨Z2996,Z7816,Z2996,Z2996⟩⟩,⟨⟨Z489,Z4826,Z489,Z489⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨(R u45 Z2309 45),Z6959,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u16 Z785 16),Z4953,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1516 u94 94),(R (R Z5631 u38 38) u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2549 113),Z7406,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5004 u38 38) u102 102),Z926,Z926⟩,⟨Z1590,(R Z5705 u60 60),Z1590,Z1590⟩,⟨(R u113 Z2614 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4052 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,(R Z5156 u78 78),Z1102,Z1102⟩,⟨(R u107 Z1827 107),Z6202,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2847 56),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4743 u38 38) u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1198,(R Z5300 u60 60),Z1198,Z1198⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6796 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u107 Z556 107),(R Z4873 u60 60),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1361,(R Z5529 u60 60),Z1361,Z1361⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z7044 u30 30) u94 94),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u84 84),(R (R Z5035 u38 38) u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1611,(R (R Z5762 u38 38) u102 102),Z1611,Z1611⟩,⟨(R u49 Z2688 49),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z268,(R Z4188 u78 78),Z268,Z268⟩,⟨(R Z1142 u94 94),(R Z5198 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1879,(R (R Z6414 u30 30) u94 94),Z1879,Z1879⟩,⟨(R u113 Z2921 113),(R (R (R Z7740 u30 30) u92 92) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z385,Z4770,Z385,Z385⟩,⟨Z1229,(R Z5352 u84 84),Z1229,Z1229⟩,⟨(R u43 Z2225 43),(R Z6840 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4910 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(R (R Z5560 u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2495 49),(R (R Z7141 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,(R (R Z5076 u78 78) u84 84),Z1001,Z1001⟩,⟨(R u16 Z1642 16),(R (R (R Z5820 u38 38) u60 60) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2769,Z7574,Z2769,Z2769⟩⟩,⟨⟨Z319,Z4418,Z319,Z319⟩,⟨Z1158,(R Z5232 u60 60),Z1158,Z1158⟩,⟨(R Z1939 u102 102),(R (R Z6586 u30 30) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2983,(R (R Z7781 u30 30) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z440 65),(R Z4798 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1281,(R (R Z5405 u60 60) u84 84),Z1281,Z1281⟩,⟨(R u107 Z2270 107),Z6882,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3210 u94 94)⟩,⟨⟨Z764,Z4935,Z764,Z764⟩,⟨(R Z1489 u30 30),Z5606,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩⟩,⟨⟨⟨Z166,Z3885,Z166,Z166⟩,⟨Z1071,(R Z5115 u78 78),Z1071,Z1071⟩,⟨Z1731,(R Z5990 u92 92),Z1731,Z1731⟩,⟨Z2827,(R Z7649 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z341,(R (R Z4628 u38 38) u102 102),Z341,Z341⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨(R Z2046 u111 111),Z6736,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u43 Z3018 43),Z7843,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z501,Z4837,Z501,Z501⟩,⟨Z1315,(R Z5478 u60 60),Z1315,Z1315⟩,⟨(R u109 Z2314 109),Z6970,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3264⟩,⟨⟨(R u16 Z794 16),Z4964,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1573,Z5653,Z1573,Z1573⟩,⟨(R u113 Z2553 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4972,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R (R Z5664 u38 38) u102 102),Z1578,Z1578⟩,⟨(R u113 Z2558 113),Z7429,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z3998,Z178,Z178⟩,⟨Z1083,(R Z5126 u78 78),Z1083,Z1083⟩,⟨Z1771,(R (R Z6066 u30 30) u94 94),Z1771,Z1771⟩,⟨(R Z2834 u120 120),(R (R Z7656 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z346,(R Z4726 u60 60),Z346,Z346⟩,⟨Z1187,Z5271,Z1187,Z1187⟩,⟨(R u56 Z2059 56),Z6759,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3037 107),Z7850,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4847,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1323,(R (R Z5487 u38 38) u102 102),Z1323,Z1323⟩,⟨(R u109 Z2323 109),(R (R Z7001 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),Z5014,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1600,Z5716,Z1600,Z1600⟩,⟨(R u56 Z2634 56),(R (R Z7460 u30 30) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4091 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1114,Z1114⟩,⟨Z1850,(R Z6310 u92 92),Z1850,Z1850⟩,⟨(R u56 Z2852 56),(R (R Z7702 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4752 u78 78) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1207,(R (R Z5324 u60 60) u84 84),Z1207,Z1207⟩,⟨Z2180,Z6803,Z2180,Z2180⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z576 16),(R (R Z4882 u38 38) u102 102),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1383,Z5536,Z1383,Z1383⟩,⟨(R u112 Z2472 112),(R (R Z7086 u30 30) u94 94),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,(R (R Z5057 u78 78) u84 84),Z990,Z990⟩,⟨Z1617,(R Z5776 u60 60),Z1617,Z1617⟩,⟨(R u113 Z2713 113),(R (R Z7531 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,(R (R (R Z4284 u38 38) u84 84) u102 102),Z285,Z285⟩,⟨(R Z1147 u94 94),Z5209,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1884,(R (R Z6498 u30 30) u94 94),Z1884,Z1884⟩,⟨Z2942,(R Z7760 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z395,(R Z4781 u60 60),Z395,Z395⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R Z5365 u38 38) u84 84) u102 102),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),(R (R Z6849 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u109 Z657 109),(R (R Z4918 u60 60) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1416,Z5570,Z1416,Z1416⟩,⟨(R u113 Z2507 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1006,(R (R Z5086 u78 78) u84 84),Z1006,Z1006⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R Z5827 u38 38) u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z7599 u30 30) u94 94),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z325,Z4470,Z325,Z325⟩,⟨Z1166,(R Z5244 u60 60),Z1166,Z1166⟩,⟨Z2020,Z6618,Z2020,Z2020⟩,⟨Z2989,(R (R Z7788 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z471,Z4814,Z471,Z471⟩,⟨Z1292,(R (R Z5435 u38 38) u102 102),Z1292,Z1292⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6916,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3236⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4942 u84 84),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1506,Z5615,Z1506,Z1506⟩,⟨(R u49 Z2525 49),Z7288,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4981,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R (R Z5672 u38 38) u102 102),Z1583,Z1583⟩,⟨(R u49 Z2588 49),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z4012,Z189,Z189⟩,⟨Z1093,(R Z5136 u78 78),Z1093,Z1093⟩,⟨Z1781,Z6158,Z1781,Z1781⟩,⟨(R Z2838 u120 120),Z7672,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z351,Z4734,Z351,Z351⟩,⟨Z1191,(R (R Z5277 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u112 Z2084 112),(R (R Z6784 u30 30) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z531 43),Z4857,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,Z5511,Z1343,Z1343⟩,⟨(R u109 Z2327 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z957,Z5020,Z957,Z957⟩,⟨Z1604,(R (R Z5730 u38 38) u102 102),Z1604,Z1604⟩,⟨(R Z2675 u120 120),(R (R Z7492 u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4126 u78 78) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R (R Z5180 u60 60) u78 78),Z1127,Z1127⟩,⟨Z1862,Z6338,Z1862,Z1862⟩,⟨(R u56 Z2858 56),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4758 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u56 Z1214 56),(R (R (R Z5332 u38 38) u84 84) u102 102),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2202,(R Z6819 u92 92),Z2202,Z2202⟩,(R u109 Z3137 109)⟩,⟨⟨Z593,(R Z4902 u60 60),Z593,Z593⟩,⟨Z1399,(R Z5548 u60 60),Z1399,Z1399⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z7094,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z994,(R Z5063 u78 78),Z994,Z994⟩,⟨Z1622,(R (R Z5790 u38 38) u102 102),Z1622,Z1622⟩,⟨(R u113 Z2720 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4337 u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1151,Z5220,Z1151,Z1151⟩,⟨Z1888,(R Z6550 u92 92),Z1888,Z1888⟩,⟨Z2965,(R (R Z7771 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z403 u80 80),(R Z4786 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,(R (R (R Z5374 u38 38) u84 84) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2239 107),(R (R Z6853 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3195⟩,⟨⟨(R u109 Z664 109),Z4923,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1424,(R Z5585 u60 60),Z1424,Z1424⟩,⟨(R u113 Z2511 113),Z7244,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨Z1042,(R Z5100 u78 78),Z1042,Z1042⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5850 u60 60),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u56 Z2790 56),(R (R Z7603 u30 30) u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z331,(R (R Z4524 u38 38) u102 102),Z331,Z331⟩,⟨Z1175,(R (R Z5250 u38 38) u102 102),Z1175,Z1175⟩,⟨Z2028,Z6690,Z2028,Z2028⟩,⟨Z2993,(R (R Z7793 u30 30) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z478,(R Z4823 u60 60),Z478,Z478⟩,⟨Z1304,(R Z5451 u60 60),Z1304,Z1304⟩,⟨(R u45 Z2299 45),Z6942,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3246⟩,⟨⟨(R u16 Z780 16),(R Z4950 u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1513 u94 94),(R (R Z5626 u38 38) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2530 49),(R Z7401 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R (R Z4994 u38 38) u102 102),Z906,Z906⟩,⟨Z1587,(R (R (R Z5684 u38 38) u60 60) u102 102),Z1587,Z1587⟩,⟨(R u113 Z2605 113),(R Z7450 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4040 u60 60),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1098,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1098,Z1098⟩,⟨(R u107 Z1815 107),Z6190,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2844 56),Z7678,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z355 16),Z4739,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1195,(R (R (R Z5289 u38 38) u60 60) u102 102),Z1195,Z1195⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6792,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3095⟩,⟨⟨(R u107 Z548 107),Z4866,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5522,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2336 45),Z7031,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,(R (R Z5030 u38 38) u102 102),Z962,Z962⟩,⟨Z1608,(R Z5750 u60 60),Z1608,Z1608⟩,⟨(R (R Z2680 u84 84) u120 120),Z7506,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R (R Z4158 u38 38) u78 78) u102 102),Z247,Z247⟩,⟨Z1134,(R Z5194 u84 84),Z1134,Z1134⟩,⟨Z1873,(R (R Z6366 u30 30) u94 94),Z1873,Z1873⟩,⟨(R u56 Z2865 56),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z380,(R Z4766 u78 78),Z380,Z380⟩,⟨(R u56 Z1220 56),(R (R (R Z5344 u38 38) u84 84) u102 102),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2206,Z6828,Z2206,Z2206⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4907 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1407 u92 92),(R Z5556 u60 60),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2490 49),(R Z7134 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,(R Z5072 u78 78),Z998,Z998⟩,⟨Z1630,Z5801,Z1630,Z1630⟩,⟨Z2734,Z7557,Z2734,Z2734⟩⟩,⟨⟨Z308,Z4378,Z308,Z308⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨(R u45 Z1905 45),(R (R Z6574 u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2978,(R (R Z7776 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4791 u38 38) u84 84) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1276,(R (R (R (R Z5394 u38 38) u60 60) u84 84) u102 102),Z1276,Z1276⟩,⟨(R u43 Z2246 43),Z6875,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3207 u94 94)⟩,⟨⟨Z724,Z4927,Z724,Z724⟩,⟨(R Z1437 u60 60),(R Z5595 u60 60),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2515 113),(R Z7256 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩⟩,⟨⟨⟨Z163,Z3882,Z163,Z163⟩,⟨Z1065,(R Z5108 u78 78),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5962,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2802,(R Z7646 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z335,(R (R Z4592 u38 38) u102 102),Z335,Z335⟩,⟨Z1179,Z5258,Z1179,Z1179⟩,⟨Z2041,(R (R Z6722 u30 30) u94 94),Z2041,Z2041⟩,⟨Z2997,Z7833,Z2997,Z2997⟩⟩,⟨⟨Z495,(R (R Z4830 u38 38) u102 102),Z495,Z495⟩,⟨Z1309,(R Z5461 u60 60),Z1309,Z1309⟩,⟨(R u45 Z2310 45),(R Z6961 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u16 Z788 16),(R (R Z4958 u38 38) u102 102),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1517 u94 94),(R Z5635 u60 60),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2550 113),Z7407,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R Z5009 u60 60),Z927,Z927⟩,⟨Z1591,(R Z5706 u60 60),Z1591,Z1591⟩,⟨(R u113 Z2616 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4070,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z6206,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2848 56),(R Z7693 u92 92),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z359,(R Z4748 u60 60),Z359,Z359⟩,⟨Z1200,(R Z5310 u60 60),Z1200,Z1200⟩,⟨Z2155,(R (R Z6797 u30 30) u94 94),Z2155,Z2155⟩,(R Z3102 u92 92)⟩,⟨⟨(R u107 Z557 107),(R (R Z4876 u38 38) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1362,Z5531,Z1362,Z1362⟩,⟨(R u109 Z2361 109),Z7068,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u84 84),(R Z5044 u60 60),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1612,(R (R (R Z5765 u38 38) u60 60) u102 102),Z1612,Z1612⟩,⟨(R u49 Z2694 49),(R Z7523 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4202,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1143 u94 94),(R (R (R Z5200 u38 38) u84 84) u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1880,Z6450,Z1880,Z1880⟩,⟨(R u113 Z2924 113),(R Z7745 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z386,Z4771,Z386,Z386⟩,⟨Z1230,(R (R (R Z5355 u38 38) u84 84) u102 102),Z1230,Z1230⟩,⟨(R u107 Z2226 107),(R Z6843 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3153⟩,⟨⟨Z618,(R Z4911 u78 78),Z618,Z618⟩,⟨(R Z1411 u92 92),(R (R (R Z5563 u38 38) u60 60) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2499 49),(R (R Z7142 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1002,(R (R Z5077 u78 78) u84 84),Z1002,Z1002⟩,⟨Z1643,(R (R Z5821 u38 38) u102 102),Z1643,Z1643⟩,⟨Z2778,(R (R Z7579 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z320,Z4426,Z320,Z320⟩,⟨Z1160,Z5233,Z1160,Z1160⟩,⟨Z1996,(R (R Z6590 u30 30) u94 94),Z1996,Z1996⟩,⟨Z2984,(R (R Z7782 u30 30) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4805 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,(R (R Z5415 u60 60) u84 84),Z1283,Z1283⟩,⟨(R u107 Z2271 107),Z6887,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3211⟩,⟨⟨Z767,Z4936,Z767,Z767⟩,⟨(R Z1490 u30 30),Z5608,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2519 113),(R (R Z7262 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩⟩,⟨⟨⟨Z167,Z3886,Z167,Z167⟩,⟨Z1072,(R Z5117 u78 78),Z1072,Z1072⟩,⟨Z1745,(R (R Z5994 u30 30) u94 94),Z1745,Z1745⟩,⟨Z2828,(R (R Z7652 u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨Z342,(R (R (R Z4640 u38 38) u60 60) u102 102),Z342,Z342⟩,⟨Z1183,Z5267,Z1183,Z1183⟩,⟨(R Z2047 u111 111),(R Z6738 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3028 107),Z7844,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z505,Z4838,Z505,Z505⟩,⟨Z1316,(R (R Z5481 u38 38) u102 102),Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R (R Z6973 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u56 Z3266 56)⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z4965,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1574,(R (R Z5655 u38 38) u102 102),Z1574,Z1574⟩,⟨(R u113 Z2554 113),Z7419,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4976 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,(R Z5669 u60 60),Z1579,Z1579⟩,⟨Z2575,Z7430,Z2575,Z2575⟩⟩,⟨⟨Z182,Z4002,Z182,Z182⟩,⟨Z1089,(R Z5128 u78 78),Z1089,Z1089⟩,⟨(R Z1778 u102 102),Z6086,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2835 u120 120),(R (R Z7657 u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z347,(R Z4728 u60 60),Z347,Z347⟩,⟨Z1188,(R Z5274 u60 60),Z1188,Z1188⟩,⟨(R u56 Z2068 56),Z6760,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3041 107),Z7851,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z511 u78 78),Z4848,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(R Z5496 u60 60),Z1327,Z1327⟩,⟨(R u109 Z2324 109),(R (R Z7002 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z5015,Z934,Z934⟩,⟨Z1601,(R Z5722 u60 60),Z1601,Z1601⟩,⟨(R u56 Z2647 56),Z7463,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4092 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,(R (R (R (R Z5169 u38 38) u60 60) u78 78) u102 102),Z1122,Z1122⟩,⟨Z1853,(R (R Z6314 u30 30) u94 94),Z1853,Z1853⟩,⟨(R u56 Z2853 56),(R (R Z7703 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z365,(R Z4754 u78 78),Z365,Z365⟩,⟨(R u56 Z1208 56),(R Z5328 u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2195,Z6805,Z2195,Z2195⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z577 16),Z4887,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1385,(R Z5539 u60 60),Z1385,Z1385⟩,⟨(R u112 Z2475 112),Z7088,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z991,(R Z5059 u78 78),Z991,Z991⟩,⟨Z1618,(R Z5786 u60 60),Z1618,Z1618⟩,⟨(R u113 Z2714 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4318,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1148,(R (R Z5214 u38 38) u102 102),Z1148,Z1148⟩,⟨Z1885,Z6522,Z1885,Z1885⟩,⟨Z2946,(R Z7762 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z398,Z4782,Z398,Z398⟩,⟨(R Z1251 u120 120),(R (R Z5370 u60 60) u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u107 Z2233 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3182 u30 30)⟩,⟨⟨(R u109 Z659 109),(R Z4919 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,(R Z5574 u60 60),Z1418,Z1418⟩,⟨(R u113 Z2508 113),(R (R Z7229 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1007,(R (R Z5087 u78 78) u84 84),Z1007,Z1007⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R (R Z5835 u38 38) u60 60) u102 102),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2785 u102 102),(R (R Z7600 u30 30) u94 94),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z328,(R (R Z4484 u38 38) u102 102),Z328,Z328⟩,⟨Z1167,Z5246,Z1167,Z1167⟩,⟨Z2021,Z6638,Z2021,Z2021⟩,⟨Z2990,(R (R Z7790 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z472,Z4815,Z472,Z472⟩,⟨Z1293,(R Z5440 u60 60),Z1293,Z1293⟩,⟨(R u107 Z2276 107),Z6933,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3237⟩,⟨⟨(R Z776 u111 111),(R (R (R Z4944 u38 38) u84 84) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,Z5616,Z1507,Z1507⟩,⟨(R u49 Z2526 49),Z7289,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R (R Z4983 u38 38) u102 102),Z894,Z894⟩,⟨Z1584,(R Z5677 u60 60),Z1584,Z1584⟩,⟨(R u113 Z2602 113),(R Z7445 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4018 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1094,(R Z5138 u78 78),Z1094,Z1094⟩,⟨(R Z1782 u102 102),Z6174,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2841 56),Z7673,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z352,(R Z4735 u84 84),Z352,Z352⟩,⟨Z1192,(R Z5282 u60 60),Z1192,Z1192⟩,⟨(R u112 Z2093 112),Z6785,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3047⟩,⟨⟨(R u107 Z542 107),Z4858,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1353,Z5515,Z1353,Z1353⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7006 u30 30) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R Z5021 u38 38) u102 102),Z958,Z958⟩,⟨Z1605,(R (R Z5731 u38 38) u102 102),Z1605,Z1605⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7502 u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4138 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R (R Z5190 u60 60) u78 78),Z1128,Z1128⟩,⟨Z1867,Z6354,Z1867,Z1867⟩,⟨(R u56 Z2859 56),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1216 56),(R (R Z5337 u60 60) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2203,(R (R Z6820 u30 30) u94 94),Z2203,Z2203⟩,(R u109 Z3139 109)⟩,⟨⟨Z606,Z4903,Z606,Z606⟩,⟨Z1400,Z5549,Z1400,Z1400⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R Z7098 u30 30) u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z995,(R (R (R Z5065 u38 38) u78 78) u102 102),Z995,Z995⟩,⟨Z1623,(R (R (R Z5793 u38 38) u60 60) u102 102),Z1623,Z1623⟩,⟨(R u113 Z2725 113),(R (R Z7537 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4340 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1152,Z5221,Z1152,Z1152⟩,⟨Z1889,(R Z6554 u92 92),Z1889,Z1889⟩,⟨(R Z2970 u60 60),(R (R Z7772 u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4787 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1255,(R (R Z5379 u60 60) u84 84),Z1255,Z1255⟩,⟨(R u107 Z2240 107),(R (R Z6854 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3198⟩,⟨⟨(R Z665 u78 78),Z4924,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1425,Z5586,Z1425,Z1425⟩,⟨(R u113 Z2512 113),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3472⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,⟨Z1044,(R Z5102 u78 78),Z1044,Z1044⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5851 u60 60),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2795 56),(R (R Z7604 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z332,Z4552,Z332,Z332⟩,⟨Z1176,(R Z5255 u60 60),Z1176,Z1176⟩,⟨Z2032,Z6694,Z2032,Z2032⟩,⟨Z2994,(R (R Z7795 u30 30) u94 94),Z2994,Z2994⟩⟩,⟨⟨Z480,Z4824,Z480,Z480⟩,⟨Z1305,Z5453,Z1305,Z1305⟩,⟨(R u45 Z2300 45),Z6954,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3252⟩,⟨⟨(R u16 Z782 16),(R Z4951 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1514 u94 94),(R (R (R Z5629 u38 38) u60 60) u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2531 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z4999 u60 60),Z907,Z907⟩,⟨Z1588,(R (R Z5685 u38 38) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2612 113),(R Z7452 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z4042,Z194,Z194⟩,⟨Z1099,(R Z5151 u78 78),Z1099,Z1099⟩,⟨(R u107 Z1818 107),(R Z6194 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2845 56),Z7679,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z356,Z4740,Z356,Z356⟩,⟨Z1196,(R (R Z5290 u38 38) u102 102),Z1196,Z1196⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6794,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3099⟩,⟨⟨(R u107 Z551 107),Z4867,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5524 u38 38) u102 102),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2339 45),Z7032,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R (R Z5033 u38 38) u60 60) u102 102),Z979,Z979⟩,⟨Z1609,(R (R Z5753 u38 38) u102 102),Z1609,Z1609⟩,⟨Z2681,Z7507,Z2681,Z2681⟩⟩,⟨⟨Z249,(R (R (R Z4160 u38 38) u78 78) u102 102),Z249,Z249⟩,⟨Z1137,(R Z5195 u84 84),Z1137,Z1137⟩,⟨Z1875,Z6382,Z1875,Z1875⟩,⟨Z2893,(R (R (R Z7738 u30 30) u92 92) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z382,(R Z4767 u78 78),Z382,Z382⟩,⟨(R u56 Z1221 56),(R (R Z5349 u60 60) u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2213 43),(R Z6829 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z615 u92 92),(R Z4908 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1408 u92 92),Z5558,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2492 49),(R Z7136 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R Z5074 u78 78) u84 84),Z999,Z999⟩,⟨(R u16 Z1631 16),(R Z5814 u60 60),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2749 56),Z7558,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z309,(R (R Z4392 u38 38) u102 102),Z309,Z309⟩,⟨Z1156,Z5225,Z1156,Z1156⟩,⟨(R Z1913 u38 38),(R (R Z6578 u30 30) u94 94),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2979,(R (R Z7777 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4796 u60 60) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1278,(R (R (R Z5395 u38 38) u84 84) u102 102),Z1278,Z1278⟩,⟨(R u43 Z2251 43),Z6877,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u16 Z732 16),(R (R Z4929 u38 38) u102 102),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1466,Z5596,Z1466,Z1466⟩,⟨(R u113 Z2516 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3493⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,⟨Z1067,(R (R Z5112 u60 60) u78 78),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5974,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2804,(R Z7647 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z336,(R (R Z4624 u38 38) u102 102),Z336,Z336⟩,⟨Z1180,(R (R Z5260 u38 38) u102 102),Z1180,Z1180⟩,⟨(R Z2043 u111 111),Z6727,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2998,Z7834,Z2998,Z2998⟩⟩,⟨⟨Z499,Z4831,Z499,Z499⟩,⟨Z1310,(R (R Z5465 u38 38) u102 102),Z1310,Z1310⟩,⟨(R u45 Z2311 45),(R (R Z6962 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u16 Z789 16),Z4960,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1518,(R Z5650 u60 60),Z1518,Z1518⟩,⟨(R u113 Z2551 113),Z7410,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z930 u84 84),Z5011,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1592,(R (R Z5709 u38 38) u102 102),Z1592,Z1592⟩,⟨(R u113 Z2617 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4076,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1107,(R (R Z5162 u60 60) u78 78),Z1107,Z1107⟩,⟨Z1833,Z6214,Z1833,Z1833⟩,⟨(R u56 Z2849 56),(R (R Z7697 u30 30) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z360,Z4749,Z360,Z360⟩,⟨Z1201,(R Z5311 u60 60),Z1201,Z1201⟩,⟨Z2175,Z6798,Z2175,Z2175⟩,(R Z3103 u92 92)⟩,⟨⟨(R u107 Z558 107),(R (R Z4877 u38 38) u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1363,Z5532,Z1363,Z1363⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7072 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u84 84),(R Z5054 u60 60),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1614,(R (R Z5766 u38 38) u102 102),Z1614,Z1614⟩,⟨(R u49 Z2700 49),(R Z7526 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4224 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1144,(R (R Z5205 u60 60) u84 84),Z1144,Z1144⟩,⟨Z1881,(R Z6454 u92 92),Z1881,Z1881⟩,⟨(R u113 Z2928 113),(R Z7754 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z389,Z4772,Z389,Z389⟩,⟨Z1235,(R (R Z5360 u60 60) u84 84),Z1235,Z1235⟩,⟨(R u107 Z2228 107),(R Z6844 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3158⟩,⟨⟨(R u45 Z622 45),(R Z4912 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1412,(R (R Z5564 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2502 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,(R (R Z5078 u78 78) u84 84),Z1003,Z1003⟩,⟨(R u16 Z1645 16),(R (R Z5822 u38 38) u102 102),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R (R Z7588 u30 30) u92 92) u94 94),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z321,(R Z4458 u60 60),Z321,Z321⟩,⟨Z1161,Z5234,Z1161,Z1161⟩,⟨Z2000,(R (R Z6594 u30 30) u94 94),Z2000,Z2000⟩,⟨Z2985,(R (R Z7783 u30 30) u94 94),Z2985,Z2985⟩⟩,⟨⟨Z455,(R Z4810 u60 60),Z455,Z455⟩,⟨Z1284,(R (R Z5416 u60 60) u84 84),Z1284,Z1284⟩,⟨(R u107 Z2272 107),Z6889,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3232⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4939 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1492,(R (R Z5609 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2521 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩⟩,⟨⟨⟨Z172,Z3974,Z172,Z172⟩,⟨Z1076,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1076,Z1076⟩,⟨(R Z1754 u38 38),Z5998,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2830,(R (R Z7653 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z343,(R (R Z4644 u38 38) u102 102),Z343,Z343⟩,⟨Z1184,Z5268,Z1184,Z1184⟩,⟨(R Z2048 u111 111),(R (R Z6739 u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3031 107),Z7846,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4841 u38 38) u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,(R (R Z5482 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u109 Z2316 109),Z6978,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3268⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R Z5660 u60 60),Z1575,Z1575⟩,⟨(R u113 Z2555 113),(R Z7424 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28363 ok28363)
