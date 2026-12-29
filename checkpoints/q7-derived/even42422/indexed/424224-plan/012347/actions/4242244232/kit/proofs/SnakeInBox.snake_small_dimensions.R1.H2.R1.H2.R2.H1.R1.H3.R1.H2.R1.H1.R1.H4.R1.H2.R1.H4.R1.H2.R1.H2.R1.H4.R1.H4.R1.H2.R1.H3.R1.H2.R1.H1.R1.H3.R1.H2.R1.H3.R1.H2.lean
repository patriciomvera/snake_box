import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s27206 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13424763366416) (lf 3589) (lf 3589)) (node (lf 10280713976038404) (lf 17065010286620) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 5912387943877872648) (lf 8951012525644864) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66969295) (lf 16786373244940) (lf 66969295) (lf 66969295))) (node (node (lf 20573393543) (lf 25812566062) (lf 20573393543) (lf 20573393543)) (node (lf 14641550861) (lf 17063668112414) (lf 14641550861) (lf 14641550861)) (node (lf 45639) (lf 29975199786) (lf 45639) (lf 45639)) (node (lf 66975475) (lf 13079022697510) (lf 66975475) (lf 66975475))) (node (node (lf 10876100105) (lf 14175560022032) (lf 10876100105) (lf 10876100105)) (node (lf 8470160935) (lf 12804923350060) (lf 8470160935) (lf 8470160935)) (node (lf 25475669) (lf 9638995040264) (lf 25475669) (lf 25475669)) (node (lf 220445) (lf 8390120394250276) (lf 220445) (lf 220445))) (node (node (lf 7610840062175368) (lf 17475181230104) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17062723103) (lf 14182002491438) (lf 17062723103) (lf 17062723103)) (node (lf 29151847) (lf 11014211902476) (lf 29151847) (lf 29151847)) (node (lf 203089) (lf 16245742149692) (lf 203089) (lf 203089)))) (node (node (node (lf 83595) (lf 13214558224408) (lf 83595) (lf 83595)) (node (lf 31052353159) (lf 13218583964700) (lf 31052353159) (lf 31052353159)) (node (lf 16108059722890) (lf 34156379256) (lf 16108059722890) (lf 16108059722890)) (node (lf 8813030826419378) (lf 11703823127566) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 37558923) (lf 48842298) (lf 37558923) (lf 37558923)) (node (lf 8468059687) (lf 8738939655454750) (lf 8468059687) (lf 8468059687)) (node (lf 114327) (lf 15352403632164) (lf 114327) (lf 114327)) (node (lf 17557085600958) (lf 31717382200) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 42279565) (lf 11839089432592) (lf 42279565) (lf 42279565)) (node (lf 16255315497) (lf 7049679344792620) (lf 16255315497) (lf 16255315497)) (node (lf 30257029793) (lf 21510516744) (lf 30257029793) (lf 30257029793)) (node (lf 208167) (lf 12254899627050) (lf 208167) (lf 208167))) (node (node (lf 9996488740972556) (lf 6767239608948760) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 34276212383) (lf 17482429013038) (lf 34276212383) (lf 34276212383)) (node (lf 6489412817325690920) (lf 11291505739788) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 217441))) (node (node (node (lf 37032581) (lf 33337176092) (lf 37032581) (lf 37032581)) (node (lf 14107824649) (lf 52465692) (lf 14107824649) (lf 14107824649)) (node (lf 13040393801) (lf 16385201724424) (lf 13040393801) (lf 13040393801)) (node (lf 126583) (lf 6697281838933006) (lf 126583) (lf 126583))) (node (node (lf 9432439138292740) (lf 17481641819208) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 98989) (lf 17065010289704) (lf 98989) (lf 98989)) (node (lf 56994505) (lf 29975148586) (lf 56994505) (lf 56994505)) (node (lf 208131) (lf 16386952846444) (lf 208131) (lf 208131))) (node (node (lf 11416119813) (lf 24465402896) (lf 11416119813) (lf 11416119813)) (node (lf 5658706694147429402) (lf 27693980716) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 117443) (lf 8174200038640648) (lf 117443) (lf 117443)) (node (lf 219447) (lf 16790399776810) (lf 219447) (lf 219447))) (node (node (lf 25677344399) (lf 24467500056) (lf 25677344399) (lf 25677344399)) (node (lf 21998972991544) (lf 30112530486) (lf 21998972991544) (lf 21998972991544)) (node (lf 28628523) (lf 7329638200133644) (lf 28628523) (lf 28628523)) (lf 209261))) (node (node (node (lf 39657095) (lf 15419379335208) (lf 39657095) (lf 39657095)) (node (lf 5372023466279846922) (lf 7892865451577374) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 42563) (lf 16247763818508) (lf 42563) (lf 42563)) (node (lf 31779433) (lf 6696732888421396) (lf 31779433) (lf 31779433))) (node (node (lf 4866635141830415366) (lf 17484863044704) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 63796915) (lf 8950047231737896) (lf 63796915) (lf 63796915)) (node (lf 63003) (lf 29985120316) (lf 63003) (lf 63003)) (node (lf 211217) (lf 6697284791723044) (lf 211217) (lf 211217))) (node (node (lf 40185479) (lf 27686640656) (lf 40185479) (lf 40185479)) (node (lf 8740166173) (lf 13218583964718) (lf 8740166173) (lf 8740166173)) (node (lf 28625477) (lf 13487288907784) (lf 28625477) (lf 28625477)) (node (lf 222127) (lf 8316592432643122) (lf 222127) (lf 222127))) (node (node (lf 15414813339792) (lf 33325903896) (lf 15414813339792) (lf 15414813339792)) (node (lf 15696546595972) (lf 34140126266) (lf 15696546595972) (lf 15696546595972)) (node (lf 25028547102764) (lf 8315212942824460) (lf 25028547102764) (lf 25028547102764)) (lf 210303)))) (node (node (node (node (lf 9735) (lf 13426105548816) (lf 9735) (lf 9735)) (node (lf 45435525) (lf 15416273426460) (lf 45435525) (lf 45435525)) (node (lf 28104297097) (lf 28506630216) (lf 28104297097) (lf 28104297097)) (node (lf 62773993) (lf 8598062311177228) (lf 62773993) (lf 62773993))) (node (node (lf 22722978441) (lf 30115938350) (lf 22722978441) (lf 22722978441)) (node (lf 14645746189) (lf 24469072926) (lf 14645746189) (lf 14645746189)) (node (lf 60951) (lf 29980442686) (lf 60951) (lf 60951)) (node (lf 64346845) (lf 22858985514) (lf 64346845) (lf 64346845))) (node (node (lf 18702439554056) (lf 6555170228419600) (lf 18702439554056) (lf 18702439554056)) (node (lf 25683650215) (lf 14591636560940) (lf 25683650215) (lf 25683650215)) (node (lf 115421) (lf 7327988395808776) (lf 115421) (lf 115421)) (node (lf 217375) (lf 12254362756134) (lf 217375) (lf 217375))) (node (node (lf 14864921995400) (lf 8736602387921944) (lf 14864921995400) (lf 14864921995400)) (node (lf 8471207455) (lf 17480549957678) (lf 8471207455) (lf 8471207455)) (node (lf 62771943) (lf 9776970865676) (lf 62771943) (lf 62771943)) (node (lf 214357) (lf 16798721298492) (lf 214357) (lf 214357)))) (node (node (node (lf 6836920372497540) (lf 15419375140888) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8104935117636742) (lf 17479207775260) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 6020685853485732878) (lf 15343537888264) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 25579782195284) (lf 16239308625934) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 53288587) (lf 17479754382394) (lf 53288587) (lf 53288587)) (node (lf 14914706987) (lf 33327476766) (lf 14914706987) (lf 14914706987)) (node (lf 8670640303869078) (lf 16385209064484) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33354337) (lf 27959271484) (lf 33354337) (lf 33354337))) (node (node (lf 54862473) (lf 23123220496) (lf 54862473) (lf 54862473)) (node (lf 16257413657) (lf 8949635451745324) (lf 16257413657) (lf 16257413657)) (node (lf 15491736383648) (lf 16239307053064) (lf 15491736383648) (lf 15491736383648)) (node (lf 203051) (lf 22832771114) (lf 203051) (lf 203051))) (node (node (lf 9998691925764108) (lf 7470927055968280) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 34275683999) (lf 17072526508078) (lf 34275683999) (lf 34275683999)) (node (lf 61197993) (lf 21511567372) (lf 61197993) (lf 61197993)) (lf 197987))) (node (node (node (lf 39131781) (lf 26213899294) (lf 39131781) (lf 39131781)) (node (lf 44387977) (lf 58769436) (lf 44387977) (lf 44387977)) (node (lf 23100636303376) (lf 14521858017292) (lf 23100636303376) (lf 23100636303376)) (node (lf 33353271) (lf 15962004813838) (lf 33353271) (lf 33353271))) (node (node (lf 11839114384516) (lf 58769443) (lf 11839114384516) (lf 11839114384516)) (node (lf 86673) (lf 7893828866436136) (lf 86673) (lf 86673)) (node (lf 65389273) (lf 14527771484202) (lf 65389273) (lf 65389273)) (node (lf 200969) (lf 11429460593700) (lf 200969) (lf 200969))) (node (node (lf 40184467) (lf 6768200607888400) (lf 40184467) (lf 40184467)) (node (lf 25684698795) (lf 34136456236) (lf 25684698795) (lf 25684698795)) (node (lf 124651) (lf 6696731277808648) (lf 124651) (lf 124651)) (node (lf 210235) (lf 8598066337709098) (lf 210235) (lf 210235))) (node (node (lf 7824008820894862) (lf 7049676660438040) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 36419) (lf 8951423500331062) (lf 36419) (lf 36419)) (node (lf 65919723) (lf 5992769489751052) (lf 65919723) (lf 65919723)) (lf 218023))) (node (node (node (lf 52252295) (lf 13425307579436) (lf 52252295) (lf 52252295)) (node (lf 31590274699) (lf 6556134180149278) (lf 31590274699) (lf 31590274699)) (node (lf 108179) (lf 15346760698894) (lf 108179) (lf 108179)) (node (lf 6777679273082794040) (lf 11429486808100) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 27821153927) (lf 6554757911556112) (lf 27821153927) (lf 27821153927)) (node (lf 64317077) (lf 8950596987555880) (lf 64317077) (lf 64317077)) (node (lf 113355) (lf 32002333756) (lf 113355) (lf 113355)) (node (lf 220433) (lf 16239836557348) (lf 220433) (lf 220433))) (node (node (lf 48053911) (lf 34129116176) (lf 48053911) (lf 48053911)) (node (lf 21723557156892) (lf 14592978742318) (lf 21723557156892) (lf 21723557156892)) (node (lf 26511909) (lf 16373517940744) (lf 26511909) (lf 26511909)) (node (lf 206149) (lf 31165806648) (lf 206149) (lf 206149))) (node (node (lf 18979) (lf 8953893374980120) (lf 18979) (lf 18979)) (node (lf 60658375) (lf 8952248670928954) (lf 60658375) (lf 60658375)) (node (lf 121573) (lf 8315762698642444) (lf 121573) (lf 121573)) (lf 203137)))) (node (node (node (node (lf 75397) (lf 15419373043728) (lf 75397) (lf 75397)) (node (lf 7394316839) (lf 25786604572) (lf 7394316839) (lf 7394316839)) (node (lf 8177645701663940) (lf 28508203086) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 122577) (lf 8177086793555980) (lf 122577) (lf 122577))) (node (node (lf 7047339141565572) (lf 13425310200886) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 23264578189) (lf 6768202486936606) (lf 23264578189) (lf 23264578189)) (node (lf 111303) (lf 14522669618212) (lf 111303) (lf 111303)) (node (lf 65657052) (lf 15965777612842) (lf 65657052) (lf 65657052))) (node (node (lf 28089589389) (lf 11564211523600) (lf 28089589389) (lf 28089589389)) (node (lf 16930540709030) (lf 6556823253969964) (lf 16930540709030) (lf 16930540709030)) (node (lf 65119) (lf 9776435043336) (lf 65119) (lf 65119)) (node (lf 202021) (lf 15965226037286) (lf 202021) (lf 202021))) (node (node (lf 15482395) (lf 6766964731039768) (lf 15482395) (lf 15482395)) (node (lf 17062194735) (lf 54041646) (lf 17062194735) (lf 17062194735)) (node (lf 64868007) (lf 8313288797461516) (lf 64868007) (lf 64868007)) (node (lf 214359) (lf 8176268870715454) (lf 214359) (lf 214359)))) (node (node (node (lf 9703941) (lf 26220194844) (lf 9703941) (lf 9703941)) (node (lf 5513169417) (lf 15418152481820) (lf 5513169417) (lf 5513169417)) (node (lf 32132931215) (lf 14522662278152) (lf 32132931215) (lf 32132931215)) (node (lf 65399525) (lf 8314800894396430) (lf 65399525) (lf 65399525))) (node (node (lf 72205) (lf 14594751899712) (lf 72205) (lf 72205)) (node (lf 14910508559) (lf 8952244912832542) (lf 14910508559) (lf 14910508559)) (node (lf 23374361) (lf 29974100006) (lf 23374361) (lf 23374361)) (node (lf 51572699200) (lf 32791128124) (lf 51572699200) (lf 51572699200))) (node (node (lf 13380115) (lf 13213483686928) (lf 13380115) (lf 13380115)) (node (lf 10985779033828376) (lf 7894516598079532) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 54885) (lf 11288263542792) (lf 54885) (lf 54885)) (node (lf 210223) (lf 16240641863722) (lf 210223) (lf 210223))) (node (node (lf 10069198377858062) (lf 12527360039960) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17480567059614) (lf 8738530559816758) (lf 17480567059614) (lf 17480567059614)) (node (lf 33481411241) (lf 16239308101644) (lf 33481411241) (lf 33481411241)) (lf 204137))) (node (node (node (lf 51718789) (lf 51199006) (lf 51718789) (lf 51718789)) (node (lf 61166245) (lf 17482429013020) (lf 61166245) (lf 61166245)) (node (lf 59089615) (lf 28356671500) (lf 59089615) (lf 59089615)) (node (lf 65400503) (lf 7331837491841038) (lf 65400503) (lf 65400503))) (node (node (lf 73231) (lf 65073219) (lf 73231) (lf 73231)) (node (lf 10770410849977362) (lf 8738528680768552) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 65385113) (lf 16247771682858) (lf 65385113) (lf 65385113)) (node (lf 203021) (lf 11704337454116) (lf 203021) (lf 203021))) (node (node (lf 14588969297028) (lf 8949631693648912) (lf 14588969297028) (lf 14588969297028)) (node (lf 17205419664554) (lf 8951009841290284) (lf 17205419664554) (lf 17205419664554)) (node (lf 100003) (lf 8596687384761352) (lf 100003) (lf 100003)) (node (lf 205117) (lf 8319477576945706) (lf 205117) (lf 205117))) (node (node (lf 30241275545) (lf 8738526533284888) (lf 30241275545) (lf 30241275545)) (node (lf 100933) (lf 7894518477127738) (lf 100933) (lf 100933)) (node (lf 62772939) (lf 8174200575511564) (lf 62772939) (lf 62772939)) (lf 205173))) (node (node (node (lf 9804456457) (lf 14591657289772) (lf 9804456457) (lf 9804456457)) (node (lf 8245948021818506) (lf 7470927861274654) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 6128138514200037396) (lf 29967808526) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17144231350488) (lf 13491071125540) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7258857692533894) (lf 8736188997316624) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 64054420) (lf 34135407656) (lf 64054420) (lf 64054420)) (node (lf 114331) (lf 16386432490600) (lf 114331) (lf 114331)) (node (lf 213273) (lf 14315683870756) (lf 213273) (lf 213273))) (node (node (lf 9857674860046344) (lf 8953892301238288) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740697647) (lf 13219120837678) (lf 8740697647) (lf 8740697647)) (node (lf 61196965) (lf 8386955540200456) (lf 61196965) (lf 61196965)) (node (lf 214345) (lf 15968447265852) (lf 214345) (lf 214345))) (node (node (lf 84643) (lf 17063668104220) (lf 84643) (lf 84643)) (node (lf 8106588688450694) (lf 8739493974675520) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17074789935) (lf 16236615331852) (lf 17074789935) (lf 17074789935)) (lf 13420736819216)))) (node (node (node (node (lf 75399) (lf 11841667356696) (lf 75399) (lf 75399)) (node (lf 5299825134215644166) (lf 30089960476) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8177645701663880) (lf 33341632596) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 119505) (lf 8600948529221644) (lf 119505) (lf 119505))) (node (node (lf 71179) (lf 17479217511478) (lf 71179) (lf 71179)) (node (lf 62216869) (lf 8949633572697118) (lf 62216869) (lf 62216869)) (node (lf 126675) (lf 28362962980) (lf 126675) (lf 126675)) (node (lf 33349183) (lf 23932729394) (lf 33349183) (lf 33349183))) (node (node (lf 54862479) (lf 7259544870211600) (lf 54862479) (lf 54862479)) (node (lf 8739122729) (lf 7260510700989484) (lf 8739122729) (lf 8739122729)) (node (lf 130783) (lf 5991532002289672) (lf 130783) (lf 130783)) (node (lf 197927) (lf 14315952306214) (lf 197927) (lf 197927))) (node (node (lf 49100435) (lf 8737289582694424) (lf 49100435) (lf 49100435)) (node (lf 25954186911) (lf 66649134) (lf 25954186911) (lf 25954186911)) (node (lf 16267907625) (lf 10189287729164) (lf 16267907625) (lf 16267907625)) (lf 207763))) (node (node (node (lf 18094597) (lf 99868) (lf 18094597) (lf 18094597)) (node (lf 14103629321) (lf 14182002491420) (lf 14103629321) (lf 14103629321)) (node (lf 8389164252632206) (lf 29966235656) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65399509) (lf 11701385712654) (lf 65399509) (lf 65399509))) (node (node (lf 4829408839209325572) (lf 17068653080640) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 10633247847107598) (lf 13216704912424) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 31765065) (lf 14523744937002) (lf 31765065) (lf 31765065)) (node (lf 199939) (lf 15970877886544) (lf 199939) (lf 199939))) (node (node (lf 11415071251) (lf 17061789064208) (lf 11415071251) (lf 11415071251)) (node (lf 8471737907) (lf 7472853885685804) (lf 8471737907) (lf 8471737907)) (node (lf 58947) (lf 5992768952880136) (lf 58947) (lf 58947)) (node (lf 202035) (lf 14316489177130) (lf 202035) (lf 202035))) (node (node (lf 21650812559) (lf 17062862806040) (lf 21650812559) (lf 21650812559)) (node (lf 8740698681) (lf 7894517940256822) (lf 8740698681) (lf 8740698681)) (node (lf 33481396905) (lf 6274107029604364) (lf 33481396905) (lf 33481396905)) (lf 200045))) (node (node (node (lf 10228231) (lf 17476666063902) (lf 10228231) (lf 10228231)) (node (lf 87595) (lf 11566090571806) (lf 87595) (lf 87595)) (node (lf 54891153) (lf 14527763619852) (lf 54891153) (lf 54891153)) (node (lf 66973367) (lf 21513664532) (lf 66973367) (lf 66973367))) (node (node (lf 10615529999) (lf 15421668114516) (lf 10615529999) (lf 10615529999)) (node (lf 49114803) (lf 7261197358891048) (lf 49114803) (lf 49114803)) (node (lf 63069) (lf 58488888) (lf 63069) (lf 63069)) (node (lf 200975) (lf 8174478674646052) (lf 200975) (lf 200975))) (node (node (lf 14433815) (lf 8738937776406544) (lf 14433815) (lf 14433815)) (node (lf 8809174868251802) (lf 8741140557774892) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 30724709) (lf 14311925772296) (lf 30724709) (lf 30724709)) (node (lf 213313) (lf 15966836652082) (lf 213313) (lf 213313))) (node (node (lf 30241272465) (lf 26883428376) (lf 30241272465) (lf 30241272465)) (node (lf 15696547384002) (lf 27697650746) (lf 15696547384002) (lf 15696547384002)) (node (lf 8812479994762410) (lf 11701117277196) (lf 8812479994762410) (lf 8812479994762410)) (lf 215971))) (node (node (node (lf 4758337232222555140) (lf 17477875334188) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6051088909) (lf 12528165346334) (lf 6051088909) (lf 6051088909)) (node (lf 7755433910044820) (lf 14522665423892) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 130811) (lf 16377289169956) (lf 130811) (lf 130811))) (node (node (lf 14177456166022) (lf 12801165244432) (lf 14177456166022) (lf 14177456166022)) (node (lf 93751) (lf 8741140020903976) (lf 93751) (lf 93751)) (node (lf 128715) (lf 11013942417416) (lf 128715) (lf 128715)) (node (lf 211229) (lf 8316590553594916) (lf 211229) (lf 211229))) (node (node (lf 21649239689) (lf 12802238986264) (lf 21649239689) (lf 21649239689)) (node (lf 8740695583) (lf 17067426214958) (lf 8740695583) (lf 8740695583)) (node (lf 64342725) (lf 8317823746088968) (lf 64342725) (lf 64342725)) (node (lf 215375) (lf 15969252575292) (lf 215375) (lf 215375))) (node (node (lf 84517) (lf 13216704909340) (lf 84517) (lf 84517)) (node (lf 10890807817) (lf 33336389696) (lf 10890807817) (lf 10890807817)) (node (lf 66969323) (lf 14312462645260) (lf 66969323) (lf 66969323)) (lf 11841665259536))))) (node (node (node (node (node (lf 5637) (lf 12801167619088) (lf 5637) (lf 5637)) (node (lf 10280714512909316) (lf 17477328719900) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 28104298181) (lf 8951424842508352) (lf 28104298181) (lf 28104298181)) (node (lf 34288293583) (lf 6909212438330380) (lf 34288293583) (lf 34288293583))) (node (node (lf 27017941639) (lf 26894700590) (lf 27017941639) (lf 27017941639)) (node (lf 8199096845) (lf 17475986545694) (lf 8199096845) (lf 8199096845)) (node (lf 61017) (lf 41985592) (lf 61017) (lf 61017)) (node (lf 66975467) (lf 15965240741926) (lf 66975467) (lf 66975467))) (node (node (lf 10876099081) (lf 15412515321872) (lf 10876099081) (lf 10876099081)) (node (lf 5588619561984091158) (lf 13217241783340) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25475613) (lf 9638996088840) (lf 25475613) (lf 25475613)) (node (lf 210207) (lf 11704606938150) (lf 210207) (lf 210207))) (node (node (lf 14864921996436) (lf 6062590089247768) (lf 14864921996436) (lf 14864921996436)) (node (lf 8471211567) (lf 14594320924718) (lf 8471211567) (lf 8471211567)) (node (lf 27577895) (lf 5780013988191244) (lf 27577895) (lf 27577895)) (node (lf 209233) (lf 16383181627452) (lf 209233) (lf 209233)))) (node (node (node (lf 99979) (lf 42807320) (lf 99979) (lf 99979)) (node (lf 12529537205382) (lf 47737884) (lf 12529537205382) (lf 12529537205382)) (node (lf 106063) (lf 8952252160589908) (lf 106063) (lf 106063)) (node (lf 125557) (lf 21512089614) (lf 125557) (lf 125557))) (node (node (lf 40704651) (lf 51213370) (lf 40704651) (lf 40704651)) (node (lf 6319525391) (lf 8950045889560606) (lf 6319525391) (lf 6319525391)) (node (lf 126663) (lf 15971281588260) (lf 126663) (lf 126663)) (node (lf 17557083503806) (lf 32791128120) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 28093784717) (lf 6415394811697168) (lf 28093784717) (lf 28093784717)) (node (lf 16255315481) (lf 25009615916) (lf 16255315481) (lf 16255315481)) (node (lf 30255981217) (lf 21510518792) (lf 30255981217) (lf 30255981217)) (node (lf 214313) (lf 6697285597029418) (lf 214313) (lf 214313))) (node (node (lf 9998687764228108) (lf 7048714587756568) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25684700831) (lf 15421642156078) (lf 25684700831) (lf 25684700831)) (node (lf 12674634408824872) (lf 11428944694284) (lf 12674634408824872) (lf 12674634408824872)) (lf 218465))) (node (node (node (lf 39129733) (lf 34142485532) (lf 39129733) (lf 39129733)) (node (lf 10418427941898248) (lf 17069305270300) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 10892382737) (lf 15343538936844) (lf 10892382737) (lf 10892382737)) (node (lf 33354359) (lf 19074674702) (lf 33354359) (lf 33354359))) (node (node (lf 9432439139080708) (lf 54101582) (lf 9432439139080708) (lf 9432439139080708)) (node (lf 88721) (lf 17477328722984) (lf 88721) (lf 88721)) (node (lf 65385173) (lf 14525355555882) (lf 65385173) (lf 65385173)) (node (lf 209815) (lf 5992772710976548) (lf 209815) (lf 209815))) (node (node (lf 9712814068605956) (lf 7893825645210640) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 5660817894048293930) (lf 28499290156) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 120551) (lf 8314937528044552) (lf 120551) (lf 120551)) (node (lf 198969) (lf 6909216464862250) (lf 198969) (lf 198969))) (node (node (lf 7821947101064334) (lf 7893826718952472) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50691745) (lf 33333768246) (lf 50691745) (lf 50691745)) (node (lf 29152811) (lf 8174063136557068) (lf 29152811) (lf 29152811)) (lf 197999))) (node (node (node (lf 43851399) (lf 17065021599784) (lf 43851399) (lf 43851399)) (node (lf 5372024290913567754) (lf 8948396622106654) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 109267) (lf 16385202773004) (lf 109267) (lf 109267)) (node (lf 31779385) (lf 8385582761268244) (lf 31779385) (lf 31779385))) (node (node (lf 21378702987) (lf 17488084270200) (lf 21378702987) (lf 21378702987)) (node (lf 8527424342803602) (lf 26887622696) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6237280849675981850) (lf 31197024316) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 213265) (lf 8315765919867940) (lf 213265) (lf 213265))) (node (node (lf 48050839) (lf 28491950096) (lf 48050839) (lf 48050839)) (node (lf 11122667829090332) (lf 13768341875758) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 28625445) (lf 14311925774344) (lf 28625445) (lf 28625445)) (node (lf 200005) (lf 25517652024) (lf 200005) (lf 200005))) (node (node (lf 15418974878872) (lf 34131213336) (lf 15418974878872) (lf 15418974878872)) (node (lf 101959) (lf 7895480549809210) (lf 101959) (lf 101959)) (node (lf 25028547102764) (lf 8385581687526412) (lf 25028547102764) (lf 25028547102764)) (lf 211867)))) (node (node (node (node (lf 4650039322884967428) (lf 13763241608720) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 60119717) (lf 17477865592860) (lf 60119717) (lf 60119717)) (node (lf 31325522569) (lf 30117249096) (lf 31325522569) (lf 31325522569)) (node (lf 62773969) (lf 7331837223405580) (lf 62773969) (lf 62773969))) (node (node (lf 27017945737) (lf 33328787502) (lf 27017945737) (lf 27017945737)) (node (lf 45438629) (lf 7893827524258846) (lf 45438629) (lf 45438629)) (node (lf 6165082517612825622) (lf 31197053032) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33618516188) (lf 22858987562) (lf 33618516188) (lf 33618516188))) (node (node (lf 18702439553032) (lf 6766276462525456) (lf 18702439553032) (lf 18702439553032)) (node (lf 25683644055) (lf 15416273427500) (lf 25683644055) (lf 25683644055)) (node (lf 113365) (lf 8172413332232200) (lf 113365) (lf 113365)) (node (lf 218399) (lf 8175028698899494) (lf 218399) (lf 218399))) (node (node (lf 79387) (lf 11565285265432) (lf 79387) (lf 79387)) (node (lf 17062196783) (lf 52465710) (lf 17062196783) (lf 17062196783)) (node (lf 64869095) (lf 9776971914252) (lf 64869095) (lf 64869095)) (node (lf 221525) (lf 16386939738172) (lf 221525) (lf 221525)))) (node (node (node (lf 68101) (lf 17064347627544) (lf 68101) (lf 68101)) (node (lf 15829951136902) (lf 13219120837660) (lf 15829951136902) (lf 15829951136902)) (node (lf 6020685853485730830) (lf 29972566024) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65399539) (lf 16376747580430) (lf 65399539) (lf 65399539))) (node (node (lf 44906123) (lf 17480968371258) (lf 44906123) (lf 44906123)) (node (lf 14910510607) (lf 34132786206) (lf 14910510607) (lf 14910510607)) (node (lf 111193) (lf 14522670142502) (lf 111193) (lf 111193)) (node (lf 33354305) (lf 31180509244) (lf 33354305) (lf 33354305))) (node (node (lf 54870673) (lf 8737563386861584) (lf 54870673) (lf 54870673)) (node (lf 16255308313) (lf 7050091661656108) (lf 16255308313) (lf 16255308313)) (node (lf 15491736379552) (lf 5851894024521736) (lf 15491736379552) (lf 15491736379552)) (node (lf 204075) (lf 13079533875242) (lf 204075) (lf 204075))) (node (node (lf 81439) (lf 7893139524179992) (lf 81439) (lf 81439)) (node (lf 13219823971486) (lf 17484844941358) (lf 13219823971486) (lf 13219823971486)) (node (lf 33481412297) (lf 13490529011724) (lf 33481412297) (lf 33481412297)) (lf 199017))) (node (node (node (lf 43326085) (lf 12803741611038) (lf 43326085) (lf 43326085)) (node (lf 61166247) (lf 65073180) (lf 61166247) (lf 61166247)) (node (lf 23102650355728) (lf 15346491738124) (lf 23102650355728) (lf 23102650355728)) (node (lf 65400563) (lf 16236883769358) (lf 65400563) (lf 65400563))) (node (node (lf 23123270282) (lf 58820192) (lf 23123270282) (lf 23123270282)) (node (lf 98961) (lf 8738253802859560) (lf 98961) (lf 98961)) (node (lf 59093657) (lf 15971283161130) (lf 59093657) (lf 59093657)) (node (lf 206089) (lf 8174203796737060) (lf 206089) (lf 206089))) (node (node (lf 40184453) (lf 25002275856) (lf 40184453) (lf 40184453)) (node (lf 25684694683) (lf 7473266202549292) (lf 25684694683) (lf 25684694683)) (node (lf 120515) (lf 6907837511914504) (lf 120515) (lf 120515)) (node (lf 212283) (lf 8387372420466730) (lf 212283) (lf 212283))) (node (node (lf 7824008685366414) (lf 25004373016) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 101059) (lf 8952248134058038) (lf 101059) (lf 101059)) (node (lf 62248651) (lf 11426238319628) (lf 62248651) (lf 62248651)) (lf 199029))) (node (node (node (lf 6977933276680327) (lf 13770112929836) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 12804953031818) (lf 6767240414255134) (lf 12804953031818) (lf 12804953031818)) (node (lf 109141) (lf 14522663851022) (lf 109141) (lf 109141)) (node (lf 17144231350488) (lf 11704364717092) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 27824824975) (lf 6765864145661968) (lf 27824824975) (lf 27824824975)) (node (lf 64309909) (lf 28498241576) (lf 64309909) (lf 64309909)) (node (lf 128733) (lf 15352410447934) (lf 128733) (lf 128733)) (node (lf 198933) (lf 16789594468388) (lf 198933) (lf 198933))) (node (node (lf 78361) (lf 8739899849088016) (lf 78361) (lf 78361)) (node (lf 21723960596508) (lf 15417615608878) (lf 21723960596508) (lf 21723960596508)) (node (lf 62247653) (lf 6909211901459464) (lf 62247653) (lf 62247653)) (node (lf 209221) (lf 31703726136) (lf 209221) (lf 209221))) (node (node (lf 20003) (lf 12528165338140) (lf 20003) (lf 20003)) (node (lf 52792967) (lf 8953897938382906) (lf 52792967) (lf 52792967)) (node (lf 121517) (lf 18806239244) (lf 121517) (lf 121517)) (lf 209281)))) (node (node (node (node (lf 83589) (lf 17061789074960) (lf 83589) (lf 83589)) (node (lf 7394315783) (lf 26862443548) (lf 7394315783) (lf 7394315783)) (node (lf 7614145052117128) (lf 33340059726) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62247633) (lf 8317824282959884) (lf 62247633) (lf 62247633))) (node (node (lf 7048438653193348) (lf 51211318) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31855040165) (lf 25005945886) (lf 31855040165) (lf 31855040165)) (node (lf 126681) (lf 15347303339044) (lf 126681) (lf 126681)) (node (lf 33618516188) (lf 16240655521834) (lf 33618516188) (lf 33618516188))) (node (node (lf 21647138441) (lf 6766963657297936) (lf 21647138441) (lf 21647138441)) (node (lf 16930540709014) (lf 6767929488075820) (lf 16930540709014) (lf 16930540709014)) (node (lf 48671) (lf 6694807132445704) (lf 48671) (lf 48671)) (node (lf 204069) (lf 16240104992806) (lf 204069) (lf 204069))) (node (node (lf 41760403) (lf 22588444696) (lf 41760403) (lf 41760403)) (node (lf 17062194719) (lf 55617582) (lf 17062194719) (lf 17062194719)) (node (lf 60657319) (lf 8383657542163468) (lf 60657319) (lf 60657319)) (node (lf 217431) (lf 8177093504442430) (lf 217431) (lf 217431)))) (node (node (node (lf 18092549) (lf 25007256604) (lf 18092549) (lf 18092549)) (node (lf 14103629349) (lf 17067426214940) (lf 14103629349) (lf 14103629349)) (node (lf 32132404879) (lf 15347295998984) (lf 32132404879) (lf 32132404879)) (node (lf 65399509) (lf 11426506755086) (lf 65399509) (lf 65399509))) (node (node (lf 3896777227) (lf 15418975371328) (lf 3896777227) (lf 3896777227)) (node (lf 14914706959) (lf 23129511976) (lf 14914706959) (lf 14914706959)) (node (lf 25473609) (lf 15349988228134) (lf 25473609) (lf 25473609)) (node (lf 26405222006848) (lf 16380778830910) (lf 26405222006848) (lf 26405222006848))) (node (node (lf 47000211) (lf 13763241597968) (lf 47000211) (lf 47000211)) (node (lf 5624718865320136728) (lf 8738941534502956) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 51747) (lf 7329637663262728) (lf 51747) (lf 51747)) (node (lf 216367) (lf 16790399774762) (lf 216367) (lf 216367))) (node (node (lf 10069198377856014) (lf 12802238995480) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17480567057566) (lf 8949636793922614) (lf 17480567057566) (lf 17480567057566)) (node (lf 65393353) (lf 16789063919628) (lf 65393353) (lf 65393353)) (lf 207209))) (node (node (node (lf 51726981) (lf 15415081746462) (lf 51726981) (lf 51726981)) (node (lf 31317117577) (lf 17072526508060) (lf 31317117577) (lf 31317117577)) (node (lf 54894225) (lf 29967284236) (lf 54894225) (lf 54894225)) (node (lf 66973427) (lf 8177087061991438) (lf 66973427) (lf 66973427))) (node (node (lf 6312697355) (lf 65111672) (lf 6312697355) (lf 6312697355)) (node (lf 10774259678340642) (lf 8949634914874408) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8741146621743256) (lf 16383600024618) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 204045) (lf 11704338502692) (lf 204045) (lf 204045))) (node (node (lf 6565395) (lf 25807585296) (lf 6565395) (lf 6565395)) (node (lf 17205419664538) (lf 7895890987624492) (lf 17205419664538) (lf 17205419664538)) (node (lf 8530729332999330) (lf 12250336224264) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 208189) (lf 8389846321647658) (lf 208189) (lf 208189))) (node (node (lf 25946308241) (lf 8949632767390744) (lf 25946308241) (lf 25946308241)) (node (lf 11406618186253316) (lf 8738943413551162) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 62772907) (lf 8314938064915468) (lf 62772907) (lf 62772907)) (lf 207221))) (node (node (node (lf 9808650761) (lf 14594746656812) (lf 9808650761) (lf 9808650761)) (node (lf 16105366963338) (lf 7893140329486366) (lf 16105366963338) (lf 16105366963338)) (node (lf 6128983214411523092) (lf 15349981936654) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484820696) (lf 14315704852516) (lf 33484820696) (lf 33484820696))) (node (node (lf 14175577117830) (lf 8947295231422480) (lf 14175577117830) (lf 14175577117830)) (node (lf 32795871380) (lf 7895478133890088) (lf 32795871380) (lf 32795871380)) (node (lf 108235) (lf 16386969361516) (lf 108235) (lf 108235)) (node (lf 214297) (lf 15964957603876) (lf 214297) (lf 214297))) (node (node (lf 9857679021583380) (lf 11565283686424) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8740697631) (lf 48788526) (lf 8740697631) (lf 8740697631)) (node (lf 64346853) (lf 7331836686534664) (lf 64346853) (lf 64346853)) (node (lf 216393) (lf 16243326221372) (lf 216393) (lf 216393))) (node (node (lf 85667) (lf 17475986537500) (lf 85667) (lf 85667)) (node (lf 102985) (lf 27699223616) (lf 102985) (lf 102985)) (node (lf 12886153764588622) (lf 16786373242892) (lf 12886153764588622) (lf 12886153764588622)) (lf 21915252752)))) (node (node (node (node (lf 83591) (lf 13423423281176) (lf 83591) (lf 83591)) (node (lf 5299825683971458054) (lf 33317477404) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8177645701662856) (lf 34146942036) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32005804240) (lf 8390117173024780) (lf 32005804240) (lf 32005804240))) (node (node (lf 3938827) (lf 13219146793018) (lf 3938827) (lf 3938827)) (node (lf 62216845) (lf 25811255326) (lf 62216845) (lf 62216845)) (node (lf 108183) (lf 29973575716) (lf 108183) (lf 108183)) (node (lf 6885977045520137278) (lf 41973816) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 21647137417) (lf 7892863572529168) (lf 21647137417) (lf 21647137417)) (node (lf 8739122713) (lf 7893829403307052) (lf 8739122713) (lf 8739122713)) (node (lf 114335) (lf 7328538151626760) (lf 114335) (lf 114335)) (node (lf 200999) (lf 15965226039334) (lf 200999) (lf 200999))) (node (node (lf 49100427) (lf 8948395816800280) (lf 49100427) (lf 49100427)) (node (lf 34276212411) (lf 14596199980078) (lf 34276212411) (lf 34276212411)) (node (lf 12674634408839240) (lf 10189288777740) (lf 12674634408839240) (lf 12674634408839240)) (lf 211297))) (node (node (node (lf 9710085) (lf 30107549724) (lf 9710085) (lf 9710085)) (node (lf 7661177353) (lf 15418957791260) (lf 7661177353) (lf 7661177353)) (node (lf 8389164252630158) (lf 14527762571272) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64342741) (lf 7330050785432590) (lf 64342741) (lf 64342741))) (node (node (lf 9431338016052228) (lf 17480969944128) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 50682537) (lf 13766462823464) (lf 50682537) (lf 50682537)) (node (lf 23368217) (lf 28364533802) (lf 23368217) (lf 23368217)) (node (lf 201607) (lf 16245755795536) (lf 201607) (lf 201607))) (node (node (lf 11416119827) (lf 17474107497488) (lf 11416119827) (lf 11416119827)) (node (lf 8471737899) (lf 7895066353897516) (lf 8471737899) (lf 8471737899)) (node (lf 6381115388755739682) (lf 11425701448712) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 210231) (lf 15965762910250) (lf 210231) (lf 210231))) (node (node (lf 25677872791) (lf 17475181239320) (lf 25677872791) (lf 25677872791)) (node (lf 17071677) (lf 8738942876680246) (lf 17071677) (lf 17071677)) (node (lf 8741766846058664) (lf 11288799365132) (lf 8741766846058664) (lf 8741766846058664)) (lf 203117))) (node (node (node (lf 10231303) (lf 22591331368) (lf 10231303) (lf 10231303)) (node (lf 7931189803) (lf 6415121812836382) (lf 7931189803) (lf 7931189803)) (node (lf 59089553) (lf 15352397340684) (lf 59089553) (lf 59089553)) (node (lf 64868023) (lf 16239310198804) (lf 64868023) (lf 64868023))) (node (node (lf 10615537167) (lf 17483252431956) (lf 10615537167) (lf 10615537167)) (node (lf 48064147) (lf 7472303592996904) (lf 48064147) (lf 48064147)) (node (lf 47643) (lf 31197024312) (lf 47643) (lf 47643)) (node (lf 203023) (lf 8315216164049956) (lf 203023) (lf 203023))) (node (node (lf 14429703) (lf 8950044010512400) (lf 14429703) (lf 14429703)) (node (lf 8740173357) (lf 8952246791880748) (lf 8740173357) (lf 8740173357)) (node (lf 27576901) (lf 15961199505416) (lf 27576901) (lf 27576901)) (node (lf 215361) (lf 16241715607602) (lf 215361) (lf 215361))) (node (node (lf 30249665177) (lf 8739488605966360) (lf 30249665177) (lf 30249665177)) (node (lf 14595424355460) (lf 28502960186) (lf 14595424355460) (lf 14595424355460)) (node (lf 121453) (lf 6696731814679564) (lf 121453) (lf 121453)) (lf 199555))) (node (node (node (lf 4758337233296296964) (lf 17480964701228) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14641550885) (lf 12803044301854) (lf 14641550885) (lf 14641550885)) (node (lf 8600134121530516) (lf 29973626916) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128755) (lf 11704633152550) (lf 128755) (lf 128755))) (node (node (lf 74257) (lf 13213483677712) (lf 74257) (lf 74257)) (node (lf 8470687283) (lf 8952246255009832) (lf 8470687283) (lf 8470687283)) (node (lf 104091) (lf 5779876012365832) (lf 104091) (lf 104091)) (node (lf 212253) (lf 8317827504185380) (lf 212253) (lf 212253))) (node (node (lf 21649238665) (lf 39860248) (lf 21649238665) (lf 21649238665)) (node (lf 17062723127) (lf 17479744648238) (lf 17062723127) (lf 17062723127)) (node (lf 64342693) (lf 8388192490790920) (lf 64342693) (lf 64342693)) (node (lf 216399) (lf 16244131530812) (lf 216399) (lf 216399))) (node (node (lf 10276865685341188) (lf 13766462820380) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 14112033289) (lf 34141699136) (lf 14112033289) (lf 14112033289)) (node (lf 62772943) (lf 15961736378380) (lf 62772943) (lf 62772943)) (lf 13423421184016))))) (node (node (node (node (node (lf 9733) (lf 13216054804496) (lf 9733) (lf 9733)) (node (lf 45437605) (lf 23097530396) (lf 45437605) (lf 45437605)) (node (lf 28104298121) (lf 8741143242129472) (lf 28104298121) (lf 28104298121)) (node (lf 34288291535) (lf 8175849842965516) (lf 34288291535) (lf 34288291535))) (node (node (lf 20573393541) (lf 99886) (lf 20573393541) (lf 20573393541)) (node (lf 14645746213) (lf 6556821374921758) (lf 14645746213) (lf 14645746213)) (node (lf 45591) (lf 58540088) (lf 45591) (lf 45591)) (node (lf 66975419) (lf 16240118650918) (lf 66975419) (lf 66975419))) (node (node (lf 18693983049736) (lf 17061789054992) (lf 18693983049736) (lf 18693983049736)) (node (lf 5588619149531696150) (lf 45112364) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 24422941) (lf 6694669693491208) (lf 24422941) (lf 24422941)) (node (lf 213279) (lf 6696735304340518) (lf 213279) (lf 213279))) (node (node (lf 14863981684872) (lf 6555171302161432) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471211551) (lf 15418957791278) (lf 8471211551) (lf 8471211551)) (node (lf 29150791) (lf 5850382732893196) (lf 29150791) (lf 29150791)) (node (lf 211285) (lf 16248963387452) (lf 211285) (lf 211285)))) (node (node (node (lf 83603) (lf 51195928) (lf 83603) (lf 83603)) (node (lf 15829951401634) (lf 15417615608860) (lf 15829951401634) (lf 15829951401634)) (node (lf 14919441935) (lf 8953903038656608) (lf 14919441935) (lf 14919441935)) (node (lf 25579782202468) (lf 21512091662) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 44898955) (lf 15418170064954) (lf 44898955) (lf 44898955)) (node (lf 14910510631) (lf 28495620126) (lf 14910510631) (lf 14910510631)) (node (lf 102039) (lf 15972892200996) (lf 102039) (lf 102039)) (node (lf 17556546632894) (lf 25543343164) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 54862477) (lf 6556132301101072) (lf 54862477) (lf 54862477)) (node (lf 8739115545) (lf 7894104281216044) (lf 8739115545) (lf 8739115545)) (node (lf 15491736383696) (lf 14315161690120) (lf 15491736383696) (lf 15491736383696)) (node (lf 197931) (lf 8175029235770410) (lf 197931) (lf 197931))) (node (node (lf 9998691925767188) (lf 23125317656) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 34275686071) (lf 17070915889198) (lf 34275686071) (lf 34275686071)) (node (lf 12674634408300584) (lf 11703822603276) (lf 12674634408300584) (lf 12674634408300584)) (lf 220075))) (node (node (node (lf 43324037) (lf 11841668929566) (lf 43324037) (lf 43324037)) (node (lf 44388005) (lf 54041628) (lf 44388005) (lf 44388005)) (node (lf 13040393745) (lf 28361955340) (lf 13040393745) (lf 13040393745)) (node (lf 31780407) (lf 13075775778830) (lf 31780407) (lf 31780407))) (node (node (lf 11839114384516) (lf 55658068) (lf 11839114384516) (lf 11839114384516)) (node (lf 50680465) (lf 6556822717099048) (lf 50680465) (lf 50680465)) (node (lf 56994457) (lf 15349989276714) (lf 56994457) (lf 56994457)) (node (lf 222127) (lf 6274247689784356) (lf 222127) (lf 222127))) (node (node (lf 9716662359303172) (lf 8738250581634064) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 5660817894048293914) (lf 30109909036) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 124647) (lf 6274518809596936) (lf 124647) (lf 124647)) (node (lf 202041) (lf 8175853869497386) (lf 202041) (lf 202041))) (node (node (lf 7824008820896918) (lf 8738251655375896) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 50691232) (lf 34139077686) (lf 50691232) (lf 50691232)) (node (lf 28087851) (lf 8314800625960972) (lf 28087851) (lf 28087851)) (lf 205711))) (node (node (node (lf 52240007) (lf 17477338463272) (lf 52240007) (lf 52240007)) (node (lf 25144153739) (lf 11840968480798) (lf 25144153739) (lf 25144153739)) (node (lf 108227) (lf 29972569102) (lf 108227) (lf 108227)) (node (lf 16271069753) (lf 8596688995374100) (lf 16271069753) (lf 16271069753))) (node (node (lf 27821153931) (lf 10464695169040) (lf 27821153931) (lf 27821153931)) (node (lf 47008405) (lf 7895065817026600) (lf 47008405) (lf 47008405)) (node (lf 114397) (lf 31730751548) (lf 114397) (lf 114397)) (node (lf 215313) (lf 22027464740) (lf 215313) (lf 215313))) (node (node (lf 41758355) (lf 30102568976) (lf 41758355) (lf 41758355)) (node (lf 21723960603692) (lf 47737902) (lf 21723960603692) (lf 21723960603692)) (node (lf 30722629) (lf 15961199507464) (lf 30722629) (lf 30722629)) (node (lf 202053) (lf 26324531256) (lf 202053) (lf 202053))) (node (node (lf 15418974878864) (lf 8741137873420312) (lf 15418974878864) (lf 15418974878864)) (node (lf 20746823) (lf 7895892866672698) (lf 20746823) (lf 20746823)) (node (lf 121579) (lf 12250873095180) (lf 121579) (lf 121579)) (lf 217471)))) (node (node (node (node (lf 69253) (lf 51191824) (lf 69253) (lf 69253)) (node (lf 8033879178167428) (lf 24441805852) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 29180138121) (lf 33338486856) (lf 29180138121) (lf 29180138121)) (node (lf 122605) (lf 8176262159829004) (lf 122605) (lf 122605))) (node (node (lf 27022144137) (lf 34134096942) (lf 27022144137) (lf 27022144137)) (node (lf 45438605) (lf 8738252460682270) (lf 45438605) (lf 45438605)) (node (lf 111315) (lf 32002359406) (lf 111315) (lf 111315)) (node (lf 65661164) (lf 13491876431914) (lf 65661164) (lf 65661164))) (node (node (lf 19499129481) (lf 7892176377756688) (lf 19499129481) (lf 19499129481)) (node (lf 33201942183) (lf 17065547160620) (lf 33201942183) (lf 33201942183)) (node (lf 49759) (lf 8313150821636104) (lf 49759) (lf 49759)) (node (lf 198949) (lf 22295900198) (lf 198949) (lf 198949))) (node (node (lf 8141339) (lf 6415121007530008) (lf 8141339) (lf 8141339)) (node (lf 17062196767) (lf 14595394670638) (lf 17062196767) (lf 17062196767)) (node (lf 61197991) (lf 6694807669316620) (lf 61197991) (lf 61197991)) (node (lf 210263) (lf 16799258171452) (lf 210263) (lf 210263)))) (node (node (node (lf 3412485) (lf 17068642594840) (lf 3412485) (lf 3412485)) (node (lf 86569) (lf 48788508) (lf 86569) (lf 86569)) (node (lf 6020685853350202382) (lf 15346490689544) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65399539) (lf 5992632319232014) (lf 65399539) (lf 65399539))) (node (node (lf 53302923) (lf 50415168) (lf 53302923) (lf 53302923)) (node (lf 8468057615) (lf 8739901728136222) (lf 8468057615) (lf 8468057615)) (node (lf 25473621) (lf 15347303863334) (lf 25473621) (lf 25473621)) (node (lf 33342017) (lf 31717382204) (lf 33342017) (lf 33342017))) (node (node (lf 7329364009621640) (lf 8948669620967440) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 10981929802813464) (lf 25814925356) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 15491735330976) (lf 5992631513925640) (lf 15491735330976) (lf 15491735330976)) (node (lf 207147) (lf 13491852308522) (lf 207147) (lf 207147))) (node (node (lf 10069194215795726) (lf 8737564460603416) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17480567059638) (lf 17488066179118) (lf 17480567059638) (lf 17480567059638)) (node (lf 65393381) (lf 14315162738700) (lf 65393381) (lf 65393381)) (lf 201065))) (node (node (node (lf 51714693) (lf 13425303909406) (lf 51714693) (lf 51714693)) (node (lf 31317118601) (lf 66649116) (lf 31317118601) (lf 31317118601)) (node (lf 30253883081) (lf 14522663326732) (lf 30253883081) (lf 30253883081)) (node (lf 66974455) (lf 16374323247118) (lf 66974455) (lf 66974455))) (node (node (lf 23122482308) (lf 65073187) (lf 23122482308) (lf 23122482308)) (node (lf 25814978704) (lf 8949360036965416) (lf 25814978704) (lf 25814978704)) (node (lf 65385161) (lf 15972893773866) (lf 65385161) (lf 65385161)) (node (lf 208137) (lf 8314941286140964) (lf 208137) (lf 208137))) (node (node (lf 55915157) (lf 7894100523119632) (lf 55915157) (lf 55915157)) (node (lf 33738815147) (lf 7895478670761004) (lf 33738815147) (lf 33738815147)) (node (lf 120483) (lf 7330049980126216) (lf 120483) (lf 120483)) (node (lf 198973) (lf 8177090820087850) (lf 198973) (lf 198973))) (node (node (lf 21650813585) (lf 7260782894543896) (lf 21650813585) (lf 21650813585)) (node (lf 102083) (lf 25818595386) (lf 102083) (lf 102083)) (node (lf 62248619) (lf 11426239368204) (lf 62248619) (lf 62248619)) (lf 200053))) (node (node (node (lf 70153) (lf 45172268) (lf 70153) (lf 70153)) (node (lf 16105367230114) (lf 7048715393062942) (lf 16105367230114) (lf 16105367230114)) (node (lf 15725791765) (lf 15347297571854) (lf 15725791765) (lf 15725791765)) (node (lf 33484826856) (lf 22053679140) (lf 33484826856) (lf 33484826856))) (node (node (lf 27824823947) (lf 20438855696) (lf 27824823947) (lf 27824823947)) (node (lf 46745748) (lf 30108860456) (lf 46745748) (lf 46745748)) (node (lf 113307) (lf 16247776925758) (lf 113307) (lf 113307)) (node (lf 205077) (lf 13078728570916) (lf 205077) (lf 205077))) (node (node (lf 7656974857) (lf 8741136799678480) (lf 7656974857) (lf 7656974857)) (node (lf 97855) (lf 17066889341998) (lf 97855) (lf 97855)) (node (lf 64344805) (lf 7331424369671176) (lf 64344805) (lf 64344805)) (node (lf 211273) (lf 31972685880) (lf 211273) (lf 211273))) (node (node (lf 22051) (lf 41434140) (lf 22051) (lf 22051)) (node (lf 60661447) (lf 26893914176) (lf 60661447) (lf 60661447)) (node (lf 62245549) (lf 13075507343372) (lf 62245549) (lf 62245549)) (lf 21915272720)))) (node (node (node (node (lf 99973) (lf 17474107508240) (lf 99973) (lf 99973)) (node (lf 5298136284355380230) (lf 23580) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8177095005538440) (lf 34145369166) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 121577) (lf 8319473550413836) (lf 121577) (lf 121577))) (node (node (lf 7048439728771718) (lf 15417633194038) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31855040141) (lf 7894102402167838) (lf 31855040141) (lf 31855040141)) (node (lf 111255) (lf 28362960932) (lf 111255) (lf 111255)) (node (lf 64084188) (lf 16790411339818) (lf 64084188) (lf 64084188))) (node (node (lf 38084233) (lf 7048438636105744) (lf 38084233) (lf 38084233)) (node (lf 16929599868054) (lf 7049404466883628) (lf 16929599868054) (lf 16929599868054)) (node (lf 115423) (lf 7328125834763272) (lf 115423) (lf 115423)) (node (lf 207141) (lf 13078997006374) (lf 207141) (lf 207141))) (node (node (lf 41760395) (lf 7470652178059288) (lf 41760395) (lf 41760395)) (node (lf 17062190623) (lf 58769454) (lf 17062190623) (lf 17062190623)) (node (lf 8671741968485542) (lf 11015017211916) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 221527) (lf 8317831799152708) (lf 221527) (lf 221527)))) (node (node (node (lf 5511685) (lf 25812566044) (lf 5511685) (lf 5511685)) (node (lf 7661178377) (lf 17479744648220) (lf 7661178377) (lf 7661178377)) (node (lf 8389164252632262) (lf 29966233608) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 127733) (lf 11426507803662) (lf 127733) (lf 127733))) (node (node (lf 3896777221) (lf 15419385626688) (lf 3896777221) (lf 3896777221)) (node (lf 10629947297647630) (lf 12529507523624) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 31769177) (lf 15972892725286) (lf 31769177) (lf 31769177)) (node (lf 197891) (lf 15969267273796) (lf 197891) (lf 197891))) (node (node (lf 7400970914441363) (lf 37772304) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10985779033821208) (lf 26888671276) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 54887) (lf 8174062599686152) (lf 54887) (lf 54887)) (node (lf 197939) (lf 13079533877290) (lf 197939) (lf 197939))) (node (node (lf 5155429569463331854) (lf 13764315339800) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17480431529118) (lf 25817546806) (lf 17480431529118) (lf 17480431529118)) (node (lf 65393321) (lf 5851894561392652) (lf 65393321) (lf 65393321)) (lf 209257))) (node (node (node (lf 69127) (lf 15419376713758) (lf 69127) (lf 69127)) (node (lf 61166217) (lf 17484844941340) (lf 61166217) (lf 61166217)) (node (lf 59089609) (lf 14525347691532) (lf 59089609) (lf 59089609)) (node (lf 64874167) (lf 11703824700436) (lf 64874167) (lf 64874167))) (node (node (lf 6316368399) (lf 66684542) (lf 6316368399) (lf 6316368399)) (node (lf 10774259140674578) (lf 7050091124785192) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 47699) (lf 16385210637354) (lf 47699) (lf 47699)) (node (lf 206093) (lf 6696735035905060) (lf 206093) (lf 206093))) (node (node (lf 8139287) (lf 7261194137665552) (lf 8139287) (lf 8139287)) (node (lf 17205419660442) (lf 8740315924047916) (lf 17205419660442) (lf 17205419660442)) (node (lf 117349) (lf 7330599735944200) (lf 117349) (lf 117349)) (node (lf 209815) (lf 8601364872617002) (lf 209815) (lf 209815))) (node (node (lf 30241275537) (lf 25809682456) (lf 30241275537) (lf 30241275537)) (node (lf 5840189336398889988) (lf 8950049647657018) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65918635) (lf 6274519346467852) (lf 65918635) (lf 65918635)) (lf 203659))) (node (node (node (lf 9808654857) (lf 15416291016748) (lf 9808654857) (lf 9808654857)) (node (lf 88621) (lf 8737565265909790) (lf 88621) (lf 88621)) (node (lf 32939281045) (lf 15972886433806) (lf 32939281045) (lf 32939281045)) (node (lf 33484296408) (lf 15964972306468) (lf 33484296408) (lf 33484296408))) (node (node (lf 14177456430730) (lf 11564209944592) (lf 14177456430730) (lf 14177456430730)) (node (lf 32795871380) (lf 8951009304419368) (lf 32795871380) (lf 32795871380)) (node (lf 128723) (lf 5005819820644360) (lf 128723) (lf 128723)) (node (lf 218393) (lf 16239836559396) (lf 218393) (lf 218393))) (node (node (lf 9857679021583368) (lf 11840162641944) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 17062723131) (lf 14181197181998) (lf 17062723131) (lf 17062723131)) (node (lf 62245573) (lf 8316999112361992) (lf 62245573) (lf 62245573)) (node (lf 221513) (lf 16380765699132) (lf 221513) (lf 221513))) (node (node (lf 87715) (lf 22560657436) (lf 87715) (lf 87715)) (node (lf 14112034373) (lf 28504533056) (lf 14112034373) (lf 14112034373)) (node (lf 12886153764588590) (lf 13075507345420) (lf 12886153764588590) (lf 12886153764588590)) (lf 19344930832)))) (node (node (node (node (lf 99975) (lf 12528862129176) (lf 99975) (lf 99975)) (node (lf 24606232199) (lf 34124356636) (lf 24606232199) (lf 24606232199)) (node (lf 61710027) (lf 33344778336) (lf 61710027) (lf 61710027)) (node (lf 30729779) (lf 11291506264078) (lf 30729779) (lf 30729779))) (node (node (lf 11278859) (lf 13426116558906) (lf 11278859) (lf 11278859)) (node (lf 31855037069) (lf 7261196016713758) (lf 31855037069) (lf 31855037069)) (node (lf 114375) (lf 15349987703844) (lf 114375) (lf 114375)) (node (lf 34290392767) (lf 25543343160) (lf 34290392767) (lf 34290392767))) (node (node (lf 38083209) (lf 8737288508952592) (lf 38083209) (lf 38083209)) (node (lf 16257413687) (lf 8738254339730476) (lf 16257413687) (lf 16257413687)) (node (lf 115297) (lf 11291504691208) (lf 115297) (lf 115297)) (node (lf 202023) (lf 16240104994854) (lf 202023) (lf 202023))) (node (node (lf 12803069781130) (lf 11840163174424) (lf 12803069781130) (lf 12803069781130)) (node (lf 25954184863) (lf 15420836846638) (lf 25954184863) (lf 25954184863)) (node (lf 12674634408839208) (lf 6695219986180108) (lf 12674634408839208) (lf 12674634408839208)) (lf 213345))) (node (node (node (lf 18098693) (lf 30115938332) (lf 18098693) (lf 18098693)) (node (lf 14107824677) (lf 17068231524380) (lf 14107824677) (lf 14107824677)) (node (lf 8389164117101710) (lf 15352396292104) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125669) (lf 8174475721856014) (lf 125669) (lf 125669))) (node (node (lf 9432437527680004) (lf 52528712) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 45437585) (lf 44063784) (lf 45437585) (lf 45437585)) (node (lf 31765017) (lf 29975146538) (lf 31765017) (lf 31765017)) (node (lf 201987) (lf 16248977021032) (lf 201987) (lf 201987))) (node (node (lf 11416121877) (lf 6556819495873552) (lf 11416121877) (lf 11416121877)) (node (lf 8202774059) (lf 8739491290320940) (lf 8202774059) (lf 8202774059)) (node (lf 118501) (lf 11425702497288) (lf 118501) (lf 118501)) (node (lf 213303) (lf 16240641865770) (lf 213303) (lf 213303))) (node (node (lf 25677872783) (lf 6556820569615384) (lf 25677872783) (lf 25677872783)) (node (lf 17071673) (lf 27696602166) (lf 17071673) (lf 17071673)) (node (lf 120427) (lf 11288800413708) (lf 120427) (lf 120427)) (lf 204141))) (node (node (node (lf 37556871) (lf 12529536101416) (lf 37556871) (lf 37556871)) (node (lf 5370334616419582986) (lf 6555859302240286) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 15421268398224) (lf 15971275296780) (lf 15421268398224) (lf 15421268398224)) (node (lf 8953906156129462) (lf 11702189970452) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 4865508142411944966) (lf 17072546181216) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 63794867) (lf 7894516061208616) (lf 63794867) (lf 63794867)) (node (lf 42523) (lf 32002333752) (lf 42523) (lf 42523)) (node (lf 206095) (lf 8385584908751908) (lf 206095) (lf 206095))) (node (node (lf 40185491) (lf 26881331216) (lf 40185491) (lf 40185491)) (node (lf 8740173341) (lf 8953896059334700) (lf 8740173341) (lf 8740173341)) (node (lf 27576869) (lf 16236078460936) (lf 27576869) (lf 27576869)) (node (lf 217409) (lf 16379155085362) (lf 217409) (lf 217409))) (node (node (lf 30249665169) (lf 28494047256) (lf 30249665169) (lf 30249665169)) (node (lf 15694935983236) (lf 30113579066) (lf 15694935983236) (lf 15694935983236)) (node (lf 48883881060) (lf 7330050516997132) (lf 48883881060) (lf 48883881060)) (lf 201607))) (node (node (node (lf 4758337233298133510) (lf 25007256622) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8199099917) (lf 13215362735134) (lf 8199099917) (lf 8199099917)) (node (lf 8599858840176788) (lf 29974151206) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 128747) (lf 22322114598) (lf 128747) (lf 128747))) (node (node (lf 2285640201) (lf 13763241588752) (lf 2285640201) (lf 2285640201)) (node (lf 7664854567) (lf 8953895522463784) (lf 7664854567) (lf 7664854567)) (node (lf 128667) (lf 5990982246471688) (lf 128667) (lf 128667)) (node (lf 215325) (lf 8319476771639332) (lf 215325) (lf 215325))) (node (node (lf 29167530633) (lf 15413589063704) (lf 29167530633) (lf 29167530633)) (node (lf 8740691487) (lf 13769684058158) (lf 8740691487) (lf 8740691487)) (node (lf 60132005) (lf 8599298724896776) (lf 60132005) (lf 60132005)) (node (lf 221519) (lf 16381571008572) (lf 221519) (lf 221519))) (node (node (lf 10280714513697314) (lf 44060700) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 14114132489) (lf 7895481355115584) (lf 14114132489) (lf 14114132489)) (node (lf 66969319) (lf 16236615333900) (lf 66969319) (lf 66969319)) (lf 19344940048))))) (node (node (node (node (node (lf 5639) (lf 13213484482576) (lf 5639) (lf 5639)) (node (lf 60117669) (lf 45111324) (lf 60117669) (lf 60117669)) (node (lf 31327621829) (lf 8953898743689280) (lf 31327621829) (lf 31327621829)) (node (lf 17486886587598) (lf 8316587332369420) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 22722974341) (lf 30107549742) (lf 22722974341) (lf 22722974341)) (node (lf 14641547789) (lf 6767927609027614) (lf 14641547789) (lf 14641547789)) (node (lf 36375) (lf 58540092) (lf 36375) (lf 36375)) (node (lf 65923821) (lf 12254925841450) (lf 65923821) (lf 65923821))) (node (node (lf 18702439554060) (lf 17474107488272) (lf 18702439554060) (lf 18702439554060)) (node (lf 5588619561984085014) (lf 14179318127660) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59095765) (lf 6905775927597064) (lf 59095765) (lf 59095765)) (node (lf 215327) (lf 12254361707558) (lf 215327) (lf 215327))) (node (node (lf 14864921996424) (lf 6766277536267288) (lf 14864921996424) (lf 14864921996424)) (node (lf 17062196791) (lf 17068231524398) (lf 17062196791) (lf 17062196791)) (node (lf 29150759) (lf 5991120222297100) (lf 29150759) (lf 29150759)) (node (lf 212309) (lf 16386402865212) (lf 212309) (lf 212309)))) (node (node (node (lf 99987) (lf 15415080173592) (lf 99987) (lf 99987)) (node (lf 15828072088710) (lf 17066889341980) (lf 15828072088710) (lf 15828072088710)) (node (lf 6020121941324106766) (lf 15343269451784) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 13096848487663700) (lf 14315163262990) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 44899979) (lf 15419384053818) (lf 44899979) (lf 44899979)) (node (lf 8468059663) (lf 30106239006) (lf 8468059663) (lf 8468059663)) (node (lf 126615) (lf 16247770109988) (lf 126615) (lf 126615)) (node (lf 8989227831901374) (lf 26348652604) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 42279561) (lf 7048713514014736) (lf 42279561) (lf 42279561)) (node (lf 16257413673) (lf 8738529217639468) (lf 16257413673) (lf 16257413673)) (node (lf 7931769028452512) (lf 15964429144072) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 199979) (lf 8315766725174314) (lf 199979) (lf 199979))) (node (node (lf 9998691925767180) (lf 7259820821862424) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 34275686047) (lf 17483234322478) (lf 34275686047) (lf 34275686047)) (node (lf 65393383) (lf 21511565324) (lf 65393383) (lf 65393383)) (lf 221537))) (node (node (node (lf 51712645) (lf 13423424854046) (lf 51712645) (lf 51712645)) (node (lf 22726658697) (lf 55617564) (lf 22726658697) (lf 22726658697)) (node (lf 13040390673) (lf 29972568076) (lf 13040390673) (lf 13040390673)) (node (lf 33353319) (lf 14312731080718) (lf 33353319) (lf 33353319))) (node (node (lf 19364385924) (lf 55674452) (lf 19364385924) (lf 19364385924)) (node (lf 98985) (lf 6767928951204904) (lf 98985) (lf 98985)) (node (lf 59093705) (lf 14526160865322) (lf 59093705) (lf 59093705)) (node (lf 198921) (lf 11429459545124) (lf 198921) (lf 198921))) (node (node (lf 9716662896174084) (lf 8949356815739920) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 5660817894048289818) (lf 33331146796) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 118467) (lf 11700580406280) (lf 118467) (lf 118467)) (node (lf 205113) (lf 8316591358901290) (lf 205113) (lf 205113))) (node (node (lf 7824008820896910) (lf 8949357889481752) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 35395) (lf 7895892329801782) (lf 35395) (lf 35395)) (node (lf 62773995) (lf 8385169370662924) (lf 62773995) (lf 62773995)) (lf 209263))) (node (node (node (lf 43855495) (lf 12804950881324) (lf 43855495) (lf 43855495)) (node (lf 31590275755) (lf 6415396690745374) (lf 31590275755) (lf 31590275755)) (node (lf 124627) (lf 15346492262414) (lf 124627) (lf 124627)) (node (lf 31773241) (lf 16237689075732) (lf 31773241) (lf 31773241))) (node (node (lf 21378702983) (lf 10464699887632) (lf 21378702983) (lf 21378702983)) (node (lf 64317093) (lf 8739490753450024) (lf 64317093) (lf 64317093)) (node (lf 113363) (lf 31733897276) (lf 113363) (lf 113363)) (node (lf 216337) (lf 15964957601828) (lf 216337) (lf 216337))) (node (node (lf 41758343) (lf 33323806736) (lf 41758343) (lf 41758343)) (node (lf 21723960603676) (lf 14180660309038) (lf 21723960603676) (lf 21723960603676)) (node (lf 30722597) (lf 16236078462984) (lf 30722597) (lf 30722597)) (node (lf 204101) (lf 27938289720) (lf 204101) (lf 204101))) (node (node (lf 15418974875792) (lf 8952244107526168) (lf 15418974875792) (lf 15418974875792)) (node (lf 54366919) (lf 8740317803096122) (lf 54366919) (lf 54366919)) (node (lf 62248621) (lf 8175025209238540) (lf 62248621) (lf 62248621)) (lf 199041)))) (node (node (node (node (lf 71301) (lf 15412515341840) (lf 71301) (lf 71301)) (node (lf 85543) (lf 24979725340) (lf 85543) (lf 85543)) (node (lf 31327621769) (lf 34143796296) (lf 31327621769) (lf 31327621769)) (node (lf 122601) (lf 8598474628040716) (lf 122601) (lf 122601))) (node (node (lf 5921439234722948) (lf 12806293058614) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 62216875) (lf 8949358694788126) (lf 62216875) (lf 62216875)) (node (lf 114393) (lf 15346766466084) (lf 114393) (lf 114393)) (node (lf 65661148) (lf 14316510158890) (lf 65661148) (lf 65661148))) (node (node (lf 38084237) (lf 8736601314180112) (lf 38084237) (lf 38084237)) (node (lf 13081309170838) (lf 17477865593900) (lf 13081309170838) (lf 13081309170838)) (node (lf 48719) (lf 5991119685426184) (lf 48719) (lf 48719)) (node (lf 199973) (lf 13078997004326) (lf 199973) (lf 199973))) (node (node (lf 15481371) (lf 6555858496933912) (lf 15481371) (lf 15481371)) (node (lf 8470158879) (lf 17481623703598) (lf 8470158879) (lf 8470158879)) (node (lf 62770855) (lf 8172551308057612) (lf 62770855) (lf 62770855)) (node (lf 213335) (lf 7331843934292030) (lf 213335) (lf 213335)))) (node (node (node (lf 5509637) (lf 24445217820) (lf 5509637) (lf 5509637)) (node (lf 7661178405) (lf 14181197181980) (lf 7661178405) (lf 7661178405)) (node (lf 28105873039) (lf 15346759126024) (lf 28105873039) (lf 28105873039)) (node (lf 125683) (lf 11289068849166) (lf 125683) (lf 125683))) (node (node (lf 7118946179815563) (lf 51216448) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14914706983) (lf 8741138678726686) (lf 14914706983) (lf 14914706983)) (node (lf 31765077) (lf 29974097958) (lf 31765077) (lf 31765077)) (node (lf 31769153) (lf 31985818684) (lf 31769153) (lf 31769153))) (node (node (lf 75283) (lf 12801165253648) (lf 75283) (lf 75283)) (node (lf 10985779033828392) (lf 7472304129867820) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 52837) (lf 11288262494216) (lf 52837) (lf 52837)) (node (lf 208171) (lf 15965762908202) (lf 208171) (lf 208171))) (node (node (lf 10069198377858070) (lf 8948670694709272) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8950050334534814) (lf 7894105623393334) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 61197001) (lf 15964430192652) (lf 61197001) (lf 61197001)) (lf 202089))) (node (node (node (lf 43330181) (lf 42810398) (lf 43330181) (lf 43330181)) (node (lf 44386953) (lf 15420836846620) (lf 44386953) (lf 44386953)) (node (lf 54894281) (lf 29967282188) (lf 54894281) (lf 54894281)) (node (lf 65400551) (lf 8386956345506830) (lf 65400551) (lf 65400551))) (node (node (lf 23123270276) (lf 65095288) (lf 23123270276) (lf 23123270276)) (node (lf 91699) (lf 7894103744345128) (lf 91699) (lf 91699)) (node (lf 56988313) (lf 16246161070122) (lf 56988313) (lf 56988313)) (node (lf 199949) (lf 6274522567693348) (lf 199949) (lf 199949))) (node (node (lf 55913093) (lf 8738525459543056) (lf 55913093) (lf 55913093)) (node (lf 13081846043802) (lf 8739903607184428) (lf 13081846043802) (lf 13081846043802)) (node (lf 124611) (lf 8385581150655496) (lf 124611) (lf 124611)) (node (lf 203069) (lf 8317828309491754) (lf 203069) (lf 203069))) (node (node (lf 25946308249) (lf 7894101596861464) (lf 25946308249) (lf 25946308249)) (node (lf 104131) (lf 7261199774810170) (lf 104131) (lf 104131)) (node (lf 65920747) (lf 6696456936770572) (lf 65920747) (lf 65920747)) (lf 202101))) (node (node (node (lf 5509489161) (lf 51206188) (lf 5509489161) (lf 5509489161)) (node (lf 16103487915146) (lf 23126890526) (lf 16103487915146) (lf 16103487915146)) (node (lf 6128983214411523140) (lf 29967806478) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484826840) (lf 22053681188) (lf 33484826840) (lf 33484826840))) (node (node (lf 10877042234502) (lf 7891764060893200) (lf 10877042234502) (lf 10877042234502)) (node (lf 64054436) (lf 33330098216) (lf 64054436) (lf 64054436)) (node (lf 128735) (lf 16385215880254) (lf 128735) (lf 128735)) (node (lf 211225) (lf 13491047004196) (lf 211225) (lf 211225))) (node (node (lf 9855475836790792) (lf 8952243033784336) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8740697655) (lf 17479207775278) (lf 8740697655) (lf 8740697655)) (node (lf 61196997) (lf 8175849306094600) (lf 61196997) (lf 61196997)) (node (lf 213321) (lf 32779565112) (lf 213321) (lf 213321))) (node (node (lf 26147) (lf 15414394371100) (lf 26147) (lf 26147)) (node (lf 54365831) (lf 7472856570040384) (lf 54365831) (lf 54365831)) (node (lf 122479) (lf 15961736376332) (lf 122479) (lf 122479)) (lf 10464705392656)))) (node (node (node (node (lf 71303) (lf 11222520970264) (lf 71303) (lf 71303)) (node (lf 5299825684777029154) (lf 27669322780) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8177644761352328) (lf 30120394836) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 121553) (lf 8389842295115788) (lf 121553) (lf 121553))) (node (node (lf 7048439728771716) (lf 15419383005238) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 45435533) (lf 8738527338591262) (lf 45435533) (lf 45435533)) (node (lf 108231) (lf 29973573668) (lf 108231) (lf 108231)) (node (lf 130687) (lf 23932727346) (lf 130687) (lf 130687))) (node (node (lf 42279567) (lf 22586347536) (lf 42279567) (lf 42279567)) (node (lf 16930540702870) (lf 24472742956) (lf 16930540702870) (lf 16930540702870)) (node (lf 114383) (lf 8383657005292552) (lf 114383) (lf 114383)) (node (lf 208165) (lf 13491315439654) (lf 208165) (lf 208165))) (node (node (lf 49102491) (lf 7892864646271000) (lf 49102491) (lf 49102491)) (node (lf 25954186935) (lf 65073198) (lf 25954186935) (lf 25954186935)) (node (lf 119401) (lf 5991532539160588) (lf 119401) (lf 119401)) (node (lf 210267) (lf 8319482677219408) (lf 210267) (lf 210267)))) (node (node (node (lf 9705989) (lf 83484) (lf 9705989) (lf 9705989)) (node (lf 14107824679) (lf 50364444) (lf 14107824679) (lf 14107824679)) (node (lf 7825252091006094) (lf 28355622920) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65399525) (lf 6696457205206030) (lf 65399525) (lf 65399525))) (node (node (lf 6047408653) (lf 17068242825280) (lf 6047408653) (lf 6047408653)) (node (lf 10633247847109646) (lf 12804386479144) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 25473561) (lf 16385209588774) (lf 25473561) (lf 25473561)) (node (lf 199555) (lf 16244145182788) (lf 199555) (lf 199555))) (node (node (lf 76309) (lf 15412515331088) (lf 76309) (lf 76309)) (node (lf 95803) (lf 7261747651579948) (lf 95803) (lf 95803)) (node (lf 58983) (lf 8314800089090056) (lf 58983) (lf 58983)) (node (lf 199987) (lf 13491852310570) (lf 199987) (lf 199987))) (node (node (lf 21650814607) (lf 39869464) (lf 21650814607) (lf 21650814607)) (node (lf 98881) (lf 7472305472045110) (lf 98881) (lf 98881)) (node (lf 61182633) (lf 5992632050796556) (lf 61182633) (lf 61182633)) (lf 199021))) (node (node (node (lf 3936775) (lf 17064349200414) (lf 3936775) (lf 3936775)) (node (lf 15965644998792) (lf 17488066179100) (lf 15965644998792) (lf 15965644998792)) (node (lf 30253879953) (lf 15349981412364) (lf 30253879953) (lf 30253879953)) (node (lf 66973415) (lf 21513662484) (lf 66973415) (lf 66973415))) (node (node (lf 10611335695) (lf 15421659725908) (lf 10611335695) (lf 10611335695)) (node (lf 10774259677545490) (lf 25813876776) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 47691) (lf 16795916888106) (lf 47691) (lf 47691)) (node (lf 197903) (lf 7330053738222628) (lf 197903) (lf 197903))) (node (node (lf 14430743) (lf 7894512839983120) (lf 14430743) (lf 14430743)) (node (lf 17205014647962) (lf 8951422158153772) (lf 17205014647962) (lf 17205014647962)) (node (lf 28627557) (lf 18269368328) (lf 28627557) (lf 28627557)) (node (lf 211265) (lf 13080607617074) (lf 211265) (lf 211265))) (node (node (lf 30249665183) (lf 8738938850148376) (lf 30249665183) (lf 30249665183)) (node (lf 11406619796866052) (lf 8739493169369146) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 61707947) (lf 11701116228620) (lf 61707947) (lf 61707947)) (lf 214393))) (node (node (node (lf 4757210232804084740) (lf 15419380383788) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8199099941) (lf 8948671500015646) (lf 8199099941) (lf 8199099941)) (node (lf 8600134121530564) (lf 16385203297294) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33355323) (lf 16239850215460) (lf 33355323) (lf 33355323))) (node (node (lf 14177456430726) (lf 19339425808) (lf 14177456430726) (lf 14177456430726)) (node (lf 64047252) (lf 8740315387177000) (lf 64047252) (lf 64047252)) (node (lf 108187) (lf 5216926054750216) (lf 108187) (lf 108187)) (node (lf 220441) (lf 16377276037156) (lf 220441) (lf 220441))) (node (node (lf 9857679021582344) (lf 12527360030744) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8740695599) (lf 15418152481838) (lf 8740695599) (lf 8740695599)) (node (lf 62245541) (lf 8177086256685064) (lf 62245541) (lf 62245541)) (node (lf 210255) (lf 14319978842172) (lf 210255) (lf 210255))) (node (node (lf 91811) (lf 12529507520540) (lf 91811) (lf 91811)) (node (lf 14114132549) (lf 30115151936) (lf 14114132549) (lf 14114132549)) (node (lf 12885122300288046) (lf 13487825778700) (lf 12885122300288046) (lf 12885122300288046)) (lf 10877022256144)))) (node (node (node (node (lf 75403) (lf 13214557423128) (lf 75403) (lf 75403)) (node (lf 31052354215) (lf 12806265531420) (lf 31052354215) (lf 31052354215)) (node (lf 54367883) (lf 34150087776) (lf 54367883) (lf 54367883)) (node (lf 64349875) (lf 11428945218574) (lf 64349875) (lf 64349875))) (node (node (lf 11279883) (lf 13770116599866) (lf 11279883) (lf 11279883)) (node (lf 16241060825228) (lf 7894514719031326) (lf 16241060825228) (lf 16241060825228)) (node (lf 126687) (lf 14527769911332) (lf 126687) (lf 126687)) (node (lf 17557085609182) (lf 31180509240) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 28089588361) (lf 8948394743058448) (lf 28089588361) (lf 28089588361)) (node (lf 7664849433) (lf 8949360573836332) (lf 7664849433) (lf 7664849433)) (node (lf 12391577405141072) (lf 11703821554696) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 207143) (lf 16377544472614) (lf 207143) (lf 207143))) (node (node (lf 8194894349) (lf 6415395885439000) (lf 8194894349) (lf 8194894349)) (node (lf 34276212407) (lf 17070110579758) (lf 34276212407) (lf 34276212407)) (node (lf 12673603213496360) (lf 8172963624921100) (lf 12673603213496360) (lf 12673603213496360)) (lf 215393))) (node (node (node (lf 18106885) (lf 33328787484) (lf 18106885) (lf 18106885)) (node (lf 14103628297) (lf 17480549957660) (lf 14103628297) (lf 14103628297)) (node (lf 107089) (lf 15972884860936) (lf 107089) (lf 107089)) (node (lf 125653) (lf 12251141530638) (lf 125653) (lf 125653))) (node (node (lf 9432439139080714) (lf 15420057501768) (lf 9432439139080714) (lf 9432439139080714)) (node (lf 88745) (lf 15415736556584) (lf 88745) (lf 88745)) (node (lf 59093717) (lf 28364535850) (lf 59093717) (lf 59093717)) (node (lf 203659) (lf 16798732839016) (lf 203659) (lf 203659))) (node (node (lf 11415071237) (lf 6767925729979408) (lf 11415071237) (lf 11415071237)) (node (lf 8471209515) (lf 8950597524426796) (lf 8471209515) (lf 8471209515)) (node (lf 120549) (lf 7329775102217224) (lf 120549) (lf 120549)) (node (lf 214327) (lf 16378081343530) (lf 214327) (lf 214327))) (node (node (lf 25677346447) (lf 6767926803721240) (lf 25677346447) (lf 25677346447)) (node (lf 17070649) (lf 28501911606) (lf 17070649) (lf 17070649)) (node (lf 29153899) (lf 6696319497816076) (lf 29153899) (lf 29153899)) (lf 207213))) (node (node (node (lf 43848327) (lf 12804414010408) (lf 43848327) (lf 43848327)) (node (lf 5372024291182269986) (lf 6766965536346142) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 43603) (lf 15972885909516) (lf 43603) (lf 43603)) (node (lf 127609) (lf 11702191019028) (lf 127609) (lf 127609))) (node (node (lf 4866634042318787590) (lf 17484854656096) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 49112723) (lf 8738940997632040) (lf 49112723) (lf 49112723)) (node (lf 38427) (lf 29980392508) (lf 38427) (lf 38427)) (node (lf 208143) (lf 12254094320676) (lf 208143) (lf 208143))) (node (node (lf 41759383) (lf 8739487532224528) (lf 41759383) (lf 41759383)) (node (lf 8202770973) (lf 12806265531438) (lf 8202770973) (lf 8202770973)) (node (lf 30726757) (lf 13074970474504) (lf 30726757) (lf 30726757)) (node (lf 219457) (lf 8175854943239218) (lf 219457) (lf 219457))) (node (node (lf 13215790084240) (lf 30104666136) (lf 13215790084240) (lf 13215790084240)) (node (lf 8036632260609156) (lf 33334816826) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 25028547102764) (lf 8174475453420556) (lf 25028547102764) (lf 25028547102764)) (lf 213919))) (node (node (node (lf 4758337233298133508) (lf 26221245486) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14645746219) (lf 15414394379294) (lf 14645746219) (lf 14645746219)) (node (lf 8600133718083732) (lf 28364587050) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128699) (lf 22322116646) (lf 128699) (lf 128699))) (node (node (lf 10876100109) (lf 37763088) (lf 10876100109) (lf 10876100109)) (node (lf 8470687271) (lf 12530044394540) (lf 8470687271) (lf 8470687271)) (node (lf 8811378329097370) (lf 6272457225279496) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 217373) (lf 8600951750447140) (lf 217373) (lf 217373))) (node (node (lf 11015690987656) (lf 17062862796824) (lf 11015690987656) (lf 11015690987656)) (node (lf 17062723119) (lf 50364462) (lf 17062723119) (lf 17062723119)) (node (lf 118375) (lf 5217064030575628) (lf 118375) (lf 118375)) (node (lf 201041) (lf 15970863194172) (lf 201041) (lf 201041))) (node (node (lf 5263725831013024772) (lf 15415736553500) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5911824443228325896) (lf 8739906291539008) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770895) (lf 16374054811660) (lf 62770895) (lf 62770895)) (lf 12526289710096))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2586cd35bdaaa30e84ba3138e6a1dccfb63e546cf692824206346c76849fc668d828e032848a7ee9ae61b19afa2368aca6ac9ac61dc9fde0cf86ce3a78d7e3e78c523328c2a6bb46c7032848a7f19a360a39ab20f88af6106801e02585ce6849aaa6b1833e098867217d87721688e6a35b8e9a1b1851213e9af26a688372e684dd032c0ca6b144bb09885a1032c0ca6b69fe66be84ba19c85ce6aa44bb0a39a7e03284ba6a69fc668d8d76684833e39b9a7e0a39ab20329ada17f9fe66be8af60f59fc668d83e2007814e1069a2a11684a217380b66bb9aaa20d82623a14e6f0f89ada39b84de2e69af2144940939bc55e1569fb135dda7e0a39ab20329ada17f9fe66be8af60f59fc668d83e2025814a106845a12885ce6bb9aaa2c182621688e6e35d8e3610b855e1378ba66bd44bb0a39ab20329ada1dc9a7e17f9fe66be8af60f59fc668d83e2150867612e9a12025841a11684a21739aee6aa8b06098842e3a1dfda16844bb0cf813a13e86c612e8be73928e99032dfe66be8e866b19af20329a9a13f8b8269f83d67f19a366ac85ce6aa826217e867a1688e7235f8e522f984c5032dfe66be8e866b18af669f83d67f19a360a39ab20f880ca106845a12885ce6bb9aaa09885fa61d8132053814a68a9a1202d806a20d8e3635d8d7239b801629c85a961dda366aa82622c183d661d987a13784d62a58bae2e9866e1a59af61688e6e35d8e3610b883615880aa68a805209a894a0e0886a07c40cb6bc83e200780961379a122e985120329af53a1dac67f99afa2bd9a7e7f19a360a39ab20f88c2a3069aee68b9af611b8cce3a19a9a2e684de007814e052841a68a9a12163833e15894213a1dfe66be9a7e0f59fc668d9ab21739aaa09885fa19e85a21978e6a3ed8e857f9da7e7f1828e0f89ac67f99aee1288ae2106809630a9fdd7f9dab23328ab211b8b067f98b397fcc7960298afa1ee5fef23588da6b99feb1e580a62be87bd7f9dab23328ab27f19a363d68d763e68c5223588da6b99fe31e580a62be87c17f7da1268d833e7f74e4b3ed8e497f7daf2144940d7f4cb062ce5fc70a383e20279fc66bc8aee10684a217285d66bb9aaa6be8ab27f45fdb38d8fba39b5fc7027828e6ac83e27f19a1217285d66b19aaa6be83de30e8abe7f4841a29e8a7e2b89aee3328c4a3e58d6e38c8e6a7f59a7e7f685a619b867a6a6814a1385fdb17c84497f5c3de11b85fa7f55fd330e83de7f69ab17f1dfc66a6809e17285d66b185127f45fdb116848a1289a7e6bb85fa3328c4a3e58d6e38c8e6a7f5c83600485a97f4dafa6aa828e6ac83e27f4841a12284a269f9aee17e8cca58b968e328862a24a8ce17f4c28e6ac83e229e8a7e2b8840e6bb956611b9a7e7f3c44e7f2c02e1375fc704e85027f19ac57efc99e20c428f7ef9ae62be85326bc9ac614b9a121459a9a104813a2e084ea7f19a360a39aaa17398767f24dab3cc8da97f2c7961ee87c22608dd728588f50a3c06a0cf879604e83da19e82621318e4a35b8dd60a388d61f05fc72e083da17285d66ac9aaa6be867a2af8c3a1318e4a3948d6e35f8e9a3e58e721b28c4a18e85a57efc52e68485166a6813a14c9af22e083da6b184ea2b09fbe6aa867a7e984c57efc0721e385ca1739a366be833e23681821eb8da23b2cfaa3b25fbb0f880a62be84192f9c13e68a813a684821e14b8132134c09606440cb58290da15285626a69a2a032814e13540cb2e99af62eb987a134960a7ee8be669f855e6b686926aa9fc658b874a7ef96920328be221a96817f1c5fa6ac5fc33dd9a673ea8e212f9cba62eb960a7ee84d26bd8b9a6bc8b7a2a190da03184561139fc26b6848a1259a666bb8ac62c08bc23db85921638d6e079965a3e188461bf8be57f0c0c67efc746077822e6925fbb6bd987a68a887215996826b68be206d96921d394dd7edcbae05684e17ecda2a6bd9faf0539fab2e984dd7e9cbc27e8ce4a3ed8f6d7e7ca0e25f8a4d7e6c3da02d854610c5ae33f18e056a7caea34541ef2458e0e3ec8f2107ac1ea00b81ed4c6c64e18e86524c6537f19086564df5a2f6b1877e6ac5a2702c8b0610c5a1f6899a1e68b854e6a75a1f15985526875a276a49a261559ae17e5ca2a2918d3e27c88693b9cf923b95f9328a89922945f6728b9f657e3c14a14681897e2cbaa1375f437d083967e1c32a01448372c1843520ac83624888297e0c79623a8af21f04ba32ac8cc22d04b9f2e88b9e27f5f7f26783097dec99e0c34b4b3ef8f0d2d1cb4a2978b457ddcf123ec8df97dcca060d18a3e7dbcdf63ef8f397dac83e21e5f671f388757d8cd0a3515f5f2e984e57d6ca2625e82aa19483667d5c2ea7d4ce063f18ddd0c4c9a20c342ff0c4892a0bf5f4f1fc87a622586a33b18fba3bf469f1a889fa1a75f4b2e08bbd7d1cb022e18bed7d0c2ca0c98395504df4251886b65045f431ae86c25924bdb289831a7ce4bcf2f38bda2a95f3f0cb83897cec6f27cdc2b20d75f330f483fd) (ReplayFast.packedGroup 6 0x598cd5e597cd5a5ae565724a894e33754d73278b4e335460b853860a53994d6423908a28c8cfe35794ea3268d3e589e076581cc1a346534316ca00d182ccfe1d3832e1a986aa0fb9fae1829606559963618c8a324d09615581c60a33f874e0cb86a60fb9fae1aa8d5e5598cfe39d963a18c8a3258693431bb84227879f967d8460b33f874e39d9662182966539dca323268d41182ccfe0cb874e1a983ee7eb9626167956625a9ffa1908c8a4d082ae5958dde3f18e76182842258156570b982ea09b827a03a965e5958e3b2318a1631f8e397ebccb27eba0a57fec74e28c9ffa0e68599853d6928539659375cc66375614f3569689852c96283d429b2318a160a661430af8a360e683860c38306071a141851cd1a3378bd22f2a0c17fdcc6a7fd61430a4810984fc422183613b2279f653f2c5723f28e673e48e6584ddf520d75faf342874a0cba1327eb86a984cca360b4832e0e5612f2858d2584ac29601446231138629187c61e2538621849ca0a09ea1230aaa039847ccb281f611b27589da1a9604728da045845ca2a842606727689ca81961131d2a0493efca2a83b410b04281020144e9728c8cf232c873e3504e7b181868a39e8fbe3a5610f3f18e75842c9962944f1b3f18f1a24561073298cae2a9610328a88aa2638a4983fcfca3bdcf923bd60fb03882e9692cc7e69260f709e82e583cca2a80560ef22d8a5583acbd27cfcc7a34548f728d874e7cf429b0a688f5839c8a621d60e33288cdd837cb5a2a9a0db2f28cfa34560d328da0d1835c9662238a3d834c7327cf5ff72319ff56aac8c66aa60cf27e8d1d39fcfb239f60cb3cfa0c73ec8de5830cc9e3258aa582fca1282eccfe34760b7300886982cca321d0838a27e8d4181be06e38160af3418d022a960ab2338d0231060a728c8d0a1d38d4d828c8c623d4e173af8e160d848ef23188ed827c31e1ae8349826c34a825cdf637860030c682aa800835d04bdf520b9412b04a801a04b609333ca08f2848d1d809cb5a80960773268a323158c6233ca075822c27a80ac8be80a608716c869d820cc9a81fca3233c8d4181ec5b21a9607734fa0732fc8bfa2a9606f3f18f3581aca361cea0670b48389808c9a280860630ca81c60e1603b25888be80e605f3d18f4a3af605b328a0572668b663394fc33f18fc1814c1fa0d1604f32882d2812c5b218960471d182d27cf5fdb1d29fd980bca2a80b60431f3883180fca261b983220d74f133ec8f1180ec8e60b98f0f3c38fbe37860373428c9a28c873635060333c38fbe382602f264a01580ac8e63c48fb237e8349809cc9a28c8b4e2a98d062fc8d3d808c2c60c1601f28c8cf23268d3e2fe8bf2337a01b3158c622a94e173d28e1537dcfbe37d60172848a51804ce063f18ead803c2c632c8625802c63a74e60070c68bda800c34a7ffce063f18df17fec2be7cf5f9f28a9f9d7fdca1626188f57fbcc9a31c89863375fe725b8a3d0ffc07e0ff5fab0529fa938cc0f238c8fb63635fdf2c98b222545fdb3429fcf32c8d412a6ca9a2a180be1134deb3d28de97f2cd322fa5fc708781897ecc01a0635a9b17f8b0e6a64e873338b39067c596065c196007819d388ce863885fa726883097e5cb1e2e99fca1154f772e684d92f1ce223ea8f762f15f832e1855604f84c16becb1a1258d6d6bdc9222499f953a8cf8a3a85aef33c8d1d6b9c13e15184c16acc3ee18484496aaca0e23d5a9b0f4845e157842d69fc14e1375a4b2858d1d1ebc78e1eb5a3700681dd3b4cf323b45a2f2aa8e1961ecb062d047d71f5805161dc78e23687a9502cb7e2ef4e9f3888faa3a786c93e8c9822544ceb0289f81336ccda2498ce93d7cfaa3d74d9f3ee8d9d3e7ce521dc9f993e0c0c61378a861154d7335c80153a1cfaa3a743830e081dd39acbaa27f4e4f3e68fba3d64e3b26088f537bcfb639a4d8b3628ded346cd1a2758d29361c0d22544d7f3b38d773e28fa11f0c7961f04c4f2e083da04e8c4d35bc0c61134d6b111844a00b8a861394c4f7e984c12e4cd863e04aab3ed8e311dccd7e38e46cf2e084bd1b1cb922e589fd0a3ce363ee8e4d032c28e0f880ca1228e9a6a686c66b686ce106801a11186126aa877219e9ac51dcc28e0328e9a6a6848a1b19ada0f886ce106801a1138b1e6bd8b8611186126aa8096684813a17c8e867f19a3612e8e726b18d7e13e8e5213146c70328e8635d86c51b3dfc668d8af66be828e032848a7ee8ae220a9fee6ac9aee3328aaa29e8e9a6a68e866b9807a1e383e2112844e02a80c668a813e35b86ce6b686126aa826230e8016313877235a4d6f17c9fc668d8af66be828e032848a7ee8ae220a9fee6ac9aee3328aaa3a186c66b6861235b4e9b12283e239b841a29e8a7e7f34e87122828e0f883da0f79a9a6aa8e6e1068a7a29f844a16c84d939bc01a007844e2a184dd35dc48a0a383e219b86ce6a684da1358a7e00784191b3c6766b146c70a380ca12283e21b1801e00b841a29e844d1b1c6c6)) (q (ReplayFast.packedGroup 6 0x3854e070a686ba0c78a1a3818d5a53ba1a6587963e7cea0127eb4e17869963d381ce061ba86e25874e0787a86ba2818a1a2598d5a43d90f21e08ebe3d28f468358a3e496888287396a10a6cd5a5944117596860a559811624789263818cf235086da385898e2678982870829a8708a06357935a59396aa1ae827a8278ec386c8781385d566182965a0458e0633c89262478d3e3008d421b6a1263b0a1c2597897e591831e1aea15a385933a03a9fda4c196a94ced67259b94da282827a287a0014c1dfda53896125a581b67d64e174ce934e4c18a1e385565f870966250496b20c7a14e8819fce5394ec32659689381ce06263965d380cec238056635938d5e5924e07381966287ea1f625fa1c283d8d564d6967a80f96a983dd35e59f96ae80fc0ea7f6ca0a09e963b0b7a0968274e07265965d045d65a1829566045a1c238196667f68cf258e829b59294125ac831e0a69fce853563b7f68cf28708a1a357935a593896e0c786ba58ea1be53a86e6879563b1ae8cf27f3963a87c82ae3ad8fb2379a0f669296a9381d5665968116870860a381a18a8499f3659d964a539935625d80ea0aa82ea7d4a03d862d66287d9f37284a1c9381d5665968116870860a3818cf27f39f3686286ba166a0ee85396b183bca1283b524f03a924d853d35658596361b88c8a853618b8569649381d65a5a38dcb3559691045d65a18295663729fda8628116599964a504831e0a6864e5ac429b599964a53986e633c8a32881a199045ccf22868a06357964e53aa1be0c786ba1b9969e879863258e82c60a696aa256a1fe3818fc637c8f368278a3e09b888a0c2811649562032f28aa5879e1fe864ce063f18eae1e0618b854a1925a26137357968d7f6d65e599ca12840565f599965e5ac56673579665372d65a1829566879a20228c8dca59d967a5908a128058a4a854864e0c786ba0ec88a2536924e59b8a261b99fd9372e20228c965a18295668828a128058a4a85483b222894de5a3831a289887e193a20e32ca18a3729f3a3818fc63aba1361e086ba4924dcb58c8dca491618b1bca189883ccf228c8c2234f620b559860a596a1e65a262072898c02585969a385c1b63856203559860a596a1e6880967a355967d880d566596a1f628a8a12292a15221f88b622894de5a38d5649696a2372c1ae37261fb5938d5659461f759996b1879d662849ccf27cddf3635796797cdcd5e879831e1aea20232c8a1a58e86de84994ea7cd8e063f18f3686fa1f9849ca06286a1f63af8f4a3d1a0d687ea126495620328c8a1a3508d3e1b68c0287e8f363d18fc63d28e063afa1f67f38d5e87fd4ea586969e06d836187ec9662818a1a3578a3e220969d87dcd5e87cd61a58ea1ef18c9fad87acd5a59f4e733ea8e71879cd5e59361e3326a1df268a1a1807c9a280761db2d9a1d1875cca233961d331a8cd9873c39a0af8a3607583860c9832a042831183bca2a0eaa0ed372c0e637261bf28c8c02866cd3e3518cb21d5498b26282997f3ca361d49fcd849ca3630081d634f89468394e7722f88e1182ce76284a162559965a866a1c21828e762848a2a0d58cfe872892625fa1be3478d22311a1263068d3d849d35e84996ad86fce761828356284a19a8729566596a1c286f61cb28a8a52292a1c722d83bd870c64e192935986fce7625f8a12866860a5968cfe3478c46355935a84996a986ec27a80e61b7039821586ccdf63ac619b39d89962848a2a29483b21664dcb7fe82123b88fb237261373b69ffa5a05fdb06b8e17385878158ac7ca20056273bb8dc139dd68a8669fda39d895a25b962a4d44e777f6965a39da17a35690f231a85b217785e2027841a2bb8d1939ddfda5968cfe31a8d5a39da13628c8c9a34fa19626190e6438962584dd6ae58aca168584e77182965a8668d5a0c69fda5598c6a2898cfe86c8a323268e7634f86da865899a58a86327ce82b23818fc6377a0f640c9036589562b289962a4cf80ea19282aa84d82e986cc31a289935e58f864a0aa827a04b9f39866dfda268a19a43a90ee86bcc6a851602b282a02986ac9a2337619b7f6a19a59661a7328a1a331a8cdd867c3e2177619b2688c6a3568cde32690f643ca145865cc9a3376173177a1721785fdb559860a0c6965a86496b21938a2635596b628c9fda58596361be84227ce8c8a0ac93433838e7e183474b1d29341864e1925a3429b31f8299864cd5e596618f0aa82e5862c6fa57f61873048d19860c0de0ba617f28987267cd617b28c9fd985dc8be09b88e585cc09e106616f289871e7cd60b71f3a0b585acdf6371460b182a15a5374dd33b08dd1859e0c63724eef3f18eed858ccfe31a8d1d857ccfe81e615b85683aa166534703780e64d1615b2848a2a295883722d85990bbc3ea20d42df0bb890a0b761571c8a13d854ca12842ca2a0e8a109853c2ae803c4227eb860e8438ead375c8c6375490724289061835ffb2cc897203987ca22188017ebc6ee1e0566735596b5) (ReplayFast.packedGroup 6 0x2d28f3a28f484f243884d33acb6620c882a2518cea40c619b1c2832259c618b284a0f5861cdf60d1617733f8d21856c2ae191a149855c7520e2614f1c686093bce0c63bc61330508191849c94e0e25f5f2da8cd9200c7ca06b88023bc4e177d788e5200ce1620060f72638a51839c43e32d8b29353c08e0484b7332c87523534b633368b722d887b97d3df4e0b760df02e8121835c74e832cd0a35060b73508d3e1b68bde0d9885282acef6384608b311a1753b9c0920624cab32a85ba31049172458ee6200606720e8bf621a60633d48f5980fc32e0e550d73bb88553bcce0e3bc90d52e7e10634f48672e788662106027535811634760230ab86460ba60171f2884d803c08e1ed60032648a497ffdffe0d65fe725fa0f16bec2ca0145a7f69f8c662859af969fcc6669f5fdb0e1832e1d650e72d28e1683188e60b88c4624390e57f2ca122955fb72648a597ebc9be2135fab2ae9f317e5c2ca09a5f8b23f9ff217b5f832ed8d197ddccf23515f732849f6b2638a497d8cade1ee5f5f3c382e17d6ca0e25f8a497d3ccc62395f433009f3b33c8d3d6bec98633688ee8288b626895ae723ba0a20a787b969fcb723365a2702887b95aaca1623b50e743988015a6c11634f56972b787b140dc63e40d50d728790d559ec78e7d3537f289a0013f5ca0a8224fc728d9f413eeca1a7dc4fb7324a1553eccb027f24c4f1408c4d3ebc89e82d4fab28ba0e53e6ca1a83543ff2b483fd3ddc3e63dd4d6b0fa8d693e0c3ea3e04f932ab94093e3c3ea3dd4f8b0f59ae53e1c3ea7e544bb193937d0f7c3de12e4f7311c9a251b3c3da1b34e6f0fa8e6d136c3e61364363289836110ac3d610a45ab0f785a9169c3de16945af0f785ad168c3de16844330f5843110bc3d610b44c30f684c1131c3da13144bf0f684bd1e9c78e1e947ab1e387a90fec3d20fe44070f48405213ca1e21348e722f88e5237c8be237436b28983690d6ca260d64367289836534dca2234d485b2878859215ca1e21548532878851100c3d210043f70f483f535ecfaa35e4e8b3ea8e8935ccfba35c4f6b3ee8f993b1cfba3b14e1f3ee8e1d3d4cfba3dc4dcf3e48dcd3c7cfb23c74e473ec8e453cccfb23eb49c73f189c53a4cfc63a44e633f18e613aaceaa3f54f2f3aa8f8d3caceaa3da4f073aa8f053b5ceaa3b54dbb3cc8db9365cf323654e8f3e28e8d376cf8a3764a773ed8a753c9cfb63e14daf3ed8dad29dcf5229d49c73cb89c5245cf262454f233ca89153c7cf222454d833c78915005cd820054d7b35e801559dcb0610dc3d610d56730ac835f289835d28fca1a28f566f268a1d5598c3ba3ef565f28ca015593c3da7e0563b0fa9a7d35bc3e635b56170fa9fa9584c3ea7e254e728c9f61538ca2e7da54db0fa9f5d1ecc7961ec47bf1e587bd310c8ce310426b2348269106c3e210644530f98451115c3e611544d70fa84d5295ca2a2954a5328a8a51293ca2a2934a4b28a8a49113c3e6113444b0f98449111c3e611148ff23188fd23cc8c623c48fb23188f9210c79e21047b71e587b51eec7961ee486f28b886d296ca2a29647e31e687e1139c3ea139535b0fa84d9138c3ea13844df0fa84dd21cca2e21c486b28b886921dca2e21d487b28b8879353ca323534d3f28c8d3d351ca3235145c70fb85c50e4ca360e4438728d83850e2ca360e2438f28d838d350ca323504d4b28c8d494d1c74684c533f329a0a94cec3e66be53070fa9fb53a6c5163a650e72cb8cd9337ccde33694d6325a0dd340cd063408bfa80990e38068cd90e5ca360e547d31f48951435c35a26f884d40dc2ae25b8a1a0baa0ca7f950332668fcb2d98cd53d2c0820474f471d4a0653b8ccf27f34ebf2f2a1052c5cb162dd4d2b2f48c7a34a4e0728da061071c1c60738051375c2be23d48370e8a045182ca260aa835d0a6ca0a09ea09d045ccfa33d8aa5040d65a559811604089a20a6864a4d2429b045810226889865968992559860a26688360a696465598956261899a2688cf2249891e34f8a061ae8bf22fe831e3758e063794e173ec8ee1238c8be09ea09e7dd88e1381cc4680690e28229031379e186336483759d964a5a9935603a864a7f6429b0a6864a356935d0a6c29a356a0f5040c11620d8101375d036439a03e4354837326a1a1188cbd28804103040a1da0454103045965a182956604088361888dd65a4965a1ba968a7cd965a559811620da0ee86986ba49493461e08eb63ec8de658b934a59a82ae25d82e9375c60a5914623188829920dc632192a1a64cf46232818d5a59f935e83d80ea375826e58e4103045965a559810218ca1a658b41035a49566182965a0458e0659186ba1ba8102559a1a61888a2a28488362924623539961658d8c920aca00d040d65a559860a0458e06591a1521ba8cee166839a43b90ea873969a5ad82be55996162f88e1632883123398cde80881022d385d21884e1758596b62888a361d696360e48c9210881a23f28d35381ce0618c8d5a))) (q (q (ReplayFast.packedGroup 6 0x8b99e8e13e9c0d8b9c4fe1449bb58b8dee679a85026fa62df0bd811d8b6c03600ea1058b5ccf23068d458b4caee10662cf19e867e78a4bbb2ab8bb98b2c046841503325690318b1ccce6f55e8b7a2867e19c9e757a2dee219e9e898b0cdd23d362bf0e783898aec3b683c62b7516a2b305b92958abdb4a13b9b417dbc16e4a05a9f1439da531dca1631d9a9e23b51237db834d447d11e448a071771cba64d65bd38ab9dc613d84f26f45dc777185026dc62af7939d9e1439ba9592c02600aa1050d4d64a05b92990d0c34226d83518aaca162f48c76345629721489ae28f628f3518d4a32ba0ad422cb6e422628b026814206362871a786a60cd84dd861e186382627725e82e5876c9d627686a920fc83e0145f8721d887225289f60e541c787681c687683920e382ce7e1626705081e5898cb3e896cf2a38b62430cb838d884c92a252882d074c7de074886d880cd524c061db0c982ca0e25f970c99f9505ac7320e3401705a801586ecb3e03ca17f3658f65857ccfe849cbd63486123263a21182cccfe1a950f70ab90f56bec2ce6be412f09e89620c6812d294e122294892624aa0b1848c9da2758742849a03b1d08d41245ca1e1f289157d4ca0a0aba1b96bbc31a18257932f58d195acc7ca07b436b89d836904bc2b204b9671590d6ee35496f558dd636590872a1c59509590d4f21c696bd58dd6321c3872653d56331c787061c89531588ca0284856070aa812e18254d702887c14d5ca02239534f0458e232b6a2891b5c3fa38886d5495ca3628c8769493c2ae0b9524b3218c8a5e4524700784dd43dc2aa546508f2288a5514ac52a0bb508b1f3889e20c4c0b30296853b5ccda2518c6e20ca2422084c0b3029349385c8a24d34c0b5968c0a0eb83ba5038ed65379666284908a495908e385a1d9423c2aa258827a311a0ba43c924a59080e242350f30aa93563838cc6831a149422c2aa3a5896209e925a59fa0520388c460b8a0ba3779ae28984ed70eb83ba3b5908a5378a120aa9246311a0ba5a38cc68528dde6b8935685f9621422c3ae5378a128008ed60ee92463118cda3098d193b5ca120eb83ba3b594de0aa9f528148c46422a2966bb963d422daee5ae4ed728483ae32f8992800908a3b5a05231194d6336a1962d68c2643c90f68804e17258827a28282aa814924e385524709e8a0a25888e63c29ae2814a17e49155ff1c9872a57f4c0b30293494d4c9da43ac72e85750d72d38cd9302cc0a5a2a24e896508f0b88dde6b894de4d596453cfc2ae58b4c0b5038c0a5968f3e4238e9689796b5423c27a282908e43b90ea58d96b25ad82ae1918c8a8568cf280e8dde311a10e3468bd23afa07e34f86da81c8606167933d423c27a282a2a24d4908e24382ae58f8cf21d08d4657f96062f78c023119632239888a06c90d63c2508f282827a4d4908e38580de876c58e559508f4238742897508f311960658f96ba191908d581ccf25818d454d4c3a63fc8ff64d4925a8a3a03a1d0a07e3118ebe346508f09e8a0a80e8c46346969243690de3afa07d3cfcf3e43b90ea89996b53cfd65a5038c0a09e8a0a42383a68a1925a3cfa1da59f508f8a89659422d4ee422908e8994f3f0388f9a2238f3d8a9c99a2d988218a8c5960f04d033268d423408d498a7c9928695257495a052311a29a5a352570c6896209e8a0a495a29a31188e63c29ae2182872a490629b264a0e1814c2aa0c6896209e8a0a38588e63c28f166b88e028148359271c9c637c62970aa827a2828646856a03a3778c466b8a0ba8669aee5945f5309e8a0a8a3925a80e8cf27d44b132848b117d4cc463474ed728483ba3fc8ff6495925a2c4c9922c441677d4a17d005c1661e98ed6005629305380513e0c14e3e0628f4918646495628b2b58d198a1c74282062831ce832e4d185b21a786a6053961189fcba6137604b2848cfe8128d2289ecc2e292627782a885589cc9d2292624f31aa24e346626f81f8d463298ebe81ca26b31e8d19899ccf281d8c9a3798d3d898ce965948322182871258750e783182e13cfcf3a4398f3d860c656860625f5a4a25b354968d895c14a13762538438ddd3d2c0be3d2624f30a8cd9892cebe891e07234f624302387c188fc79e27f623b2808a3d88dcc0221a62336b88f363e6622f2488869853cc4682e4b1333c8c9a34fa1963398d223188c562c4a14d88ac71e06a8365812c92a249872e81262270cba15d888dae24d5614f2e38aa55a9cd0a1a953570c8a14d4d4c2ae0aa92460e994cd302cc0a4d4896e5a94c0b258895a4d54c073028c062a941db0ca81da0e1617f0c6a17d887c31a0d747e31f88951213c84e0d6621b6b88361885caf21ec62132db88aa20c620f2f487b9882c94620c62071f38869880c1163454ebf2f48ebd310cc963104303249894e0c061ff253830587ecb6a87461f72bc87bd87cc9a22da8ce587accfe349606f81b8a3d879c1120bf61d733ca1cf3268d3d870c1120c361bf3bd8f4140cc8e6) (ReplayFast.packedGroup 6 0x11e991d657d95e66d846664b63c7025a2d18f0ca7e10663bf02687c18eee39610063b72b8a3b30258419617c476117985d8ebd89e141992d640ca3228d8e9a637d9021d954c71dba342531822e637877e63858f762398f6141990d8eac22e07a63a72c684498d8cd5a57c54c78cf876e8d894c68d055e71748d1d531ca2e28a8a3616494c635694c257981b655f63631db89de272a342093a2d68d889de272985a30a8d218e8c32218244a72b884a58b5ca2a2508a36247a2d5129c4a68e4c08a106586b8e4850e14199cd616d85a61a992d8e7ce2a36580ed61ad86a11f99b58e6c0f28e5cd9638a639364d8512653481f20781258e3cc7e1f0638b3178aa58e1d492525a38335494998dfd20a483a37b35492057e8dfa27d2595b51d947a354947d313cac2313445302f8451640c93e250862e18aa34e7af55475c29712354970d548df4a7e8964d541ca3228d950654895465b858eb2c78449636c786640588311699ba11e8476678a36a620585311698de633847a11d98ea8da9851634d8d2158854a63658d36348556656631f24f894218b63070318445548d522541e31e541552328c8a365b895221ca97a95b8ca3228d97125b8987e8c163775c081ae49863075b094fa1bd94f15b0c7021c996c1541ca3228d95065bd870253d550728c8a361b986ea541607b28c8a3658d95068c196dd7d1c84a7d1587f27889de81e585b616848211d9949616d87e11e98598cdcb1a8cd637302f844d8dbc0be111636b02fa3672c6844d8d8c5d6347635f27789ca84954c728b8a3228d94c657a81b65614e9f3a79e0d8d6cd524ff635307e80ae03b54b728da35252d94b21c995698d4ca3228d94c68d495858d5d4b6531a3531c7959952dc72a1c894b58c0d57e5618d5256054bb28ca30252e872a1c495a552eca3228d94c61c594b968bda2e8c2634f28c8a361a487618d2cace8d1cc3a312634328a8a360f2633f643877e642633b27889de24f8a322508a361a9862a1d96337113803a2a9633311086295b8ca3228d96e253e871a5c462fb02ca2f9551c7121c595458cbcb1e113632b28b8a3608a81e98c9c5fe10b6323153813e130631f28c8a361bf86fa1b895318c6c0b210d63171fe8b3d8c4da2e0fe630f2c08b3d8c2c0b6158a2f97afca3228d9ebe1d963071c296f58c0ca3228d956e561871a52c62ff08781e98becb0e10c5ebf7af87615baca2e28c8a36541974206b927558dca3228d9635497ca2e28d94f65ba81ae49762f728b8a328bccba62c78c0d8bbc14e53662eb0c68a060d162d70c283c58b3cf3688e5ebf27889de7af623b256a2397afc5b21ab5eaf1738d25792c9de2728d21788cb3e787cf2a3905e172c78d6d783c06e0fd5e0b28b8a3605380c607c5dc32688ce5534c7161ca94d1767c5de23a85d9765c0627cc5d8b03480c621b5bd32e6851e58e4bc72b18bc66dcc06e7cc5ab7463918a0145a832618a1631988ed69acbfe1f6886943ec8162b7808e1ef50c73228b32334452314880960665063108872278745773a58cf281f8ca641885766ea8a82011804e2a5802a8b58d221638582066841a137a1da1719bd243750bf42f9dce765846a69a50bf42f845e11d9a8142fdab61189e2142ed12e414907a7d491b1400c97a282827a2398f163628e02856834605b900142dca161f045771658cf23518c1e42d85760fa83e200980420fb90620649b7243650b74189e160fa83ee1a783e20f990b67839d9e76f9dc2762854278290f942dc3ea0fb869e3a590ba42f90b682090c60fb90623339ead42dc70642d5e0f78583e60fb84667835e170fa83ee1a783e67859eb27af9e4a19d854243e62cb2ba8af23465a3768d818d790c6421089b95067c5820675bab6dea07e3afa2696dcdb728b29e421419ba98b2c4ee13c9bc96dcdd9e76f84fa6dc5db776d9de213c9bf176dc4fa13b9b8176bde726ee850676b5bc317b82661715b7b81f8ca633ca0723515a9f6f09a9e6ec84f66de5a9f1409a9d6f0dbfa77a84f279e5b8b6e284fa1419db56e2dbc213b9b897dbc18e14f5e0f11e9e0d782ddc219d9d9d6e4c54212f511f1409f01434c01e00f82a1433c01a00c82a1418ccf23518c1a33c8582167a07e3298d463488d1a8468c7a43490ce1608cf23488e9681f8d464188d1a167a11a31ea2ca782911d434c58233c8d223a5a07e3519062346859e8468c7a16581968b2a2e26e4a2b6447867e19c90d279e850e1229da56e4c58233c8d223a5a07e3519062346859e8468c7a16581968b29b92782c58e4345b936e99b9213f9b99447e2ce782867278150d332b8449418ccf2160859e81f8ca63518e9643486028b58d22346a11a31ea2ca2fc911e165867219f81968ba9bb20f8962e7db906284162eb065867e19c9bb279e9da6143962d8b9c04600a81998b2c3ea2e9a2ca13850d3160859e33c8d463a5a2d6348a11a7718596065a2e28b9962e17e9ec5433d0ce434a0718b9d62e17e964619e9e558b8e2e2)) (q (ReplayFast.packedGroup 6 0x1714bc71438bc5431c64243156478ad964562fc97a86056c31ca96c162bc0868b750332809031627c2b288a589725ea0211a1caf21a14f4b1248f49623c2be8af45230528521621c14e1355883264a195619c2d28554faf1d1a2253ddca323eb43ff0f483fd147c51e3dd585f1478f8d5eac2be5ea585b265a2b9294c3ae2945857284a001614ccfe692584f170933d20fc87621c87de20f57ab0e7a0d13e8c8c63e8486727f815221957a732ca1115d0c32e0e1430f0e682be0c38e0604256eb31a8d195b8c97e28388ed5aec02a2a0969f1278419594c9fa348563f76d9dad3c2e2223c256370fc9a9e1429b891a5c69627f56333339db1532ca32232879a32c94c9585ccfe27f560f461888245e51c722995e545cd1723578d5a471517345c9603354917557fdc1e3309c19579c79e1e6a235547c7961e6a2a5448ca02448a239541c9a286954eb128a171534c4a28ed54cf0c78fd5532c2c625454c71d0857552fc7966a054bb0b4862d497c9a286552431288cd923ac65289d468723a87bd1a0c68627086813f5c9623f549e3265965d272c14e89f4943006802e064493f026893b2ba87c116ed7aa5e88d525e9452b27889de14a893a1b686aa541858e8d7893a27889de14a86da1aa9506490a31e52f83e624f894218985ba53394ba2729852497997a6498476660847a619999a2a68ad68cd525f27889de1b686aa52e854e53180be1138b1a53284ee19d84fa497823a62554cb66c99c611e9935531d85a53184ee61c847666c54c764d84fe30a994d272c93a27889de14a86da1aa94ba8d792428c7893e250862653389ca52d85ce531995e10654c7025808a53194ca534848266c84fa62754d361384fa61c54cb62f84fa67154c7619999a120997952fca2e28da32a07a858a52e8e9e35b933a29e841a616524328c8a3658da07a54796321c497653a7ca2e28d801a00781f124ec52a531893a14a8e9e7af878649098de6325243490988e13e990d490e35e28b8a36632990a8ca81ea615858a559848211a99164ce98f93a7ca2e28d98e607a822e644493b3a7852a8d7924224e94be15594c766298da7af54bf66a99d215184fa13b84fe65b98c665499e6122a3c5490d4c624f891e8688a3228a92421659545490ca2e28a8a365ba924235494fe49b81ae5ce524328b8a365cf950206b92713a7c52a531a35e28b8a365968e9e58394ca06b85964904e9f0688a2e24f8a32247893a3a78556634997a52f8ce66668cce5a78be25ae54bf2c6849652d844e559992602f84766194e9f66a854665b8e9e52d8496654988255954b72c6848a2b8841a006844d3a7d9ba28b893e28d891e6788ce6333969e06d94e924ecc1a792452b531a35e277852a7929bd22e68c1a4d6a286137866e61f85c200b801e011814a24e94b664e99be63999de62b850652f856265984461168e9d52fcc1a6778a2e583884a30b99d552de35e7928c1a2e6935a14a89de8a185c2137801e011893a0529bd253394d252d98ce141988552dde4a306a35e2e684de052935a14a89de8a185c2007804624e94ce53494be15994b552fd8c6141995152dc52a533a35e7928c1a2e6935a277a28617084de007804624e814a00b987e52f8a2e28c8d325ba9742162884a63d94b6111824e09598c2617994124ecaee24e84a210654d33069bd263899d25348d3228b8a325ba9742212990e09599c1534c56615699d28bd9961533e35e28c8a3653394ca58795fe1c6987e58054cf8d78a3228d95e653b94ce61f94d1579e35e28c872a1c4871e594987e58f551f28c8a3681e963258d951d533ca3228d94ee532872253354bf14aa35e52f95e658598de531991264698ca15996e1579d4be8d794c6596852a27889de57986a617098ee2e684de0118c1a30a893a63d57ff2f897fd24ecb9a0fa893a24f8e9a2bb8b2a2a958ef272a35e531965a2779eae61a55e78d794c6579965952fe35e531965a14aa34209094be579d5064d698ae66f8b9a14499d952fe342093852a27889de27286a6579a2d5495c4d64d6801e8f0452b28c8a3614a87861d8a34e8ce852a1e1a34e28d8a321d9a35e531965a0fa9e0a3a6a2f6177a342090824e61a8b9a137804652f925630a985952fcae610fa389495ca2e28c8a3656c94be570957206d8be263b452b792852a3a6a35e49594c63e38b9a137802e05284461cba33d630e3ae66c452b27789ca348a35e495852a2e684de007991e8b4a35e63d956561ad86a629989614298c1637ca2e28da2fd14ac9ca052852a8f55257495858e640525728c8a36495858e6375257124a3da184869249563db250891e0c3a35e27785da7928b9a137801e00f9a4a0a863d72778d218cfd8f659654c7531a33d8f4c14a14a59a30fb83ea1ab5983668998213d99cd668c4ee14299a13dcc3d63dc63cf16c87653d2c23a3d263cb02f811d896ca8613759b78968b3965ac3ea1388a96014595f2bb8d25647cc2a8b4995e647994a1179969647c46e) (ReplayFast.packedGroup 6 0x1f2897a2458f223338d8a1f54d2b33c8a128248d2234a8c5e89247371cd85758fec4968d963f72848cf266a8d218fcc992690ca1269063ef0eba02d8facebe3069f39832c9a286b48671d3a0ca351894e24c886680f63e7284a16174bc0d211342e70ab86460b95caf8419f39711cbd65ba5a4331a8cdd31bcc6e2b58cd9162dd361629cda14284ee1419d42744a3d26d3458b690858a6d3833e1449cae750809e2bb858e106458b025a3e6106848a1629cfa84c9f8e71185467445a436909cae0cf9b4e025a3e6106858a0655a4302785d6751a3e610685ca122849e1289d2e73e9a4274f8c3a3dc8ab238d8f6a3308c498f9ca7e2bb9d4213f8512744a2566d362231aea2213e7cf9e3e263e32c68d6d35fcaca35f63df2b787bd8c8cb828c863db1fc87a535fc8da61d8d7e31463d721288918f3c24a0655fdb0b1899e1f4540b2b19409131cb82131540b142940a101dfc21015a2f68b84011d9dfda1d9414706281460e163bf00b801e0495b8b00b801e0475a9f6a79b8a14484fe6db45ab30e85a98ebc13e59381c236e8e598e2caba100632b17ea3297dac45e100400f10c800e130524f18d924d0d9c2b20d948af22b9f6983ec3b284547d725da0f9041c99e1f5805204188258d3c0ba89943270c983858d0c3b6845633f0b0839a07383850a1c2620a14193011802a06462eb2808a065235fff0c69ffe8ba633b05384e58b0e2c208363371d3832e83294e625389ca0e5632b2aa8dee8c68a6e16a60ff83f88558c5c0ae01681fa03c50f32ab8b068c54f0b0eaa1892eac96228290f23c2a219138cbaa138631f1ce878915cc42215c62a73278c962a9a01a8a962ff300a1d58bdc02e113417301a833e05c417b04d81791f8dfde1f862d32ea93597dec2be0e79f79213ceee6b8884d81eca1633c8d15270cc8a190a079244e17a32c84e62ea8d3d243c94a0e1485b0d98362243891226f89c2216a0fe34d4d4b222a2d22408f3635262df3428d3d12fcb8615484bd88dc05a2aba1431fd87a51b3c4fe1b35fb722d9fb50c3e1420c9830d2ebcbae137560709e96053bdc27a4df4d4b0d983622428d49240ce1288d8ef624088551c4c1aa1c450c725c90c54d5c95a4d540ff08680fd65bcbae65b4ceb2668ce959ec06659e4b572d58cd58b5c986319a0e15cfc1ae06a973d8b3c6f21be96d9873c88a8b4a2cd82dcd0a873485335086da06b888a214890a240a0b626f83698b4c88a7eb62cb06d88518afd23a03895cd29dca76312629706da2953edc63e3ed62bb037a2b940dc0ea40d62bb18f82e98adc03a011879a077886d8a9cb5a3365faf3bb9ae206b83660d8890e7eb62130468b6e267a2120c262971be836588fc8ca88f58f70fb98f57dfc1067df62870aa88e94dec6524de62772db882186fcec63d649b703882111c4c71289d456f0d8856e3998e11214cd3e3508bde1b6a2360d889b626f8a3e86f8851352c9b628f473f32c873e352484f06b884d89dc4b615b62373849ae23bd8f368a5622b229a235889c7da3ea533f4cfa071888c6be596621b09e88e5260e0a223f89827fc61ff56e8d5257061c313d9d151a1c0a21a15ec31bc9ec186cc92221b4f7b3a88f79860cf2e390426b0a482693efca123ef616731f9aa9855c3ee0fa869d84fe2ca1f0612f31fa12d63eca1663e611334f984e81c607b0ac871e84f60432ba8ae623b53430ac871e85b84224d0409302482a17d5c2aa7d58359808c0ba0145f8b86c834d0ccc062100426b0cc826926bc9ae0d35f6304382960bf4a7729d8f957b0c6fa5af59bb0fb99b94bad2ea10292e57afc16e0d35eaf03181dd793daf630088a227489d621a894634f5e4b1949605782e21a3ab573b3009739422c11a42247d332d87d1611c98a6115db7193863a56447b32ba87b176bccf21d58d41767cc7a8e25c1f2289f596f0c51a7945aab25f9aa91f5c79a1f556a322896a16bdcc02228908e6bd8a49679ccb234f59e33dc80b238c59df1c086fa5d559db1aba3ce1aa59d733ca125674c6fa1b996ed32eca8e2a78cba63659c3267812566fc0ba07759bb0f89d9d66acc1634f599b8598211662dbc217759831759ff25b8597b111844a0339fdd65bc15a13959672e684e1658d9621c6870a5e559635f487265d758fb31f98f9203c80e7d8485f21789fd654c92624a862510ec92a249862a6328439653c0ba047593b2bd852e8ec59372bca3bd649ccb2352591f647871a1ca96ed647d7d21c49755646c8a621c591733c8d2110ec43a014591306a820d643cc0233c8d3e3af8d21642c492640c0be04958fb82889827e258f70f885d963bc1aa0d858e712d868d638c01a00781dd226c98e226a041637d8de7a39ec219e9ee5637d8de79e867279358df19f86767ad58db1e688ca254426b16f82690aeca7e2a18b7509ac2ba09a58d324689360c158cf249a1fd632c3ee0f98629631c8322098ade1f040ff02e808204940fb03e800203f58c30b1a1c130fc5ee1768c3e)))) (q (q (q (ReplayFast.packedGroup 6 0x31244533328ac21208c4a3938b45002dd122eda1c27358ece1f998767468ac261e9f8274a84ea26d80968ed841a7488a7a3328c5272a85ca7438c3a3128f963e98aaa37b8ed27f59cf61e9800a01985aa68f85f21144c538ed9d2201e8c517e0c4ea2bd841a02589b561ed8767468ece1f9a1c2735845a127848a68f9cf601980b291c9f8161de1c273584ea2be98765a79a3d61ddd128709cd613a9fba1168ece1f9987674a85d61739caa743805e0b682621229cf602ca34561de1c273584ea7ee98761229cf561dcabe8709cd613a9fba1168ece1f980b261d9caa01782da03d8d9a3ca84a27488cca61e5e1f098a32961dcabe8709cd613a9fba1168ece1f985ca74385fa1289d223328b0678796753b3e1c2735a46e8709cd63b384a2748848a73d8b0691a9a3e02c9d1211680661fd987674aa47317585ce72a9d0e0b682628d1c0f68ca8d8d61dc7f62ab8cca1ea8b4272a8f5a1728f6a8d19d0d3b3e1c27358bb613a8ece748a3b626d4ecf8709cd62ed8ece1758d193b3e46a68fa1c273584ea7ee9d1a1fd80662ed9caa31489b5371c0b22c1847210d4c537ee9d1a2b0993a74a88da61d8ece35d8dc6314646f7fc9d1991ae1c273584ea0228bb612789b68efc23a8ef8189919c24a23a64630b69d117f1c1427f149b726d9b526d284fe6d8645f7359cee13f9cdd29bcace1fd847e0cc8e2638b8d763ca8c4a29b8b417fedffa870c50a8705ffb74984ee7565e4b0659b5175fcb0672848fb26089b623e84ea2bb969e68f84fa691569f022969d23ec8fa2604ebb08192b9260c9827358506745498313e84f273748fb13a88fa7f8898232f9ffa13e89b67538aee75f809e175841a75885ca116848a1288aca74c8eba73f9e4a7515d7f7fe84fa0369cb23ae82fe75f643f2d0a17e03d5ffb23e9fe27469ffa74a8aca26d8aee2608cbe13a8eba90f809e10685ca116848a1289d0e73d9d22792cb0617e87f6792643f3ae9d160369caa0bfa43d7fedd16036a45d260c0da2609d167fe9d2a917c5d672a82fe3aea43f0cf82da4bd5ffb2609d1226d898230a9d223328b61260c9b613e8c2a2d889827555e4b8c69e1f7878b4175fc2da490d1da05b92f523ecc7e23e49833338eb923ec4ea26089b623e8b634b3816e52548fb261924223e9fba0298b61490caee0279242106498326084ea02789b62bb841a1288eba7518cca74a84fa7585d4774884fa7554ebb74484fa74d49832858981371ccca74449b726d9d2613e9d5926dc5121409d1526bc9ae7518cce75f49af3318cc274f48eb13a81950c4c1120c446e752688ea55589b64f18d5e60f8a12265a0fa29296663ae92d221f88a2607982a21396922f5a1765f086e67eb8eda7fe857e578484f06b831a05b820e3708dc62138df626b4ebb1b0a47126dc8ea555831a25e89b679286fa5cc49b726da46523ae46623aa0ee4b448eb90f969291a93c652689b623a8eba194816e0d08dfa831a45d90fd73228488ea1b8a46d3aee4625e286ee5cc48eb23a92d2357a0ee60f48eb23a973126dc27a90f48eb91a93c65268d5e60fa4763ac8eba37d8dce23a97c20a698367d6887e22888aa60a981e06c89b523ae46a4f1949a357983e91d8eb683188ea0ab8fae5e2645f91782dd91de46a4f186525268d5e60f8a12911878291cd6921aea46f85797c191ae152919cd5e60f64631ae8fae5f048eb194a14a23aa43f90f9835917c0e2599981d639c6b663963638d895f9916c0c6079645761989fa7f34b7361989fa2dc64530f383ca0afa03d04bc6f218d812d913ca0a09e86e61ae937d864c6e618ea192866644b1f288862154487108848532accf632a64471b0878139dc27a39d588331a988190aca0a88660a32648a0e7d68c7282888ee0a7a429910cc7e5b8643f09ba165834c3ae834892a90b643b00b818d90dca0a09e834590ccc4682f642f0eba0f1805c88680549c72888a0a22f831e0a68cee271642b2038cd9909c3b280b4bcf2f396e9043c10e0c2642306aa41f1ca8361868c94e86858ef1be98ed906c94620964171c58be233b8d35904c3ee0f9861d850cab6850640f0cb8d0a1d386a9902ca6e10d400f2c38b86152800d29acaaa3929f9a29a8f89729de7678d85467245ca310c9e1e2ce5a2b7299a2a1fd9ca17b0c74e82056bf31f8a1685996e2346829e2baa1021ee550b1bc86e65d854f70fb83ea1ac54f30af83852a4ca92171485f21794f654286e253c54f71b786ee53d485f1b99ec10cccace0cc460319f854218096bd0dfc37e217604f2848a493c8c7468134e0322f829a3808f21845ca12845640785ea2d27718d3d900c32a0e14dd71758dd58ffc0221715f133339f118eac47611a9d9189ade321179de17c4ccc67c44dd70bf858e160a391316cbd289a4bf72fda2050dac7ca22181ae0da4adb7708ada4974c430e68dd5170cc5a1708c41892c37a8ea61bf3a38f611eac05e2ac87f623687aa86f8b416dccac61439b7105ac3ae05a4917) (ReplayFast.packedGroup 6 0x17a90ee10290c146dc7966a091b5582c7966a091b1560c752820557718da09531cc79631c96e153bccfe28d832e88f54bf1e5a441505dffa917536f3288a360b498d94daca12849535f27a89de254534f2df8ac62ef9fc276553172e69639494c77a603524b6dd9bae13d9be1436e2c228f4ff31af9ebd3cfc9da5944eeb33f8ee93bcd34e3484eeb8468d213b6c16e4b44e7b6f98e173339c31091c2460654d7f2df8d7d361c37a66f4c0b145969d245c1427eca265046c11a616811a0eb9fe686285961ce874280b8a124238a5621f926a4db942a30296d25d3974a492971a5cd82ae288864603899062454c0b5c580e25cb8ede5c84a0328093160389575280c0de0399369046d72a04687321d096e62808a775cc8d525cb4a030e7936e1ce96ca50a8a0237299ba6a04a030e787421b697321db8c9233b831e0ab8c6a7118c5a7d78c0a32a957a1af859e18f8e79046c7321d0a24e29d811a893972a165873a1d08d8650d8a0250e4d873619272160961a1af816e7924d8735496de1638582561961e1908589046e24e1ce87425ca8d865b7943a5d693761919d3616086be0464d87163858235496da3619619372d4be1f14d874dc958250d863e1624cab867a17129dd6425bc4a03354985a50c43130af831125cc7321e248573178ca9200e42a39d8aca29d438b0af875a0e247a328090da2008d56596985a1e89fd659a480328087a2361966659f47a34368d863728a021e882d63fc88551e8c7a24368d862808a1225c935e2008d563cf49734368d8628089968d08a4a5968d565a848572808a1228087a261d8a55200ce1628047ff03889720aa88023338ef11e8c7ca436897236187a23ba925222180e21ff8eda3bb960a06c88562f89691494cd865a3925a5058eea1e890da25c8a0222d9f5a5ab8a0a09e8e763c58d8a494a28683b94ed5a3d0da35592533ba82d62808a123cf88b6494540f5af92c54d2ca125984f0f284a0f93bacf0e4d247a328087a29108f0e3ba940d3c3ca024368d863c383b658a96593c3e1162804eeb4d296863ba80e23c38c0a2808fbe4944f0f4368d8658a4eeb4368d863ba887e3c38c0a58acd561b94f0f7f28a013bad0da3b7c27a28289723b7962a3338cc20b78f0e8864edf3b78eea2d28d8a7d350df0ea9fb5436d68e280899243790da690587b22d98553b5c99284088aa2d9a0562838ed55a0c8a2615562f1d499253bcc1ae22187ca0aa8ef21f54d872808d86596985a3fc8a022848d86596985a3cf8ff783c89268fd4ff35af8c093cfca027d68c0a2954d875038a0258ba1524d28d2e361968e280962e83b8ee23fc8a126bd9666194966a5a0960a22181b23cf99993fcca023fd8ff234a562f280962e1db8cf22848d225a283be8728a5624999a95a2ccf22848d22265a27958bc76e1648101581d6061df8ef5361d62e5a447e336187e158bd88228055670c68fd553ac3ee867411b0469689537dd0611e9cd13edcc9e2d38ce5304c2ae3ed4a1b53a85dd280ca025a2411b046a25d280c11a893a25d239c72e1e247c728589863198cdd046e1368ca88d60468c0a5968e9616395667e6962e582842273e863e4d2411b84d965a3a5962e84d965a531968a8ca960a0468c46537859687885761b68a02256940e8d1831a59c8e0a3838b4a39f88e6237826e1e89252223968e59a89c28849565046d40e437a13659685761b6968a8caa1e2582a3b60c696723838e7e256a34621f82b234688be286968e4368c8a2708ebe3c795667ce9f421f18c1261e811a7ef63b753194dd84dd68a357968e31a8de65a2a1d684d6347281831a81ba16d8cae2ba5a1620718da2058aeccf269262070aba0970a6a0968526143019a141871cbf22ec607b31fa079870e336903603b8ea9a79242c90a28f60131e0a0122f6587b61e96817f5e18a8408a0e30256070c689625814e830aba2b937ace8237aa1497e6c44a63a8cae7ce438f0e4838e25389fa80e5f83011804e0cea23d788c89e8815e0b311a091743de0a1e04ef72828ef573ddfe68719f59666c0e266687d5728c782817a23961ed66a220968961dc8a25a050f3249a1c93e9c0ae1fd80f23dae17e2d141bb15180b67e681ba36e8e3d2edc86e303400b870800a2eda45d3b3cb0611b80b61519ca1114c48a166400b114800a13f8bb613a89b67539d362be9fba5a7845a128848a6919d5673f8b0602ca3ce75487fa43c8f563d98aaa365843617e9d321729cb2393c2da01780f536fcb022cf8f562aa854a3dc4d7f2c3884a0708bee3cb8dbd314c66e171445300284fe8708bb613aa45e26d8096114845a12784a21229a467559cfe31485467f19c49314cb061fd8ac27888f71114cbb6870a45e26d809600284fe13aa3b664e9d561149cb274d9d6213a8cca314807b01e8d7d114c4fe64e9d6213a80961068a7a8ed9d561729d3674c8452314c7e61fda3be691445330e8cca13f84526918c522d1846e8dc9cfd314cc3a3328ac23d68f6a)) (q (ReplayFast.packedGroup 6 0x444d0721fc8eca3c0a3d535fc56204d8d7d442dbfe77b850e7c5426709982a1441c32e5a94c07301a1d543fd68205a50ef1fd9af1314c65e1b285f231448630508222218a459430caae2c08f928188b3d42ec5568eb50a3016a351361c14e3614d07341a1c539dc96239d509b32ca40541ccac28f64adb3268ad9352c1ae35247af2b487ad0ccc4760cc4bf7258a42920ec83a2fd5053284908d3f8c79e3f8504b14b94d114ec53a8f14baf0568bad408d5e605a501b4718169404cd6e2a19639400cd0a84440171e380153f8e2b605a47af01f87ad3b7cc9e2c69dc132eca861154c73281967d310c6c27af4bab020a13128cc2da03d4a1f02fa32d102c75a04687690e3ddce3309dd50c5ddce11c9d8d078c8f6253a0a505ac1e20e3961e05a919645787363b741e30e38a1207881f3598915d078c1f20d5961e0e3816a461804600e81e241c89668b987a25998baa0c581ae6c0915e45e8a3261687fe412431725987a228783162849012616a0ba52f8fe231192c681290010e3d61e07c8356461876e0e39072102885a21f89661e8884e4064bab05b9019216ca1220dca5681389960ef440b05a962a0e388b68138926284961e33f9f3a3068d210e3d72205a42e72499f3907cc38e45181f220d885a428816a2ea916a3eb907a414865217a91b209e802a01382a225e912e42e8c8a0ab82e63118dde831a10e3ad91121bb860e181a446108859e1024bab05a81f220d885a41490a217a907a46c827a3eb912e19182ae0cb8cfe1cc86a616794c64708c8625e82e6377a10e1818722444485b21690a12a3c94e83548374288a3605a8cbe0af8a8e2ea8c42265883632e4c432ea90a22a397aa07c816a63691692ead0a22a382be011803a1d38c42079a03d2a3d0a207c838e45389960e8965e0e3915605a8a8e35591392a3ca3626583a232f8baa276a34107cc1f242848f323b85d623c45eb28594ed0e9e45289041f305a8d5e457816a35494c646a416b05a838e07c85ea42641f30e98a1207c4a33590888645e41f307c915e46983a631c918e41c83a64699f9207c96420e9a342587904a853a05107cd1a60e9a29e07c4a1f28a879e2328a1258541f307c91250d8c31a0d8498f1e88967284a15d213c6c221341f30e991a60e381f28f990fd07cc03a2a38456011816a07c86f21db91862a7804e06d85ea17187567209c6e17e9c8917ac3a68f991a50e9c3a6465416b0e9919605a91a60e3918617a89660e391aa7b09145259c3a24129072264936e4498c72430918e0ab86363248a1e22f89628528dde3c687ca44f885b28494ed17ae02e469416b17a885a457838e451804600e81e605a485b0e9916a16083a641e838e45387325ea85ea408802a01190ee062816e216a03e25383a640891a6461a05645f888628c485b17a804600e81e517ad1a60e985ea0ea919517ae02e46543a7469898e17a838e45183a67b091a90e9c38e45191862a58a8e34b8d5a4578c0e4428be20e987328119d66442872244945eb26391a60e3918617a960e5ab9146428885a25996ca5a3485b17aa0b6460885a44156af0e3914642885ea45e896658391862a58a8e5a38d2e303568f46a8c9a34296ad263d1a65a3803a01181e24068a3a0e391861e5879a5b488ba2668b6620b80da26387966a0888a463a23a3d38dd208456d322290a206b9c4e4518a3a0f2a03646a96cb21691095a3d1a6011803a587832e5a38732079839624aa1a15a3d15e469968e35691a95a3dec2587c38e451485b06d8be21ca8902216498f06b898d547c1b6907482709e924d05ac32e05a438f61d88260e3919528cd022414802a00e812222e917e0389a110e3c38e547866e41c904a3b78a3253185763a58cf21b69f82285961e8e88e0e8319126856918d587d4c64284f3731f97910e3c38e165951d0e3c826465951e461901a0e38f361b685763b74f37222896a41c8a0628f8f367eb90a13b7cd5246a438f406951e0e7838e3b7951e0e7866e4618a960118a8e00e811a1ce81b211584e60798c0e70f9c421529c553b7d68e547438f011803a0e34bab2ea8742623438f1d081e60e34827547985a2094bab81a96d1209d51e4d2904a2098baa547918641c90a245e901a0eb80e22219fe63b7918d2eaca2a19b835652f961e33c904a41c91aa2ea918d424d4161e8498f06c9091209c79600a879a00e898e5b288aa20958db35591c161de24e46956d30af8cb9547d15e893973641c974a28a866e1e58a1233c96d27e0904a3b8a442547574b5d291a55d3cbd61e8574b35591a95cde24e469915e5c8cd5e465571b1089c65209c11e209571722d83aa7e756d328c8a1233ca1527e056cb1e5879a26388aa89d56bf06c82115abe2ca44256a31e8963758d9a9d5a3c04600e839e0af81e60e4567f81ba21d59ac596457565327e8d15590d15e0ee9019587ca127e043130e68311586dc461e8551f44982ae18d802a013804600ea0966ad50c322a951d17ac8b2547440b) (ReplayFast.packedGroup 6 0x20b8cca1208221107d976057986263c805e0009922231893624682da0c2841e116848a128995666580b22c18ab233287aa6639fea1f9a43d107c15e61882da00099222319fba66388da4ca83d711a848265594b6665415f00099222318932246849e65d85a663c841e05780ba0009922022849e08a811e16998d245e998663c83e2587989a65d89ee27a893224d997e1aa833e0f585ce65c862617d867250f43d700083d664845a7000992205780ba127822a62b98fd057c00264889ea273815e17585a6657969d169c002648815e17583d727a89ce14c8d25057d8d665d8002648808a0f889ee27988ca234893224d98f216984ea14b8532626815e65f813601a833e01480aa02f99560f5865a173862a65c85fa098905e35e8da2060465b27a89ce34945a763c9976000992212788c624c891a107d69e1299fba29e8af6665998e66b8ce22368cca57b846e8dc995505cc13605c43f3273891a89e400365d800265583e623388ca10799a62c78a1e61883f22e38aa62b58ae62ba999666b998e3328a6d0fcc65a1db8002655841e6698a1e6188476018997e0fc88920fd8e263a391261b58496169a3a51b5c3f2000995610799a628798620188476196997e22483f64498e2635d8ea23a3876e23388d266586d666387a666b8cca8d28c5265c47a723199351b5c002655841e6698a1e618806211d997e22483f638a8d963b4999e1fda23641c989a664886263580ae1b5465b65f877e000995610799a628798622c783e623388ca24b8932246865a2e38aa62b58ae62ba999666b8ce2663882e33287f65f846d75979145196c9ea2738d21169c5f219682d60b6960d107cbde65f800265589ea279892e24c891a169841e21e933a665847a34f8ce61df8cce57e858e603441f169841e2f7800265589ea24c891a34f86d68dc8b1a6658ce611e8cce57e46d765f877e2f789ea24c8d3e24b89ce2469862018847650295c257a999e1658c2e30a923e6648a4a20c888622295c9107c002655845a12484966189996018841d169c5a61b5997e00099561df87a624f8b1a125a372618847655c8be256c493f24c891a6658ce633397fe5c347a72f789e624b966221e46d734c99861e198fd169cd32661441f2ae82f78e28b023a142231fd95cd024c4928da4003000845e23185a638a8d960248ad22b18ace2ae998e66799ae665893e43e989a618806e02c967e03c80ee1f982da1a198f1024c45e1698e2a3658a5e663807e0bd989a02485fa65c83ee107961e61880b2088814200098fe0de9a35107c2f6626841e1b5823663f46d763f841e1698a5e663807e000809217e997223385f223485c665f866e3898ea21e186d653b441f11785a6297998e01f98d668b99a602d82f66268e2a3659862107820230899911b5c4ea585441f11787a659080ed024c09265f422307d822203c87f266440930bd989a1698a5e663807e3898e8e3868aaa117877e19682d602498f263d82da618961e63580b668b96766698c1e66542f763f96820fc82f623485ee02188c657942f70fc845e5a0997e14182f665c85d263c833e1df86d50bdc41e27b89ea23188d224c8936167862a1ab968e63c80860a882f663f568f234826e30f56831698a5e6638e2a36a800263f986259f807e65f850645e817a635512714f87a1297ce2a3658a5e626968223191265a39862204a00d5a3c06e000845e23188d202c967e1e980ee63c82d60a8567f07e967d5a0c002117808e028986263c82da428967f635966345e98fd449ca5e626806e1179992449808e028986263c80b208187a5449d9926268e2e3ca8e2a36588c644999962c18b3e1f987b5449c8c643ea3de61887e602c9125297ce2e3ca8e2a365845e231809a297999643ea3de61887e601880b203d965f28c96430b5960f02498f1297c8c60268b062cf8b3a1f98cca87d99ad169c5a611788c6583400311788c60008e363878a5e583cad22b1998e667893e6269e0e141997d297c00238d8e1e169df6a015806201d986263c960e63f400366185fe11788c61698dee386800259d84366658a5e7da807e018998e43e9861000c45e231800202c9f6a8e298622b4999643e998d169d97e66185fe24c8936107862e11789ee27a88ce23486aa171997219c85a21698012902561f02088ca234814280856171df86c953bc59a12a94ee665560f23188d2579c2f60a854ef2ae8b06117a38a3a1ce2e3ca8e85224c50a13b999d024c8c623480911e9c46201882da8e79f691a8c7a61a88891444c2024444d7f07f8d7d534cb0e8c294bf8608bed4dbde1e36351c721291b38c28e3e36e81c1465d98212b51872c0806211f87fa8989f31105c416177518300e8046077517b0de878608ba24a45e88a20f24d3b2518d3a21a517f274886945ec37a1e1822e4554ebb1fc8eb9455c85a0f2514701883f68e580f544fc75667987610a3cb86152a2fa0a384c11a5c69a1a5512f016912708180f135fc0b635f4a1f1248a1d))) (q (q (ReplayFast.packedGroup 6 0x1f2954a5b497ea1f585964b147d71f2954a5b497ea15d86da059982e463918a1f59832875925e2b68bde3158c0635247d71f2954a5b497ea5c983223a5977e15d86da59c8e0e39f89c216395d51f2c16660b87d660c94c61f247d71f594c65fa47d7059982e560977e28f948d1f2cd5e5fa436b2a388f5059d18e46281668fc9831059c7ca552836a5fa85964b19666604970e4ee816660888861ff41675b298365c393ba1f2954a0da97ea16592c65999812038948e059977e0aa918e46288a2813892281987d6383a0c662f95d62158c5a2a98b522ffa0e51f5c31a9089725059c16662547cb5b298363219832264a42e5fa8f465df8c925c393ba0ab863643792c652398562889666228981260889761f587ca3778de23c68df671189ba26a8c425a14c875b298363218d565fa4c87599981283b92c65b298363218a120eba0d27f2908e5ed887e60887ca5c9a4162f881b283f570f854985a55297225fa56cb462918e34a48670cb8a362194a3f28e96ca60c97ce5ed86de28f970d5f3d82e5c397227b0954928fd82e3579832281918e462a1e24ee863625b890a8bf9c4660498225a18882911a05e28f57230da982e5b4970f35698355b4c36a60b96d235798315b4d6d24ee918e462a01d240d18e462a1d68bf890a2f79822604972606d888224056d30da982e463918a357983224298120da982e35798320aaa1d68bf8bde608972606d8882240a2950dac36a5b4983226483561db9f350dad6d260ca42652392c60c6970e60d87023d1977e0ac985659988a260498220da8be25c9570f5b49832463918a2c456d3463918a3558d2a60d4d4b35298215b2cd5e60b56af4da87a13d1cd568a798310e8c3a23d1a1095a9d6a65ab9de61449b855abc50a1439bf55a9dc2a77e85067c248f31199a75185c61618687e1048dff223c40370098036268899a048568f2ffa2255a0c466786567f6cd9cce1409cbd598e01a346565f794854672156432b987a1585d6168d8524b4928d5e3569759492d75635597512b9cae6798924a13c9dd1243c1d622988723ea89f6243561f35497f156fe1fe56f56173578d5657d533f4cf9cad583c01a00b819957bc0b22c1a1b91abccfe1ab4fa70198fa54dbc79e4db407b3308079567c6be56755eb1e6879e21a8169579d4324f781b652744e31388d21573d962545952a1c39561303cba630355c333fa2d156cc86a565c9ca2eb886d491d246106558f60c8d5260d55333549531544d446544978231c9381562cf8e8b48d2155ac07e2b49a2d4dbc79a4db8169542e2024bf54ef009804a0a898f54c8d32264794fe1c59561537d7ce5198bf64e854b335497c1502c6be53350d731a90d54fbc9f269a81154f8d33635493314dbc8a621b532b2688fb6806a2a686a532364795294c6c00a749506318f90614bac1d664641470208baa05151471359886055838523fca1623f51270b1830a2498625441cd5250c50733549461417cd524f84fcb75e9d6e1fb9d753d0cf425379cf93d0cf4274f845e73a4f43119846e7364ed374d9a461209d5531cc2aa25b8c713b0cd964284b732dc9e160e44dc30cb86a9369cda655a956e1c39585369cda61c587065664da7562872256942878d5828655a42c30b09f7d2b3c16e86d490b81d8acd0d6cdc23739ae23d0890a0d64da37e2878135dcec23104cbb542951a1b7952d0cdc4de2eb935a0cd89fd314c7364d64b8f2e38c5276a85026df4c5314384f66ed4b8f7039df213c9e8d2bad3ee193944d2b9d24a140850e7684ad77998cc27974acf2668c9a3f24ab35b89a266aa4a6f1d39105297c14e0794a3328c93224c6933128cca32563864656f4a3318d931a565493f2ae847e7cc493b2e1854a130493313c84fa64c492f11c854a23348d35f69816356981d233c05a6784383087a265030c0c20e048936af9a8e19f9aa5218cc463f545a71699a7920cc79a05a901a4608c0221e47ab00c80220c199c20bf47a700881251c9ca063e646d716187a10dec37a72145a71699e35196c8ae0ef462b151855678f45f73a48ead169c47e7644437268a0e1101cac61018bc1107c02e32e43d724c89361894287561872652c4223231892e246893a1ec808e20c4173123a371057c4121e840030009922088853227a89ce349997605798620009922088852e626805a65f84ea24d891a17598f20c2833e0b692ea173846a120997265599960a1933a37698d636981fa05c42230579862000992224d891a08885d663c841e64e997e626833e65d830a0b683d64b9441f0579862000992208885d663c805e116848a128995665d999602c8b06107998e1fd8a323638aaa10d85fa1739971107c0b2000992217598f201788c67fa87e61738a324db9971088c15e000992223199ae1078222116848a128995665d99962ac8cca7f899962c1986202c8002648998e1fd8b423d58aaa10d85fa1729971088c002648809e66b986224b89322469fba106998e65d8ae26658ce2) (ReplayFast.packedGroup 6 0x2884860a6868f7fd826e2618a06869868e8278dfa83187024f1896e49347033198a162619132337468f3198a162619152337448733f832e6688a36285832e2319ff66a080a23198986121a1ea88386c6810a0c22d58aa51a2c0d67fb816510dd72a5e08422576431321b81690a9c63619295910a6c3120e6843628d876e1d689e265e81c67409132446842243240d70a68cd689380d61db82a63c3885a22881ea1a287622dc92ce1c095525cb98265cf8be23089c9d1a2ccd61db829a0a98f0e21685ab2848e450a9e24e4f0829a893856e554429b33582a62dca15289393c2893958e89397be46691a20a642a7335a1520a98cd689389661e88b624f08cd62598e8209e834237e8f1290c8bf50a9e0ee335429b27186ea33b831e1ae829a37c8e921a38b8a3f5868a30e8dfa3c48fc228289622388aca2888c4a2008f963238dee34d85aa2c282a63804e4733f8de730b8d21352c6f61ba976131ec9da833483b227883a35243b30ec85dd132c4ce1328aa60148cb68cc441731e84151c0c6fe1c09501335cb72356a24e60e434b09e8349309c99e4224b73035a24e6104b5b8748c326154b4733f8c6a877a1d28588b5a3798d1a2768bca30999a257aa0c115bc27a15b49e327897661b896dd278c6ee1b796f5214c6f61ba975d209c50e6d447cb35692c91dddb5205b85db15f87a103ecb4685f80f904bc27a5a48eda0d0812e37e45c324a894e335412f831812e5e2456f58187760d2c31a282834a37ea0c6258937e1dea18d121ccfe17042e30b8820690d43b382285d90e8c9527f79d2d0a0ce821f287a104bc96220940d704b876e0a082c632c98ca035899653283a221589e20ec91560e4ccf234f8a128918c167cf40d70a08cb242380d633c9f3a7f38bde121983a2149f4260940d742392ce0a08cf204b82c632c98ca1d2908e0359f3a3508bde1b697be0c784864069f422fc8bfa76797921e8972e12d856e06d9825035c2c632c98ca1d493860e683922dc81d605a80d50a0c28233c8a12348812e2658c2e813456b33c93690a0d08e1db828215a86821d58cf220c919e89b46830a58cf220c99d62f58c5a274918a81c8f1915ad08e5e187a21b0908e0a08a0a121831a2f68e0a6b88df63ab8c425cba1ee57785924b3448742395510a5cc5e6134283423856a13a868239885862f597923168c46317857e7e682821ae97bd0a0d08e0a5895a282972e5ef831e80a82824b3919e5e191a6577a07218c842287b9e3e7288da278e8eb62df820639184061214e631d3a15632ed5821bed0f27dd4683423983915ad08e28287a21b0983a87082961be8cba0c7972e12d8b620d391223688df221f8e623a486824b3888a223981a60997861f38c0217e8876068856932ed08e5ef46fb04b908e5ef901a5cb919e0af839a8fa8a3d0a5d48e5d886ee5bc410f0a5810d04bd08e1be90564168cba32c812e33c8a12215a0ea8914213912962608446fb32e908e42b90f684786da1be8ef655446fb04b908e23586ba824952e31186fa80c94dd43de17a32e46fb91386fa5bc50af3b88cbb5a1812e55d951a42390f632e94ba3bd90ad546d57604b908e575951a5b686fa3828b4a8248c462fd55d718da4327d4557742395765e1958f0ab86365635577219812d52ed08e1ae976218d93bb7829f5104bd08e4f093ba42396d204b50af546957654b412f423883204b951a8b3960504bd08e04b86367d490ae311a3ea34653bb423876e52e93ba4f054bb32c87520b48d4227e986652e83954eed08e59c876e4ee95d55b4ccb281f86da58195515b2d7921e8568742393c159cc6365e155d7423978642382ae563e0965ef5583342a26d552c2d25e954bb08b83cd523c6e21b796d94eec36a0f3918f08b918d4e1ccb21d494b94d0dcb275388da758531b1d394e5497c9d22ec518f835874e253a03d1acc74e0cb86b1462cf3e6685003400938520cc79e20c50f33008169423cc6a379a1d5400c6324cb45e70a885e53fce0b6300816a3428c9a31aa16231689da66890013d3c4226e74f471fe95ed3c6df3a84184ce341443b22981d67e14213038888608441cf28490f276b411306ca449035c39a630892287981120b18e067d88292071843a014861207380d50d3c31e1ae834d0e9c74e0e94e831b087a1196c65a83d486733f8a122194de32688c6a5baa1d263d8de68518c2657a435b64481aa0d64ddf0e7a31d352da6a7674c87006a439301c51a0654b5327489f23474adb3a0a2523044acf19093412a3c34285a821517dc5f66394a3f19b87a245184b64c649bb0c78ff126ac5821e8490388ca42123dc87a05a47ff8a887891bec2aa1bea21d1f5c93680f47cb05b83410c8cf4e3748acd059c322059982e893958d0c8c7ca55296d25fa83221cd97b50c8c7ca55296d25fa832252386be16096850c8c7ca55283225b497ea3a5977e15d86da59c816660b87d624098311f5c7d64ee87ca55296d25fa8e965df8166191a2a274d47d7)) (q (ReplayFast.packedGroup 6 0x5c6d60d281ce04897821e8812215f898a5e4972a04880161ae97b9005c1221bb80d618e87823ab8eb23ada10e37d8b4a3cc92ca035863a1bb8c8a04b8c4616a81220e4834e827843646495da059890609d80150e4c1225ee40172828c8a43188de3348ab6005436b7678d190d2c32e1c0820d0add79644a834104bc42604b42174638369073c1220358d5e4ef412f0ad860d048c0d63558122085816615b834a04b85863a08a1204b876e085a0fa0d5a1ca24981ce215839208341cf035876e0858a1204ba0fa0d581ce185a1924e943932848cf24069f3a2fe8bf24118391185c1ce4e3434b0358d56284812e83e89663a0834a22ba0be3118616083a17a406903a34a46170d281220358216284812e83e8166282895e22f8a26322863a2f682b23828e0e2d28f323c788de33487ea4ec434b04882160d2816504bc0d6355812d16aca0a0594283228885904bc12e0a085aa33c861667982160d5876e3088859185c2160d5876e04892c65999e4e76b8c824b080d625788be28992824ae8bda0ac96b116ad2d20a0c28208382160d5876e2168cf230899e50a0c2160d5876e216887e0a087a23a0884e15a88a25de456b035863a1a2428315a820d085c2120858a121db88b683ba04e249828219b820e33c901a7ce9dae2fe8bf2215909e0e4dd9e1888d150a0c21622da04e249a0ee083901a7ce8bfa2fc952682f909e7674217083812e33c8a1228a82168549f82265a04e0a08cb20b1885663283910a0c216854876e2658cf281387563088d45085c282085831e1ae8122059876e16a42170a082160488166476a2064a0428308581220598cf203591d248486527f393ba49e421704881661db82821ae831e08585ab793816a33c8a123b899e62168bfa2fc8c163458c463f5902e76742170c786ba793966604881662828a1203599d61e8816e26e8dfe37382162038d75085c6de1b896c65b382164d842831db85aa28482826758e8116ade4e05a8cb23b8885a42588560e44283793966633c8a1203599d60a085aa1e086da81f8d462498c2281345ab18e93790a0c7a204881662828eae3ac8eee37d8282310827a26f93664e4939a06ca01504bc12e26585aa813412f04b8cfe284876e3eb8d2230b885904bc76e04b88660a7c3be3fd885904bc29e2598e8204b93c50d0c74e32e429f0488165083c6e60354123262897e28380d61dba10273d97167078a4a21f829e048865231fa16623b9ae65e48ade31d87a23a089fa490859a476826e0d08dfe37382d225f88c628a8a8e08380da06891961858395048c97e2838a4a83ca10231f9852048a0da6b997924d68bd209196410a7c0d60a7880f18e86524e0429f283a1020a78cf28aa8c7e2ac429f1db9cf65c5829e08492d10a7c97e2838a4a83c80d631fa16623b97920a7880e09187a205b9be63309bdd20fd5ea20f4a2f33f9189278c06644446b334286b124fc06224f49c70868ba9089c22636149632828e7523dc09a20348e335780d5028ccbe02848532fe8bf2300816a2a948038758bf22fea2fe05aa0191f1caf6375475f11c8dbd0dfca2e0df458b13a858906ec13e06e46f31559f451a3de1271f85627ae46372128562534421335580d71bc868e03580a261496661d787c62628c7e85996e25e4826e0a7a20e0a0a07a37d8eb25e182121e086364f047c71a39f5a22d80a24b3465b5cf950206c9559085c0e22218215084c6de35297d5035c0d605987c6084898a1a380a21db984231f96e2859829e284a07a196a20d1f1c2120288ee261042131db868e2629cf6262868e83b80a208492cd1d7cf363a042131a39c1e59980a25cb80a260980a22f881b24f0821260641132f881111c0cd0a1d394f632e45f70c785f6911468f1c0868e35680a2610475b61481651c0c0d68ae81651bde3ea30b90211a3c0a260e42a71e6879e23d41637b69e521559c85028c0d605880a21bc898686986f60a98a066a087967fd826e1db9c4687e868e04086c28018d5a1c046f70a99fee3728d5a42c42a726286f61db83c669f98521a382a6658875e74e46f76a0879642987c51bcc0d6059468f3268ff276b468b1bca01117ac16a22995e90a9c2a6400429b8069f5d028c0d602881638288165028c0a203581620a68d5a17a898a05945eb582876e0f385ea1a2a2d644a87c51a2cc6a58297ca46b977e0b488565d18cda2d39c461888a3d17ac76e0f3960a34b85f21bd816617a86ba1d69d4917aca162618c6a4528cdd0b7dc861589ed90a6c5ea058c0d60588166262829a7fb9a821e5868d0a6dfee60f4163035848605940a3437829a03581660288d5a2629a821e5904e1f140a3035829a1a280a23569c4650440a335681667fd9a82028826e3198a1634b876e8b5885269f82a61d6979283687a27ee935a1e08eb23ad8df683183420b781620368b8e30b8cea883468b0a685eb3568689121c5ea121468b035816658284850a6d0de035868a46d983e05988c62618c667fd9a82) (ReplayFast.packedGroup 3 0x17073820e005839a91585920e681220359db67e6843673e40170838016073810e3b881221b080d60e9834e49b92864a6842618e831e17d89b2368434f0d38122035863a5e0434f262834e1b081225b596ee5d186de0c78a0a35d434f1b083920c786e20d343a70488379043c20e00581ce16a874e342954a13a8d42249876e04883a60af810e84c80d6103863a0ad440f1d38d0a3508ca60cb94f613a931a8cd8c1a214840e2b945ab13a876e166442749b86ee4a1437b05b92c90d3c5f626c8d75005c8e20058ee2083434b3b08e2904bdec60de9d35)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,22859012653),(3,5378642594998538279),(5,5602986718149144),(13,17140317757577),(30,8054290549269),(36,61165193),(40,65307165),(48,13145724755594),(50,14315832778760),(53,31490589),(62,2165427133384499209),(63,13766481484425),(64,13217269045277),(65,984109663875323186975876),(66,3500503712831706249),(68,11760318273576465),(69,17279518606498),(70,25954172462),(72,59015709),(74,13766483845257),(75,10934734057486),(81,3104116989732395657),(87,43321900),(88,8385581942861871),(89,108628),(90,105667),(92,30913940105),(94,9432437528205828),(100,26217619597),(101,45162637),(103,98957),(110,1838984329988415503),(113,3501489495608205956),(115,20418148888),(116,14321487258247),(118,14246448278667),(120,17555459489951),(122,27690344591),(123,5174290599591316502),(124,15491461358144),(131,34124366365),(132,33325597),(133,34274623121),(136,16317709918405),(137,13148413566601),(145,28096676493),(153,14592593963652),(154,49099411),(160,15489715747984),(161,8949360045358632),(163,2001149307240846345),(165,66971323),(166,8777019928695458),(167,8987502576218256),(169,62490254),(173,4041817272023040054),(174,17074032578728),(176,27017947271),(183,8383646790606375),(184,352252385969729494486747719697),(185,66968793),(187,31854777994),(189,2003299473230416388),(191,21515020424),(192,16995225774216),(195,7613177734705809),(196,14320815146638),(197,4185192337487710217),(200,6361902446186609169),(201,11016496293518),(204,20081805642249),(205,4511848055746156715),(208,34274624671),(210,10311773026261513),(212,2069392075998737480205),(214,896327230221535683084),(215,19662099985430),(216,19662099986958),(217,19662106279438),(218,16249263850658),(222,7891207849261581),(223,2309813579994122501775),(224,27686410886),(225,11016497343630),(226,2346201818696603481241),(227,8600951751733284),(228,12794724643869),(229,13078081645710),(232,4439367835573112470),(236,11974940612931669),(245,28369841842),(247,21035958691349),(252,62243539),(253,20072003291652),(254,20079520534565),(255,20075359784997),(256,20079519484420),(257,7504661596676),(258,17480431529006),(261,60122285),(262,15691170269828),(263,31588961931),(266,10347922430381574),(267,10351222040580135),(268,10351220965264902),(270,16383068421777),(273,24471752326),(274,30917873831),(275,30914203270),(276,13217268845200),(277,30917873286),(289,33476146847),(297,31317904009),(302,6767926818665001),(303,10492579215333419),(304,10492233332577802),(305,10492441101620746),(306,153668442904564456800869825455236),(308,11841933744778),(309,25009673866),(310,16105367230119),(311,31452124810),(312,8318655107520138),(313,31455794826),(327,31858448039),(328,44911245),(330,223),(334,31853726349),(346,4474833485341),(347,5849887816217),(348,5444222898795205134),(349,66945726),(354,13284348549661),(360,21035958691346),(361,4185192348230111782),(363,21043475932690),(366,4584398364667838522),(368,33484296343),(369,16655125669522),(374,86572),(377,4402984577314923652),(378,62490257),(384,6556808622396967),(386,19662099985433),(391,25549431974),(392,16661983364258),(394,8385296055686671),(397,3912760448536079),(406,8739901728104975),(416,34274630302),(417,32935873173),(419,4293701089996334127),(421,4006951489216804523),(423,25550480554),(424,1804295154888351748),(427,25145463962),(428,17548612031647),(433,8354875116201114),(435,10492441507945515),(437,74284),(441,34124395073),(444,12885122160547343),(445,66968226),(446,66946750),(452,5444222691562503697),(457,24202294082065),(461,66945723),(463,34288009911),(466,34274635417),(470,95828),(471,2003299475244469769),(473,4582425770739182734),(476,203559),(477,5957172805515793),(488,88108),(489,7048439057683078),(490,3032058983378658960),(491,43508599333),(492,31865278661),(493,28506688132),(494,30654171780),(495,15696547383940),(496,30657317508),(497,16862219157657),(498,15412523467280),(500,4169151857939541654),(501,14525360062094),(504,2272956331818542517910),(511,15419116698776),(512,34290920098),(519,4204719950711295108),(521,5639134906440229),(522,15970888681608),(524,66946718),(525,7931629972569232),(526,8634423258219682),(527,4294759441364491396),(528,31461054090),(532,17556010027170),(533,124599),(534,15489849965712),(535,12806291751487),(536,8626020377965593),(538,16383207118022),(539,14321487285390),(540,16383207117966),(541,16383207115918),(542,16383071587470),(548,3429010235613804040),(550,15973171958408),(563,969752721797568010761),(564,17484864389192),(568,25461277),(569,25953136288),(570,37820973),(572,2995182450250107400),(573,31327619725),(574,11703823653389),(575,32805062804),(576,1173118887321046627345),(578,17556939572386),(579,16383060557457),(580,17555458446986),(581,27686674061),(587,1025688344169342310921),(588,14521833117197),(590,10492576661261834),(591,20080191621641),(592,23123270279),(600,23376048437785),(604,25953124511),(608,11704364718605),(610,109209),(611,59078188),(618,98860),(619,32810025081),(621,16240655538221),(624,10915477798539807),(625,23123008137),(626,32123213455),(632,3912966614556169),(640,7048439703020041),(646,8601029076146338),(647,62738057),(651,61961891),(652,4474338759325807144),(658,30256771280),(659,15491466895520),(660,34284602015),(661,30256767136),(662,30255718560),(663,14179201261190),(666,13689750181400079),(667,34274632863),(669,34156364334),(676,16174089332370),(678,31585291913),(682,199463),(691,2183897761444019738),(693,8600952557039658),(694,2290928621338243601),(698,4473985939682913308),(708,17556945863842),(709,8742729321386152),(721,65369753),(722,213845),(724,125131),(726,127713),(728,17061789063693),(740,208749),(743,4602484099642393762),(744,12674428250394664),(747,53303467),(749,2347050187581398027406),(750,48883881065),(753,7504660548109),(755,8777569684511394),(761,162603),(765,23380213643801),(769,44900493),(770,30646553225),(771,17486885526699),(772,10915890115400217),(777,27835847321),(783,12806293366930),(787,7499696068109),(788,17554924198059),(790,229),(795,65395429),(796,3418389980396057),(798,125083),(801,37821063),(810,16798200715432),(822,65399016),(832,17556937735330),(833,17555203658922),(838,125164),(842,34284602530),(846,8989016565060799),(847,34291182830),(848,34291182782),(849,34291178686),(851,7050432593597062),(858,12806295212199),(859,30914203279),(860,7081983121665035268),(862,7154040715702963204),(863,3912966606691853),(864,7498148007314492438),(866,221977),(869,207625),(871,201485),(873,8949636804935208),(874,207629),(875,199439),(878,207631),(880,17205419660447),(881,20217633197577),(882,65383074),(883,217873),(884,221969),(886,204565),(887,25952075417),(888,65352340),(889,65648849),(890,10948188398957078),(891,199475),(893,213789),(897,11016496292491),(901,4403685647635739148),(903,201509),(904,119525),(908,5316783586016496644),(910,55939732),(914,199467),(915,4758338403678032390),(920,66942623),(921,217903),(922,4241209726855632538),(923,11842745355909),(924,203571),(926,8600948530538508),(927,215863),(929,10316250283536936),(930,203577),(931,204601),(933,66945719),(934,44912293),(935,58531461),(936,204605),(938,208769),(942,7046780912146953),(943,17556680574114),(945,201541),(946,203589),(947,2165429059816541711),(948,15964429121577),(949,65389257),(950,8946743038458381),(951,33480855193),(952,66940575),(953,11839786261130),(954,31725287090),(956,8319554378892450),(961,208721),(962,30251761297),(963,59060881),(967,7588219999861902358),(968,33469329055),(969,199535),(970,208745),(971,208751),(973,109229),(975,120987),(976,15965241819177),(977,970258356408856613380),(978,22454278793),(979,1755436007235075723788),(980,201581),(983,203625),(986,18226795024424),(988,20217631100425),(989,34279888073),(990,187197),(992,12530075127439),(993,16448427742887),(994,10492233063878159),(995,31858448555),(996,25028816327212),(998,24202299085329),(999,1913118077396995599),(1000,8670639898856598),(1001,2165426927223971337),(1002,16383070511758),(1003,49114783),(1004,12885122301066798),(1005,65392344),(1006,1750498381620848652),(1007,59064465),(1009,1792762621681473227908),(1010,4259575142562191433),(1013,4087236378506265),(1016,27968486544),(1028,11842745355919),(1030,66946705),(1032,66953411),(1036,7984500744212),(1037,1750639125022396953),(1042,61164173),(1044,59088544),(1047,8736599026449436),(1048,3428585057336185369),(1052,7894098247971868),(1060,16240926607520),(1062,34273581227),(1064,9291426235685385),(1069,30659676804),(1070,2002345645007969798),(1071,8174203805159465),(1072,3912969836582952),(1075,28494080647),(1076,28494080651),(1077,127719),(1078,1750639675707759628),(1080,8777020206580898),(1081,14818671324571656),(1082,25953136282),(1083,2180467588098120782405),(1086,31328406153),(1087,65389251),(1089,15410240183324),(1090,4295741645883209773),(1095,4258721903255246349),(1097,6697630292060296),(1099,4758656093816885766),(1103,8812474077639838),(1105,6556135951777430),(1116,17488084303969),(1118,50152079),(1119,16384952213190),(1120,26213949583),(1121,2003299476452690441),(1132,524902932689793821971462),(1137,524930602805904386298886),(1168,10464699625485),(1169,8248834239844517),(1170,17488091841070),(1171,9857680237408788),(1172,4584396156768910905),(1173,12804953034917),(1175,8812479994772138),(1210,16383071567505),(1217,27295045803),(1221,31854777999),(1224,8952248679317567),(1226,17142607594649),(1230,61165199),(1231,4602272717717726370),(1232,8598477320792636),(1233,25146769038),(1234,59081361),(1235,3912961640909321),(1236,29712807607),(1237,23380216818196),(1238,31455795371),(1239,17281662946454),(1243,51192462),(1272,4584394510985089048),(1275,8846973406643362),(1282,4087236248484377),(1283,30236780560),(1284,7894104281219645),(1285,16240656597037),(1324,17479743357498),(1325,31317905061),(1327,10387031881980974),(1329,66945695),(1331,4087236386372121),(1333,30657317525),(1334,32126883466),(1336,16383070510219),(1337,34288008379),(1338,125091),(1339,55658136),(1340,11016497345166),(1345,65367705),(1346,8953893367330840),(1348,4041639699943554102),(1351,10071468406488602),(1352,3912969158153743),(1356,4582212388560073758),(1361,8953903055929390),(1369,4087236379032089),(1370,3910212324706831),(1378,29576747179),(1381,8423386415454379),(1383,2069391931958013218845),(1388,7332601490135211),(1391,4584398364663119912),(1392,65886379),(1395,4583551327048089663),(1401,7895476791687183),(1402,62496963),(1403,970258039749507813892),(1407,4403689498477889548),(1408,8950256610099776),(1411,45161095),(1412,33733826186),(1413,8953903049638440),(1414,127532),(1415,17068233376320),(1416,2093088959872381460),(1418,66646593),(1419,34288004767),(1420,4185333083704415268),(1421,16240656586797),(1422,31452124815),(1423,7330053753970733),(1425,12804945900557),(1426,17556679805061),(1427,20493313791503),(1428,32811104411),(1429,65398935),(1431,5991109488565799),(1432,8777157913969826),(1433,115401),(1434,51192384),(1435,33481125529),(1437,10351428197436934),(1438,3525045168381961),(1439,4257389580781640212),(1440,5847829379568165),(1442,66962073),(1443,31058633358),(1445,31328407749),(1446,4602343361617167522),(1447,30646815369),(1448,16240926607500),(1449,8319476780027949),(1450,32805857988),(1451,65651244),(1454,26217630345),(1455,9575657381831176),(1456,13218600484383),(1458,124972),(1466,127724),(1478,2995390189095637518),(1485,58820288),(1486,8988468927568942),(1488,12872058743950),(1490,34156414529),(1491,121388),(1508,125101),(1513,34274635414),(1514,25953123993),(1553,8952244241743956),(1556,109243),(1557,65389264),(1558,59081369),(1559,62223531),(1562,16247770126381),(1566,65389201),(1567,29980456631),(1568,66974433),(1569,25009673871),(1575,19661164658193),(1585,3898583485611839620),(1586,33065617046),(1587,33193800340),(1591,8316592448919611),(1592,21244223109),(1594,32125833383),(1595,10067203499766801),(1597,83604),(1598,109204),(1600,7048441742037636),(1602,13766347526788),(1603,17553048831138),(1605,66967772),(1613,32939018893),(1614,32927468173),(1619,5921439236297348),(1620,29175148210),(1622,8953903055929372),(1625,16311525660298),(1626,3356741605425482884),(1627,53310635),(1630,7825802244214951),(1634,16800081865892),(1640,33603536538),(1645,10317281478887464),(1647,10877042234505),(1652,7894094072544799),(1653,66959533),(1654,4584466533713525914),(1655,8952236575325727),(1657,34291178679),(1671,4294123577359228424),(1674,2143576213353649967630),(1675,2003119425784651268),(1682,128213),(1689,203557),(1690,31058927306),(1702,10351841726713381),(1708,15831162245287),(1720,211743),(1723,19662099986969),(1726,6836922120737924),(1756,20080727443981),(1758,17554119163042),(1762,11565311006345),(1764,5372024636390266407),(1770,34276474018),(1776,11907409932330),(1780,62215823),(1809,127661),(1833,4185333223974271023),(1853,15490521054360),(1859,1173121464878773262),(1873,8174478137776653),(1887,2165429058339360262),(1890,14321487269511),(1895,16867739141282),(1901,4041640382981767737),(1905,32126884011),(1923,20072003291661),(1925,32122162831),(1928,31998186697),(1936,2995324287117447692),(1939,66962127),(1954,8175853869495859),(1963,11497396838026),(1968,34290890399),(1988,16798722586681),(1996,10280714513697284),(1998,66972910),(2000,66972879),(2002,25028545501227),(2004,4087235848452633),(2005,1587239527471389704),(2006,59091664),(2008,22724817541),(2009,16383207117454),(2011,4257496648969688196),(2012,59089097),(2013,66968766),(2014,13838560604808),(2019,22989052548),(2021,23932512403),(2022,34273317031),(2023,30254932128),(2024,20561779513387),(2025,17131724417160),(2026,10281058111080964),(2029,33479278737),(2030,26486067365),(2033,23123008132),(2034,59089056),(2036,12674634408284199),(2038,8142873914863257),(2039,8142874722520726),(2040,55675557),(2041,59091616),(2042,28506688165),(2043,66974421),(2044,52529829),(2045,65383060),(2047,1748489366777371660),(2048,33479309520),(2050,6696042070572087),(2054,8777776389260450),(2057,4494185913276007586),(2058,2092772301059929108),(2062,2996169743513440806),(2063,13081841052814),(2065,25146769567),(2067,59093200),(2069,65400009),(2070,65376951),(2073,31595798214),(2078,66967765),(2080,66974398),(2081,25550483114),(2083,65661153),(2084,66971873),(2086,9893138809500692),(2090,171807),(2091,8989294401258658),(2092,25550480538),(2093,34290916539),(2096,8777913827689634),(2097,215833),(2098,33471153305),(2102,64083676),(2103,7047339143139972),(2107,59063953),(2112,59095241),(2113,8989020060222626),(2115,211767),(2118,29712021170),(2120,15488912020104),(2122,3500503713234621574),(2123,65657045),(2124,11839114910340),(2126,31998186126),(2127,55675524),(2128,43514104329),(2130,9857472864203286),(2132,59063961),(2134,9859950664497689),(2135,57767597),(2139,19661164658202),(2141,61978811),(2142,66942647),(2143,185097),(2144,188199),(2145,10104240880494604),(2146,59085472),(2149,34290919640),(2150,38401764895),(2155,33476936866),(2156,14940098106510),(2159,185145),(2160,34274629791),(2163,3418735867608593),(2164,127720),(2166,29712021162),(2167,65399961),(2168,66974361),(2172,33484788377),(2174,127657),(2177,2995146326817305),(2178,8706511870202504),(2181,32939020485),(2183,19662099986966),(2184,13217241003549),(2186,17551302691985),(2187,16384415342282),(2192,13081841319566),(2195,249),(2196,159513),(2197,31452124813),(2198,31049471626),(2201,14175577119366),(2202,3752846776486359593),(2204,30255718603),(2207,32123213450),(2208,13288005785759),(2210,26478714509),(2211,8988400770710690),(2212,3500820990655270020),(2214,33484292791),(2215,65389239),(2217,17144362927266),(2218,65653461),(2219,3068228997557279244),(2220,6554196609612301),(2222,130773),(2223,2291005065728112996873),(2225,9636994643980),(2228,33737496747),(2229,65383095),(2230,17556679805063),(2231,34290130107),(2232,8316591367289901),(2234,55624285),(2235,32126883471),(2236,17486879217319),(2237,30914203275),(2238,10351839440555529),(2239,66974415),(2240,8953903049628712),(2241,24471752335),(2242,20218434833935),(2243,12674015933009960),(2244,20285678964773),(2245,9293627406424585),(2246,10351222039006729),(2247,25952075935),(2248,10492441772709391),(2249,5299826304730288167),(2253,17548610459295),(2254,31455794831),(2255,10947106513543),(2257,1750498385116020253),(2259,14175577119369),(2262,7892861297381404),(2263,114349),(2265,31316856454),(2267,24471752329),(2268,30914203273),(2269,3717731396601003535),(2270,7891212029933584),(2271,8953903043328016),(2272,34123072028),(2273,34156429340),(2274,20080190573060),(2275,32943213188),(2276,15691170269833),(2278,5280754788997532676),(2281,31320527015),(2282,5851883828957705),(2284,15691170269837),(2286,18224093612548),(2288,16172206606980),(2290,5922471102452356),(2292,62215821),(2296,31316856463),(2299,33479295647),(2302,61165190),(2303,16655125669509),(2304,11016496290955),(2307,34274628767),(2308,49901219),(2310,8705411282995336),(2312,10071464107324433),(2321,11263474170616349),(2325,34273575071),(2328,5992344015088137),(2329,54860333)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27206,get4 s27206 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27206 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x319c446112802e8964b2b2b98b2a1439f161589c95312cd3e8b7a2d1310d4e68b48d4530ed17a0834beb2c29e392f6dde613d9e752e2cb8a1198472698475f7c59f0a77a9e7a6b39e3a2ae875d2eddc5e13d9c712eacaba11f99b624f4ba76a3964e6884b8f6a39ad21559a212e2dde66b2846278d42b70ad9cfd2d3cb8a2d39e3e1509e7d2e2de6a7ba854a78a40ff03f889e8d34b7378d9d9211e9e192d5e30658b9ead2d3c55e1549e052b1cb7e2ef8f922b19de52caddee1589c5d2c2db9a1439d912b9dbfe1589b1514fc53e5a84acb7c08ab3778850e6fc4aa76e681fe71a4a8f4ce8b1a8dc9c966b380ae212820242e462b18a9e3e781855671a462b2a3862a1529c992a3de7e1589c7128fde7213d9de1283cd5a52449fb50c943a356942126fc2fa0bc895126ec9ba3578d5a52b49bb5298d5652a49b350093f235793fd26bd4365088d5e50c48632189959265c3ea2e9966125fd4364419439259d4028d69405257d24a551490713a935923bc3021e848e36be8395237c02e13748c78bb8ba665b8bb522fc08a8f248af11a8a31218c8625254867525946e218cd5e524434f45c91c245a8d5646e41872c3834d05fc17e0018185217c05a03c484f24889262ca9699209c14e7ab481f27489f2348480f48e923e35492351fad20a47d8d5e4814797806a0c21e0cce62488b291ddc7f64304763392800d089dee60899d591d6cb022c39e351d2d88658e9eae0cb8e691c4c7e61ee47033d686ff387a3891bbcb0e52fa2f91bac3fe7bd46e33e38cfe0cd46df1458ba649146c32e986891aec0ae08081c11a2c51a895449b126a3e11a0c0be126823d194da4a7f8461785fa30d08fc08208f881d183e31685f8b3d181caee14c969d17dc51627245b729a8e1a0ff45ab47b92022f8920d167d1ea4b980e24fd456f17f967515ad7725c2842256e43b30ec84cb13286e21bf9469132d41e1ba943910dca12645441749980ea4884413104a37606a81b64aa4413485953a06c94f906bc1ae48081b647b41af06a81ae50b43b350894561c5947d0c7db2a6d588da6d943030029d5909adbd677284f2794420f756882673741cf6f58123772850e7b5410f005816e4a940d777b9bfe13c9e7d005c01604382aa07380d619481220838cf232c87a235086da8879ae23aba445048c26a04880160b5876e04383560f180d6194885e1d59d3909ac016043856e1d6410f04380d60488d5e553410f03581223578d560438ee260f410f0358d5e048826a5ca81ce1e880d63578122083830204386e25d7430300580d619481229118eae3ada10e831978233c8016035897a1948c8a0aba15a4938606059826e1678a168aa8c7e38e88fe83687961ee80264cf426b073a1c2083d62a03541cf2388016073856e08341cf073885609a812203590a63559562084cc5a33c82110addd5e1529d1509ac8e20738fae3b8801604880d635597925f48c4631f86ba0c78fd6059421321499e5073c0d6357801607382120c786ba048826a5e58bd681e9792218816509ac016073a206083cf3605941cf00580d619481223578d560738cf2692816615b97923119f525d782b654541cf0358d56357801619481225f497965e4a15e3118a16040df5205940a30f39cfd005c8e20358d5609a820e1ae80a2073812204080161d285924a6401709a820e1ae80160488302083826a1b080160e4c6821e8410309a820e1ae81ce048810233c874a215914a0e499e5040c26a08386c21ae8016048876e04088321a08c5a1d5914a6de426b048820e1b096b602885864b7420f09a820e32c8cf207382c66798856632839331688510d8de767b8854278d426b09a856a048978109ac0a20058122558921a16480d6048801654594fe18e94c21089f9a78640a3028826a1ae83910c0d14e452876e1d59ba909ac30202881220ec84126748cb20c681220359f3a2f7826a0d89d0e384864e39997ba5ca87121e8857e576441300580a2048876e07d83ca4c8876275243b300581221db81f60f287562179d490c0c0a20058122558812200590aa429876e07d83ca035830233c99e62fe8bf23079d9e26b430354a94fe1b8876e5458756802426b06a81ae5ce40a300581ce04880d61db8cfe02886c209a83020b185b2215874a55891be470975661196b60c6895e282841663b8e0a2d283b210484ca67689da857430300580a21b085da048876e04083021a097550c0c12203583020c698ee3838e7e1a095f627097950c0c68255840a300581221db81f60f281ce0289f622629d360c082c65e995625d581aa712857e84c87750c0c0d618e8016048876e07d83ca073978e5e595165b5895e0c681aa7128cc633381ea80a9d567d0826e12a8301028c122005876e07d83ca03580a210da17a558924a57d99de0c681aa1939d0d10dddb674d40170358d56005442705a81d64db440f0a485b67e5401723880150cac32a0e543a72e180b22c3854a0d3c4328608be9043c6de1bb96ed) (ReplayFast.packedGroup 6 0x2ec9bf207e9c8d2ecc2060809b152e9d17a6914547723854679c4b9f13a8c512e2ddca1439bd52d3deda0619ec52a9c4aa128845a164857e30c8c1e1e881962ac910a2df86363298a0f26180b206189b330e8c81261da621439a0522bcaae2e9485f3338ba91f1df3a351475f3178851061cb7e34c855e06146af02c885d180c46a7b545a7157855a44289ca32942175ba8d1a085858216985ce26188ae21f8602495a1763ba93521b687861cc87c65449cfe74d85fa74c46030858582169898622b8c323088d1a2bd969e1739fba3cf87a21d78e761ab89b61e1861e8b88b4e1808da61208b89261cd1a2bd841a00a8c5e0f887366458cf221492562748bb22e748af1d7821616085a63468af65a785ce3cf87a222b8c1e1b78e761ab89b61e1861e8b88602369848211c9e1922bc5a608585823468af65a785ce7ee87a21d788ae3ba861e495a2e22d386023698c4e11a8b8922bc75e085858216987a2165878626d92561cc8d4273f9d5a6d49d5e7128d7e75445a708585821d787a21698cba15d45a708585821e8875e2fa853e16989ca3298cba320855a219d72e5ca8d525cc45a708585821e8875e2fa910a1698c821578d325cc45a71608cba1e842b7261899a7fa42170ad8d1a16985162bd85d630286de31a836233c9f3a6798926253859a495830a08583c673f9a4622b9d35169cd1a0ad83ea1698aa62fe85a734682b60fa875e26c85861e88bea1698802426886600596fe1089769169c5861e88a0e0058e2230785a6093820d388cbea5bf8b2a08a8ead26cc2b638e8e2233c9f3a7dd8d2267989d23ad801626c8d3a5f9976a5bf92a65fb84222229e313adc3ea34688022194e3b3078b71388c362283801626c8c362d98ec223492a622397ed283d49a283946d26ccc322dc42b71d7853e0ad85863888bfa1e883e23468af62008c5e26c8852005957218a822e26d4e230ad85861e8875e14f83e23468f3e2bd85ce3178c6a5a7841a1ab8e2238e8cf22148d227ce89d2341964938ec95e21884b600585b9388de06794846a6a342b71d7853e0ad8b5f0f88d1a2fe8aa72008fc10adcaa61d7853e0f88d1a2bd85d60ad808a6538c5e2d788527ce9f7645e98cd2d7cc6a0d8c86200597f658797ed0adc75e14f8d1a2bd89ae2a983e22d782b63078c224089b7a0d88d4b45e9cfd0adc2b67dd4b5f1d7853e34689ae2a98b5e3078c2231a886200583626e69a7a78c8206301d2b24ad8d524ab4363301917a35284720d84c0775584726914b5f1d7853e26b8cee2a9c75e14f83e23468af626b862a3078c227298e3a2d78c5e31a846e33388522188aa600592b126bcd1a0f88c0620089ae335c0165bf4c073468c6a2574bfb5ba8d452fcc3ca26d475f1d7851a1b08bf2092824208e859630d868a412814a30d8d1a066809a31a82ba2fe8cd63124bfb3ad8d452fccc061d7c75e64e8d192d7de327b3846e7bf475f2d78e221d78f923078c222fc8bfa3f590225988042009818d3f5d0223468fd6020818e0109d9d3f5c5a63f0c9b23e5c01656b4f935ba875e3078b72351475f067875d388c5820654d6b5c2801650c475f5ba875e2d7c24216190911d7c59a13a8b5e30d8d6a6758d1a28599361d780fe18a89ae0058b7255c4d6b2578d6a3514b5f1668c3257a8f923888b5e6758cf27ce89d22eca10659280420634e237ce8e222c54f93345895d3c6cb1e63a8f1a1134f473b78f37339899a04a4f33287873e8db4f1b00ba17a5364f136a39ace1409a053bddeb66f2850e76f4eef08e80826404ee31179ed53b0e26a7b346036a39a7a6af86026a944f77949ed613d9dc93addcfe69184627374eb378c9e721529f053abceae80e9e193abceae118a3aa7724eaf698845e6ab4d4b6a385426af4b732dc8d4a7b4845e7794e9348b95c603893253a0dac668181fe6884dbf7c59e3a1579ee52e9ccce3b34417280841647347772e99ad10e0c0c60e0475f16987761d79ef67be934e6b0475f16983fe2b48e2e2e48dbe3a09f0a1fd875d3a0cac67d29e7d37ccdf26984e777c28e6b79d85026fd4e473919ef21fe9ac1391c7ee1fc9ac938ed65e7864e2b2878c1e35d4e030168f4537fcaae2ae9de923bc58609088ed37cc4f66a34d4b3528b71375de761549ee136fdace6b48f926b2477777a9dee7799a621dd9ddd35dcd767799a621209dc935dcd7611d847a6b24da355c9586356957d361d11a4438d5a4404d777b4847e6ab49eb7c39e761559c91277c9de27a8f4a8dba37202f81260b1881a1f44d6b16980fe18a4d4b11b84667724d4758595bd2b6cada5e14ae72b99b99350d63a638a3c134dcd6e6388a7a106444b112844629e801a1064d1718a8cef2d382b745e82b533adef6337dbee1409e6d335c9269064c4f7819e3a6e68c4e78b4b8b7949bd67b58c4e7b244cf35a844611284ce8b78a7a8b645a72e285a5334df0e1589c9132ec7860834ca77259b161439c5d323dbee1439ddd320ddda7b98c771439be9)) (q (ReplayFast.packedGroup 6 0x7c59f0252d84ea2a340d303481ba02880fa14f848a04b9e161608586308817f2ec96ea1fa817b00592a5034c1ba02880fa14f812e2879a8e2e08a1e1229e16688986e61c9a0613a8b1e11380ce03498ea16085863078c226b28e822ab8c3a1538bc26af8f7e1868daa6ab895205e817e333807200592b20ad9ac106ec0a203e853e122812e2c7844e00e801a0f9836a10641735a78a7a05c412f04b80a203e853e16187a252d8c36067c2560c0412f028845203e853e122819e06e858215181a20368b5e26b86621209eda79485523b4812e0f246637c389b2375454714f8b5e26b89ea120816106ec19e02880fa14f848a30d81ba02f88be022812605ca36e26782c62028b224d7852a27e41bb11480fa14f858215181ba26b45472e389ad114c0fa1e880a214f819e277854639d848a114844a19888af113801a3168419198c5f21db87a214f9fba33a87f62ab8a7a2bf841a027967e22b8d8e0b6866286f8b35114c0fa028845214f49df0f996ba5a78a7a0daca7e0da419f028933a0a980fa14f8ae22c683e63468ef2045925e76740fb03e8c52065857e03e9e7a065852e77a84ea028819e3078b1e2878c227859f0a1139ace7c09c9602a893e018847e1fe82028e6419f160852e77a84ea67299ce0289f160679f0a30d8b0215e9ace3d28eee23be3728db82c62069fdd15ec47e2ea8cbe35187c613dccb27e6419f30c8a8e7c040ff11e9ed503ec19e02880fe2c780fa0878aa635b40fb23b80fe30880a2287857a277845a122857e1e88bda37c8bb613d8a3e1fe820233380fa3139415277c0fe0288b1e321844d1a3c01647a45a759b8ede11541bb6a385a66b440ff15e8c360928aa615e8c3609280a21a3814203f8b5606e86af35d8bf9169c552169468f15e8c3609280a21a3852e1ab8f4a3bba3728db808227782c6206a35e27ecd222739fdd1abc0a21ab8c861ddc0a2111844e32d9f391abcc8613a86ae1138afe1c487767c39dee2ea847e32f8d451ddc4ea1dd9c92717847e4d3477713a85567699e762ea8cce6f0471335d8da11abc7766b48e5e1a5cb922b1468f15e8c36092859915ec57a1e885860288496321a36519ac242691457b028849613a960e8d9421742d8d21061d27249b8d5249d40a3085858e0619e3a15e9e362ab8216116859215f87a21a38b0a6e6849e1409a7a7869e0633380a21a59c6a2729e3e1d68b3a3d88e8e19a877a3529e291a5c1fa3e99e2e0298afa1c480f9028c2d6028468f08584d315f85920654187085859206143a779c911e6fc430b150917a7b941bb14b84d1061c57a085857e1638bea06e81867c29bfa0c289ca2da87a230e816e50a430b6fe99ca673857e2eb858e1169c960c2849e6b39ed607e8cce30e8fa6158855a7bd9f167b980a62be9dc642d86950c2c57e11683a67b542df3089f01061c21615f81ba2fa857a11682de272963a2de830a12786ae0618b062ab868e02c8b4e45e9d35061c0b27c381867b889b345e9d551abd63a2de9aca6ab8b062ab868f3338b3a3d68f522ee45a72e99abd0c2c9ca1e8845a5a9910a2838dfe2c187a2272910a58e8b7a053845a02e8b8a0798cce2118b3a3d58f262fb85a626c42df06e8bea085858e15f857a11689fa12782de3089dc60c280b22ec8c3a1a38b062ab8a6e3338b3a3d58f662aa8d968c685fe17e8b2a01686ae1fe80ee0b583ce7544b2b6f286926fa4a6f6f58e027b3468f7249ed21569ee275586920f29eb229b934617e928649f8d5a4a3430b6b29a226ab8e822c18aae02d8cce30e8b3a1568f566af8aaa1a4967617e9aa50b7c21615e8bea06e89fa127858e1168b2a0c28cd22c18aae0b78cce2ce8f562aaa31a17e868e1738d190c2c2a60fa8c3a3028d1a0f383ca2bd85d60af830a7e9884e2574b2b6b29a226ab9ad22ab80b6333856275f49fb15f87a211696a62e283a71e88ca602d8dfe2c18cce75f8b3a1698b2a3d58c827718aaa1a4967617e8ef506ecbea085857e1e8858e15e845a14f8e7612781ba79e9ace6fe9ed602c8cce0e99f163089f021fe8f6a44b43a715283a630e8d2e05b89f906ec1ba2fa821615f87a215e8e762c1853e127845a2ab8d8e2ce8f562aa85468c688ae17fa2e245e89b522bcd426f5454768185026a341bb085857e1e8858e2fa8bf20d5857a39d8b0614f849e116854679e9c966b39bfa07e81b9151c2162fa853e127857e1e8857a39d858e1168aae22b80b23639d7e18a8c222ec85461fe830231380f9363ccce8b18d431409e512fac2162a9c57e06548af6b29a8e68888ae6ab457b08584a22a98d4215e87a22fa824273f4d430858aa6128857e1e881962fa4aa70858aa61764b6b3638dbd06fc1fa04d83ce0f282d60d581be4284aa708585920858d422a99bfa16384aa6b38c322da9f02081810e1fa4d430858d421764da77b98d8f45e9d59350caa632ec8ea314c2427564aa72a9821506fc1be36b8d8d313c2d60f34c3b498801647b4c0b6d481fa7124bb3) (ReplayFast.packedGroup 6 0x8b7985d101cb9a1b8436b00782ed0a6c03600b84061498aee2e6829a16492450a6c02e30b95ea00d9bd210186062bb836a2e683ea115858e1a280560b1a0c21e08299115c02e00d8406102c5260f1caee0f1440700b8bd20da80362e683ea30b95ea10187963364407101858e0d844076f48bd61e88b9a0d885961a28b72203a3022b9816e4fe43c72e692450dacc2a00b42f71cb93590adc59603440378938035094db366fb88da70040a33338b6100dc02e00d8596028403700b825200b803630b95ea14c8aee0f8841a006801e0bd836a07782b61d0a28d0adc03600b85322bb841a006801e0bd82b60da81de1818c2e30a9fba20a87a20f1839e33b8416061897e05b9a050f1c0360bd836a00d802e14c8aee106801a00781de8c789721e28cee102436b00b853216642f700b80360ad8c2e18183e218a80561bd81850b1cc0600588610adc53a094c58e028cd160414037028859200d421700089326284037028802e1638c2a30b95ea0ad82c600d82b633b802e028858e085857e1e88c2e0ad82c657a82510b1ccee04142b7028857e00b8c2e08595ea30a858e18a810600d862a1e880a200b82533618bca2f4a0c287c82470f3817d041c95e04186f5085caa6028403732684ae31b8ce600d884d074cebe7ce41bf7799bf613c9e7506eddda79a84f26fa40a30288d1655e417f2609b5104be1da347410744391023579115034cbd606540cf14d821e16640a300b8c2a2dc40572ec8e8100bc05602880d23a6857e164858e1e8802e1b08f862729dc64d180cd00bc0560288492125845a0348e9a00b9dea7c29ed66b39f160188dfe0bd402f02880561258c3615f87a216385920348e9a00b909a0419886209a0461d183ce091966e44296a62e28c823338d32494410702880d2015857e00b909a17c84961e8858e16484921168e9a04b910a5a98b8a2618aae2c08cce2ce8f623a3817e59b810505fc86200592b21998c4e302412f1348055033c3ca083402f015857e03480a21e88592125845a3a6812e115802e25084de44296a62e28b7a2ab8b02033412f03480a2015857e1e884961168e9a2a18afe1a2910a5a98b8a2df8aae033ccce2ce8f5a3d480cd041c3ce08340cf015857e1e880a212580d23a68bba5a9405701580a20348e9a04186c238a8b1e2878f1a8bc9e1630884da6fe844e6b388461609c96762858602a80ce04b89f606f8385041c0a20348e9a0159dea05f81f616585864048e6e3198452725909a0419f0a30d825222c9ace1ee847e0ad9ef5041c0a2034817e1618c662eb901217a859601599ca673809230ca366074802e033960e135825a4d183c60418b6632889a21f8410702880d28d9802e58480322c6845239b83e62dd8216041417f05f858206e417f0159f1602880d23a69dea67299ce16684ea146817e7c28c362c0857a6b3836a02fa3722a68b262c8812e0b482c60e8801e20684e604a89be811412f0f29d59015c0a20348e9a04b85820158e2a2c78f1a351844e00e8995015c12e01580da10180d2133891200b8775133c0da034851a160858605f80a23a686ad101c0d21468582161817e0288e9a13386ad015c0d204b851a160858605f80a20da80562098d6e2a18fae8ce405704b858216180d2146817e13a80a23a680568dc8545015c12e1608586034851a05f836a30d84ea0288e9a2a18b262c8844215982c6007805613993460f29cde7578b7e10142c7049811e20682c64d78d228d789ce1f4456704b858216180d2146817e13a80a23a685476819a626b485461a58e2d151c0d204b851a160858605f80a23a68d766dc436b02880d23a6a3068db844613398726b4986e68880ce65e87121599abe1d983ce2688d76351417f02880d20f9933a0248c328d9a3a6006802e00c891220f817e2ec817a47f417f6b19ad26888e8221285aa00592a904bc0a20348e9a1e88e6e319909a11484da04b81ba30d824a16588b205f96a61ee836a32344db2c7a2f689f445329e8a7e237844d0dac7f623442b73518cbe3e941bb02880d21668c663cf81ba113802e43a84d506ecf3e2a190ea136417f3a6817e0928252261417f3a69f8e61a898602fa372049811e26782c61f4993214398a104bc0d2028901239b87a23a68c328d9802e137961229f812e5838ca64428ab22788216323412f02880d202487a23a6898619a894103ec08a02f88be7f68125034c0d202880fa14f848a06e8582161812e2879e16308817e6b3412f06e858616080d202880fa14f9e7a04b9f0a67299ce1228c360ad9ace2d783031209ed50adc0be22f808a23b812506ec0a203e853e12281ba2c788ad06ec7a203e80a214f848a7ee8cea0349e7a04b9f0a7c58c3606e859609488b208c9ace72587f615596fa005942506ec0a203e853e122844a0349e7a04b8c367c587a27ee8cea7c29bfa16689de1cf9ace1fd81ba72580c635b8d3629e873a106a2e2007855234c81e6227971d06ec55607e926904bc48a3078c32))) (q (q (ReplayFast.packedGroup 6 0x2688267200a195051e22200b410b0468a3a00ba222099810a31697923118c5e05182c667588522749e22059896a28e802e0468a0600596fe5f9888a0c8832d0b1ccbe04682e9051c11a28e802e888826604297923178c463168bd607d896a32f8a060058146675885215f85aa2749f3a2c58f3a2518c362d2887e22e887a06890da0cf935605941470468a3a0998cbe0d8410b28e81e2046802e88882665e48c5e2f58f3e316801604288527ce89264a9901a0c3410b32f866e0af8a3a58082c6051839a381a33e042840e84a432f22281b243643230cf9031099c11a28e802e88880160469c465fc410b0af839a381840e10982fe63d8109051c39a0e2411b53181e20e785821e8829a0cb97aa162858e0468d521a59765046c1e20e785821e897aa165a24e099816e1e2811a163829a0cb82be5d895a210883225eb9f7a051a36e6d14323281888e0c88f990a6ca3a0a6426728e858200b87a218f86be099469719095a5174c4ee6d244876628aee32a432f37781e10a6c63226a41e328e81e20a684860f385d29159c4633c97926928c46059832e1a945d328e9c460d8448716182990cbcbf63c58d8a17442eb28e83610a6c29a87086950a6c1e228e83621a581e21a9896e3c8832e005a1fa33f8486668829a6019706458976e56da1ae0ab82ea26697dd0a6cf2287e80165da97f60ab801656b829a5bf8dea30446a700581e24ea469700581e25968a3a00b86be5e645d3005976a85697f10dacf8e84b41e316381e1099cd524a741e316086960cb87328a0a1c218e87a207885968938cfe61481963b686a61aa81661ab827a61082666cc86561919599099c5d2099836a34646af1ab938e4cd9e424dd41e335485961a587328a0863a078896e89386b25778ada5cb46b348e928a4189271078c1e205ba24e4dc93324e281961c88f4d1a5c7a228e869635494c618c97c11abe24e4f446971e8868b28e802e1afa24e5ef41e389391e1061c1e2061a40d0f9c1f60f944f78cd84f5088c64a08844cb00584c919ac4923bb466711c95ed198c47223344bb00584b918fd2a21af925918ee30611182ce80f46331af802d18ac0165fb461b0058d5e52545eb005949916ad2a61c997d9169ccf244f9f7515ed07a0059169159d77200594490cad8860ca84d514dd53e00593dd147c3ee0fa86b244d44f777191462538c49134cbf605944bb2ba863218e94010bac63e03a8c1289482e90f9c2d6037859d0c9c01652542fb044a0aa54741ef28982b232281ee86641735598cc605c429b5da863e56b4247456801641b42230b584ba18f9775061c9ca89041730aa831a282827a826a149058dfde35b415312e8a31047c5561589a71033c0ce03780e64ed40cf4af80ea47840a38af9331015c0566ee82026c3405707e820671d403748aa13a48c402f00b803601580ce08a84920288bd616640a300d80ce12480568dc8b268db802e1818a1e08a9bd24ce8f320288c2e16081061e8873a27181ba06f80d634c826a3339841041c1ea7ab815221a40cf0478106015802e6f48bd61e881720338162166417300b80360f986f60478362164803600b8c1a30b95ea2f283e62f5811e04180566f4932a06582461e8416308b817d047c106015802e6f480364ce859616385828c187a203484ce04781be35d826a33395dd047e05a59b8d763a4410700d805600b81061228d6e0f986f64358361041c48a14c844a35b8b222bb841a3a7809e0079fba4ce80c6159859630b8d36079882a63e82d23779a6a26989e60e840bf39184d1028e3722c880be8d985a63cd405700d805602f810600b849228786068dc8a9a8dba3660a984f62c98b222f58c2e1e8859a05c8196058851e39b88e6640811e0be882208889be67198a602899b1058c7a206f80d6166826a333817e1e181ba34c975a05895f9015c10600b8bd6065802e00d83e61bd8c2e04183262f58c1a30a87a20a68056203818635d8e9a058432700b8bd604181960a6810600d83e600b8c2e1bd858e01582c50a6c10600b8bd6065a1fa00b8bd600d810630a8c2e159805635d922d05cc3e631b90e28308f45041c0360f9802e164832614e824a08e829a8f48c2a306859615e810605c89ea2e3847e1f18ebe14d457b00b8c2a87445371658d450c9c0360f9802e14d82a607485960d8802e2f2859214d8596161857a1e88c2e30a82a600d83e6372a2a63368ce68158d12343a216246891e0cd963e0c9824e05f432735d8e460c9457b00b82a600d83e6074802e00d8e9a1e88c2a89381060588d4505cc57a77b416327a8162120847a2e38172035857b7178556769456752da1d113dc4f67ce44f371c84f271744cf1339a05151c01626e4537306802d0c4c31241d4527086a34d139de6e72f88da7a044d37bf9ac61fd9eed133da8e13c9a6100dc02e30680350c9d5aa5748d5a572431300591650b2c2ca0c9429b1e6879e0c4403700b80360a683ea0748bd601182ed115dbd20a98b9a0faa106) (ReplayFast.packedGroup 6 0xc784fa7469caa2369d291cfc6727a28482795473b573838a0d6837d1cbc3e22bb841a045801e0088d1e0ce86c61c147274be86324e747234cb820a7fda2ba4f8471b2aa8761109e39a100402b00a8425074c02a074471700a93ed1c4c02a4ca470f00a89091c2c02a6ea462300a86211c1c02a76746fb00a8d291b8c02a2c441c700a81c51acc02a340411700a81151abc02a84146a700aa0ad014c02a014469788b8a591a2c5127749d9a11a9a6d18fc50a18f9aba1179a8518fc4761189e2518bc62e1429a1a11d9be118bd9f66da846a6dd462711b9b69119c47a1199b95187c61e11e9681187dd9211b9dc9182c5821e884fa1419db265184050bac2ea2b245bb7bf851270842eb0ba850a1449b8116cc50a1449b7515fd53600593d915ec52e7ee44d376e85066f1434f083985e05f42eb77d8506709420f06b820d0a9d93e65089fd07cc10a41a41930ba87a1062cc2e14f416b00a83ea8a4404f1419db1011d98a32aa3fe106403b00a8d1a31b8a12264a02500ac16a0628a9e2328aa22a08a1600a834e33c88521be82a620c402b15f858216581920628a1600a804e0118a8200ea17665a858e106853d062c16a06297365318831062c16a062834e13481f24208d5241e41f305a834e165820a07c8cfe15e85822a58046137873237041f316085b21e8416b05a9e4e284905216e81f20eb915d07cc16a22881f23f845bb06297490d3c18a0d3457b05a879e1e685b9062c18a05a88a6615857a59a818915ec76e1828d5a15e460b005818a4069085062c18a18290fe15e460b182818a05aa2fe45d8016421460b0628d5a45745d31fb9add16ecfe24608c2221e457f30b8c1a57a418b160804600a818a2a085ba163841a306858215f45bb160802a011818a2a095ea163841a30b857d16cc632453457f2a58046137853d110dfee082438b26282090dac46e7f4432b5fb8016524429b0059489078d57200593e9065c196262820a3a5832e078a38215f426f09b9b061449c6109bc50a1419b2106bc1ae14285066d841af6d0851273b4197893826e215832e3a585821e88a3a1658c5a06b873a0b4a4120ca858e065829a30a8c2e30695ea1888cb618b862611085b20da838a12145b317381e631e83950daca3a00b93fa0da83d61418b621959da10f5db6e6eb847a6ef436b13e84ee6dd9b8e6df865634c94ad079c5ce1068b520079a6a079429b0b48a363cf8d1a58d839617383d6654816218741af28e8c5a165802e16087a214783c2163829a54287a206581ae0da88fa1448506617925673b436b6ca9b4e0b699f25a79b8a6d084d617441af06587a243490ce53584d607789b623e9b0230a8c2e3069b4e6d581ae6d79b5a7d98cce1fb94850a6c5961608c7e0da8caa06598fa23e85ca8ab426f0cb8e9616087a228e820a0428a0618ca2d60a685961ff86da63ea2b209b94b216a93a10dae2d20da400b0028fc90c8c14e2eb961227f417f260a2ae05f42e30c882e250f435b0d694521c293e516ac31a8619aed162c6465144587482820a4b6457f0829495147d3e641793dd134d08608291c1129cc4631f84d1046d3ca4c4811a4bf44874f3811a4c0427f483820a4b7427309f827235e4427109894a1f78fc5109d4e221e89f6238440f5bb929a06a95290e6cc8a2b3438b35492fd0dfd46a41c94650d6c71a1c393d50c8c2e2506871651442e30b887061c894690b8d41e1c394390b0d5f208294010a6d53254b420b28e838a00b873619b837e0c6a24e0a6816628180160cb820a13a97922f5a15e1b28a2e2748ea63aa839a0b08d5225691aa5e2871e8d1a1ce223982a20e981d0b0cd62240872a87391a6609883a606420b0e2832e1cd837e0c6829a0598a061e8816e0e6835a223888a0828d525e2982a607871e627832238393c639f8c2627095e1082c29a28187a205b837e0c6839a0d6888a223887e06a81f60e281960cb87368938166256810a6109786609981a90882b21f38e120b89ffe37393c209b820a309899e0b080da577844663184226389b090e6c38a1cda24e29d438b26a838a0df831a0a681660428a0628e816e18c94b215d88321b6a1ce45096e65ec835a6439f4221f89d234e438b1a289a90dfc38a1cd810a0df8d52555438b0428a3a16087a218c95250dfc10a89395510d0c0321e943375418c6a8778c966628c9e59594ea1789fa617184a60138bcd0c8c31a25682aa1828c720b8c27a3828e0e37da0c60b8429b0a685960c88d521cd92d10c8e24e0c8432f33f85b21cb987e4d4a0860f58eea1608bca0cd429b0a685964a5432316592cd0c3cc465b241e33788c6a54196ea8779c4687e829232585c6121414718c9619042c10a046801607881461478341051c01604681465fd41e3042811a0059799051c146046801635497f22d181e1051cd2e042811a0788a3a005913644ea0ca16e410b0468a3a051810a01080260f883ea0bacbd61619f6d0a9c16a408837e0a9410b078898a04242c7)) (q (ReplayFast.packedGroup 6 0x10fc14e19c40fb10f80f9137d4ea137411735580162d6949500ec01618889921938fe6284803a3158c623ed8115193d87a188cd560c9432333d8621045c6220458d21088c65a4b5921e06d9271054ca3212e815208893ad0a0c3220a04533274a1b10a0c8a20a089aa1128532248a04d0d0df660d0883d192c64e19292fd160c8c6160898d0c8c8a281390522468922819832221b89f211296ad0c8ca1228a836e0c8898e8ce476321d8872248a2711d2c10a4fc474751e810a602473f0059429061c74e061473b5dc810a510472f4ab810a47d46a31fb80722ad86a11cadcf27389c3a68e89e273946d301883f51b2c6d200586c91c9d7a200594611c8cab61fd866513ac4ea570432313a8321061c4ea06144f713a84f5136c4ea136445313a84511b1c4ea310440713a84050bdc4ea0bd469f13aa39119fc4ea319467313a8749167c4ea3b942ef13a82ed166c4ea491458713a960d160c4ea565454f13a958914cc4ea56c452f13a89c5146c4ea404451713a9315139c4ea87044e313a9fc5137c4ea28644d713aa2d112dc4ea621444b13a8bad106c4ea3e3441713a94b50f9c4ea49543c713a9dc50e2c4ea272437f13aa1310d4c4ea3e0433f13a96390cec4ea7ee433713a93050c7c4ea39b425313a9611079c5321e841df14b87a1066c5161e8412f14687a1046c4ea50440e713a8419037c4ea16640a313a84d501ec4ea066405713a84dd011e402014402316080462bda3b28e485d6008807a01587866d399f20b69b29015c07a039812e00880ce160804631f81662bda3b28e48c6a17385d61e885761a7859603782520288055037d9fe67e99ee19e827a0df40a316087a209480de08286be4a6407b039812e00880ce16080462bda3b28e48c6a17385d601e85761e2869e165811a0e79126028873a1129bda682846a6e7411b16087a21ff8356121811a354872501ec0e600880ce16080462bda3b28e485d60f887a21e189b60bf9b4e67c9b2a1bd8c2a01e84826d740e703385820118af68ec87a2079812e00880ce1e283ae4d285820118c7e173869e284985a0598af6106801e006a3b28e485d61e8a10207780e60c784160cd9bae0b69b2d0cdc4b60cd827a6bf854e6ce43370f991f10c7d9fa67b9a0a67a827a1539429039c0e667f99fa19e9395039c0e61af92f5039d1d24c780e64e4412f00880ce16080462bda3b28e485ce175802e6d49bb26f29bd66cd9a066168a121e183ba0eb82da15d869e6fa867e4e991d24c2a1021ca8a01008c0ce16080462bda3b21e8802200b81e64d285820118c7e173869e284985a0598af68e48c461e8a102490964653388920f9859e03a91f9008c12e16087a203380462bda3b200881e71e189b630b9fc9008c12e28480ce16087a213e8002144804614a8af6106802200785ce1e2869e4d283ae0ce96466378d0e1cb86c627f801e0068c2e30681de21087da21d412f16087a213e80ce0118af68e48c6a17385d604b9a3e68c9a8a1e1833e15d9a921a786720df412f16087a213e80ce0118c7e31a85ce175812e079878615d869e094820a1af816e1659299094c96616580de161a37a09f41e79189ca904bc5821e884fa03380462bda39231a85d604b82fe72a9d120cf92fe4be92e619081964bb412f03385820118c7e17387a21e1869e165812e08286be0d4412f16585820118c6a17387861a785761e884fa1448af68e485d6259837e6378c2a490873e0e791261ce9e45033c5820118af6106801e04b8a1203382ee85d412f3a685820118af6106801e8e485ce17587a200b812e1cd825214482ee3ba87860bf9d426949cb60799d09094c582011812e1cd8e9a14a85ce094878682ca11a3ba89ee101425316080462bda3b28e485d60bf9b4e67c9b2a6d181e711a807904bc58249540cf65984e1028c5821e8838a567896501ec04631f816631a85d6259827a1c84057082959d011c5823468aee106801e04b99667ee809e23f8caa006a39214e83e21e881660c78786893807a275811601183b64d2a10230b8c2a30681e60948336687805603380a1015c5821e883c613e964649080562b586be19591e90f1d5fe0f19b322369be50f1ccc6385433716087a2105942a1af964655b96f24d98656680425316087a209484e65918b6212d9f121059aad011c5823468aee04b802e01e8cf601181960f1407b3468aee160812e1e89fba14e841a027801e65988fe059831e1e185768e4a08e00b8c1a0cd83c6082819630a82e27029b3a7019a0a70487f601e43c716087a20d6d4921af97b90cdc78615d88fe16087a213e83367309cca7319cba34c8cc60d6820a18c97d10d6e24e52b433723f816616087a213e85760cf83367999aa27a49eaa0b68d3252a946a4c081960e783590cdc5762369e866a59e5a7a582da3318d3252b93020cda1d104bc5827ee8d1a2bb841a02788fe14e87a233f81660f1831e1e1812d0f1c5820f18d191d0ded63329f090e2c3c20e289650c7d342) (ReplayFast.packedGroup 6 0x1fc85d1193c50a75b9d0a714956a760441f028841e24145ab6a5850268341bb2ad81b911bd0be11e846d15ac0b238c8dc5099d06609944a713b856a042944210894210eec03a483430f0c997f106ec7f62c184a62d0412b04a81b9084c4820c3872e47d98824aca152084430f0e792b61cb8c7e82442130ee92c609e8a0a402870a1be86da1cb8172485839204385a905cc3ba4a491f640292ae1cb921635492b619392c605c86be0c3864649f8856084430f09e830e588464f4ab8d528ae92b5043c10e51b4623025837d187c8825ec460b68e9a461429a51177de3a79e9c963b39f0916cc6a634186ae34f454f209854e144850a6df454f31d9dd914ac3ca08342b7190873909ac2b609a44ef1d295b9120c39e4ad446f11b848269544df13784ee140851279444ef6eb84fe20644df7989be213e9ed5129cf5a3b1a141119e46623a82427f2444328480ce64543d7005839e48343bb0ee839e4798cf20f591de28480ce34843d70e791e68ae820a47243bb475801647243af02e80510e7c3ae1f2839d0ebc03a0e7d2a60e3c0ce0e389aa5ba8d1a3118c7e4b1839e0eb8a1285d84d6478940a4a743af31f820a4b189aa47792da18c84a64a68f160cb8d8a85692850e7d20a8de84d6482438f262985a0ab8d2e0e342af03396e907bcfda0ab839e40381ee4098dca0828fe907bc1ee40a8d520ab41ef0eb82ae23087923fa8016403844206590263ff896a07b873640143af3fb82ae0428fe90abc2ae403839f0058fe90abcfea0ab8ffe407839e13590250e7c39e6168fde8a6a3ee8b58c463fb95664b1439f26a86be0cb90050abd01e3fa839e40a8a22324985a3f782ae255897681388aa40542af0ab878e23087923608b4a258940d0e7c39e6168fdd0e7cfea0eb902625e839d0ebcfda1b8439f2948fee0c682b228988c21e48c8a3c78e0e85b8ff901ac06a36781760058276410903e35c43972f986c90bdcae213742b71e684fa1f4422313b989104ac12a76a85060bd415b1e98506716412b06e84fa0bd40cf088815a03383ba26a8c2e04a98562d840cf26a8222165837a0ad80ce056802e13e85061e18576306858e30a802201380d676a8d320e5437b0de94910c8c7060c842231e5858e05687863069f7626a82b6033815a30680d61e182f634c879a1db8c2a013879e2c08d623f48f5e0e5839e17c82222988b860f58b390e7c9aa013839e187a36e20e439f0a183ae57d439726a8a3a065802e0e5940604282850e5c61e8db88310bdc1ba6ed84ee6df422334c8d663f48fce3a28f263ec85520f5865d033c15a1198c7a08882f60e78a3626a9bd20e589360338a1610140cf26a858e03382ee43485ed119c2220bd8a3626a8d126f4841a1f584050f0d4ae0429849088c54e088858e033438f8df820a4b2422326a8b9a165815a1639bd230a8c1a1e186c630b844a21c82ee13a83c20fa8712055841a0ad802e088838e3448466141852a333994a182452b64b992a27f446726a84ea11285b21199b763339b85119c9aa13a844a14a832e27f867e11998b916cc52a0cb89fe0a198a9088cb620889b1e6c99b066c49b1a34c847a57e438f1a285b2141838e3318cce77f42f726a8732106415b1f78b9a1888156056859619382b626a858e1e280ce30a854e0bd985e1a4869a19f8f4214aa24e17798522598d12082837a62289fd1f7c58e0ad87de26a40d703584d313484fa13b9b8d20ec04e35d883320c847a13b87d120cc83213e879a12099f520cc7d21209a591f1c7c6755479b1e69bd5209ddf270385067b948231fe87f2706481b7b585026f5480f7479d5213b9ce5189dd8e1419b95187c61e189850613e87d211b9d85189c79a1198625202ded611b9e391ffdd4274d85126d347eb7369d421429d350c0df0a0c09acd1f8dc2613e9e9d19ac66a640808a14f47df008817d13cc4f21e947db2bb809e03947c77519d226d784ee14e9ce90edc3b66ef85127a843b713f84fa70a41cf26a934a23a41bf0ed81cd013c1be01384fa1f147d37689bae1419e511f3dc367c5850678047a76c39b0613b9b151e7c9aa1e78cce06f479f26a87a61e747c713b9b851e9c9aa14184fa58c47832848781166c59a26d45b316c9c323319bdd16cccc239e44d7163802204a84d5048c5b204847a326a853e16588e9135c9aa3ef9fca23a854e062412b13581291e5c58e00845b35a98cce0edc5b26f8850677441235a9a2c6333812104ac58e0ee89aa23a83b628a8a125998022153853e04a87961e6879f3339b8613b9bbd1e6dbae13b9b751e5c9aa182850613e8cce768412b04a88ea35d8e92133454f28489aa28a854e85d83f210144d716383ba26a88ea30a8a120088d2285d84d614f468b7c49ed23309edd013c04e6ef463f09b8ca518bc62e18f86891e0c4ea348472b1ca9ced1ddda3e13b9a391d9c8a28134323347832234647231df802d19cdf96014465b019872115bc46e15b42f70bd89a9193cb9e26a462301589a9)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc0926b381c277a407f0249ace003803677a80f201f812e3869e7a1c69e3a4ce9f0a2c081c32179ed503cc17a01980de30c802e12b88a20e04093024853e00d80ba003806601da265024c03602e800e01980872978077228802d003c03677a9ed6003847a11780637c2933a78e400f00d80626b39ed602e9dea01980867338076003809203c84022b49ef6205808e12a812503cc0626b380361269e3a77a8e1a2aa9a9a08940930039dea0219cce01d80360189ace02e9f020199f0a2ae8b028e28e2638b85ee3768f2a2cf87e61fb9ef60238af21ef8d4e05a88d60b5825e0a2400f77a8086733807663d80360189ace7c0806614f80820eb825e0039f0a2ae8b028e28e2638b85ee3768f2a2cf87e61fba0de7bd82d62bc87be2358289003c17a019800e12a8e1a0378091021c0360189ace02e9dea019808603c9f0a0708e1a05e84aa04980de20586e9070c0f27c280626b3808600d80ba003816a0218036019829212a994d003ce4a2aa80360199e7a05e933a12a9e3a037800d03cc0360189ace7c09dea2cb8aba2c081c238b8f2a2ce8b3e1d080f27c641c377a83fa100806e14b9bf903cc7e61fb86867bd40930fd9de9018c03677a80da018809203c933a78e9ed63ab83f677a80363868aaa03dda9a36940f37c09f0a2ae918502dc68e48940937c0803603c80926fe820602d40ef05e80dd02dd33a78e8066756917a7b9817a1578c39024df0203c80b600d8066053933a78e80b277a8462018a28a7bd8ad21fc9ed6024a3ba03d40b777a80364ce9e3a118806279e853e05080b6152a2fa38f8d962e180b203d80ee22186ed03cddea0189f027c28aba2c0847e1fe87022cf40b77b5809301982da1679ccd01fc93e0ff9f0a23d9ef500dc0367259dea01980b66b3808203c812e79e964e3949a661dc80927c081c278e86826429f0a2049ed62ae9ef611e807e7cc41c33b8a309024c0f2725803604b9e7a5938e5e3cb85562e180b66b3884a1bc9f0a2fb80922c39e3903cccba00d40b700d9c9677a806623a812e79e813e155964e3948e5a6998dba24f9f0a0d183fe7bd88f67c0884a1ae40377259dea14f803630c9dea7c280fe02d9ef67c29dea2ae9bfa01b80f26b381fa02b87f610940f37c28b0277a9bfa01b80f2124817a7b58aba01980de3a19fa903cddea7c29bfa01b9e3a8c28e363908e1e3ca9faa7b59dea7c28aba048836902dddea7c28aba6fe806e7b5847a02d9ace07e80ae07b9cce09d80f21f981c21a19f1909dddea7b5847a6fe806e1bf8d9107bc47a01b82da0d2a389070df0a7b5847a2c08aba1d099b60cc40b777a806602388126429a2e78e40370fa9c966fe81362f780667c081fe21280366b380b67c286a27bd808e7b5847a0aa9e3a12481770d0923102dc0366b380667259bfa7c081fe07b884a0fa806e04d83d22f784aa0249e3a02d85620708db636c8eca35e8d9e0b99ef64b087ae05d834209d808673342e70b990f900ddc967c0884a6fe81fe04d8bde0ef9f0a0f380361f983550f3dc966fe9f0207f80667bd8eba7d992c100ddf020d19c962128bde01982aa78e849600d43bf2ae8b0211f87fa183434711d9ed50c1c0b615891b10aac0b615891c50a7c3467bd427b1809e3909cc5fe7b5406b1759f19019c06609e9ace0aa9ef601a829e7c087f2165a3fa20a97da059c016520406b0a786d6165827a6b382aa7bd9f021fc80660319c9602a878e07d802e0b98f0e28e90ce1619cce6fe8136059889659e8f023bf8a6609c80690aac27a6b3806616481f60aa83067c286d615e821e0929dea7259f02018847e2ae80ae1fe80f23668f2a2cf8afe161844d0d1dff27f8869a3e843070a782aa0268ade0c142ab019829e0aa9f0a2b7a3fa00683070b987c10aac06616482aa72586d60ce851a14f42ab09e9ace7c087fa6fe805a019859207d80ae1b5833a77a853e11f8aba13680f21859f15019de3a019827a6b34067180859201983061f983467bd83be7c287fa0aa43bf0a783570b996950d1c7f20aa406701980620169ef677a857a6fe430707d80b203c8d9a3c1829e7c0802e28e88950b9df5a00b42ab7c0829f22d802d0a5c7e61fd87ba7bd427b0939d59061d4aa4c094ae065858905ec9aa00b934a13588ea6fe8b5a2d8410305e810213988ea0f28296316827a21482e6061427b0f883ea05f418731683ca23a88520749f3a14a8d1a25385d60c1417b5a2810305e81020d5829d040c17a6208016342a17a82384e631183be4c395425439fe6191810105ec0160f3818654d80164ea862a0aa831a05e816e281896e09e83467ff8fba37e8202439427b09e8d0a692816505ec17a1cd91f61b1c01647f46af164823a412833a20a446f1a48a9224141b706d9f550c5c46e42f831623c9a5d0c5c47e0c543af02081420eb46a708e80dd1a6c92688244ff30b9f590e9c3a61f8851213f9bb91a2c6f6346465f2769651174c5d26b69f1e1fd9f25174c5d26b587fa7c845d3) (ReplayFast.packedGroup 6 0x26a88ea02381be89381aa1638081023c0221cd838e09f408b0088736147820a530955e0cb86425454083008873625f8022082975255f832e19096d501ac0ce26a8a1234884ea0338796073853d00fc53e26a867e18b828606b8786153402b2d8837a490810a1919445008c79600b802251689aa0338d1a31f820a45285964a696ee1e888ea0cd83c602884b6007826e10381b25f1887a00a894a1e181d9008c2ae020858e008802e26a86be03385963468f3e02287a223a83360f184b609b803e065812250c920630c81b221c949d00fc2e216580ce26a87a223a80a212d854e007803e1e1876a30f94f201a408b26a802e163802203385961af8d1a31f82c25299436065944e10887a223a8b6210780876da850a6e94083163802215d89aa033859623a8786083407f005810a5fe40771e984f213e8159000c00208584fa0884073005864901bcf7a1b2406b31f82a1019d16e005907d018c06201a843647f801608480663058859018c4d6018406b12080160ee406701984d6120900a0748435019c06212098824ac40631108b5a0e392e1016c4ba1d182b613b40376b49a062df8bc5004c52602e8a5e14f400f6e68502781400700b8006019817a0048482793800d004c02e0018066005803a10d920d003c006019821207a8412725400705e80067c5806a6b38c1e7c280067c58c2201c9c9602e800e78e8b0600d80067c580760189bfa7c09d5a45e9ee601f9dea14f806e7eaa2ee3868e2e19b8aaa37b8f2a7b585fe15b805a0049ef6168808e7ad85be05a407f066849e79e854207840370019f160038c1e00d40730189bfa00180727c540770189bfa0019f1601980de01a9ace127853e0e29c9601cc1fe0b7406b0189bfa0019f1608182dd018c06675680626b388ea0039e3a7b5846a02c80067c586c279e81de77a806a7c28072725917a7b9854217f842a38d8e1e1b4407316d82027bd88f67c0406b11c893e3868aaa29a8f720c29c95018dd5a00380067c58c1e01a9f0a7b58cce018406b1278071018df0a2029ed678e8b0602080067c586c279e806677a8aba177917a0df9ee67b59dea15085fe8c4842d016caba1fb8b3d003c0067c58c2200380067c58a1e6b38b1e7c0820272585da35b400f0019f162879ace0198c227c0820623a9bf9001c00601f800e019848a03b400778e807e01980ee02280866b3806a7c0806200384a27c287fa0169c9618d82aa2988006199405b01a9f020219ace00384a27c287fa7b5808a01f80620249bfa016866224b856a1579e7a17e8075024c07e003808a0219ace1289f0a1969ef602984e1022c0866b3807e01a9f0200382060809bfa7258096138408701f800e019808501fc06a7c08062003806667299ce0249bfa02b807e0819ace756819a03d849e02280ba45e9e7a65381267b59ee62e1813a26782f215484c20588e5278e87728c9407f003807e6b389aa018806612780b501fc0da03c9e3a003819a01f9e7903cc0ae0249bfa01a80620038bde019819a122933a35b9e7a488a3062c985520419ee60b480f21d48be248f40f301a9f027c2800e67386a20a740af0249bfa01a9f02018800e2f78066725813621281fe0c19e3a03e9ace02b90ba03c40fb0f8808a1238175024c1de00340777b99eb61a484b501ac00e019806a06680766b3808712780ed01dc0da003806a066806605e80de01d9ef67fc8806848802d01dc00e01a819a019817a03784a27c29ed63a69e3a0188cce06e406b018800e79e807612784a21229ed66b39f0a78e875a02c854a8be8e3e3908d963ca80867bd8ab61fd8b42393874201a9ccd021c06200380a62be82963939cce1758ba27c640777568062019802e2918a420219ace01d839e645923d021c00e756817a01980de0779bfa04e8b86018808678e8b0e1528f9e24e9c96394917a1dc9ee609c842d021c00e022802e01988aa64240770039d5a05e806603781de6fe99ca673807e07e9e3a725816201d837207a407f018800e077828e04e9bf9018c00e116806601f817a037819a01c9bfa0189c9602181fe7c0845a0198c3200b9f0a22a866a2024087116806605e80de0189c96003819a0249e7901fc00e021807e03cc19a79e407f003845a0189c9601f808626a9ace6fe81fa01980931558c39021c45a01980ed01fc06603b81dd018c0626b3807e4ce827901fc302018c45a003806201cc17a1a981dd018c45a003806667299ce0189bfa003845a019817a037819a79e813a02280ba0499e3a152893a3968daa2029f0a2059ef601c8cd6060406335b80fa8c140372029f09003c06677a8036003807e0189ace02e8092021853d024c45a08f80fe7c2406311f8462018407f75680926b38036003807e14f80f603c812e78e80b20cf8b7a45e9ee615784323908f2e30c8fb27c2412f11284b6053806667299ce7ab835210fa046290802d03dcb0e2c0806103cc07e6fe803677a80f27c2933a78e80f638d8e1e78340f77b5803603d9de9)) (q (ReplayFast.packedGroup 6 0xaf8045014c82a02f8089011c2ca011403300c80de0ce8052092823a090882a022805e01b87f275a406f00c80de014824a0909d71017c032037805208e8242693405300c80de0149a160939b5d014c0526ef8e9a0499ba1014dbf600c833a12c83b61819a160179c2220a8051017c03203782566d74053208808900cc1de0149ba201780326c7822e6d74033077819a6ef81e670a9bf604f80326f3867a0e584c500cc1de0149ba20799c2a6fd819a6ef806e6fd9ab21848a8a2c7844670b803259385c6395866e020405306681de6ef81e670a8b826fd80aa19e9bce1739c322af80526c79fa23e24053077805208a812e68540ab06681de6ef81e670a8b820468f8a6e480fa6c74053057819a0779bbe0799c2a2e083e204d9a1602a811a3e29b921319b1e702813245e80ba65380c201482921ea40ab077819a6ef81e670a8b826fd867a6f385ce70c8abe7d28f6e3928f8a0409b1d01bdc0a19d8141017c0de07780ce6ef81e670a8b826fd83e2018813a6f3867a01b805e70c8e5217586ce13181320699b1e0319eae0578671017ce720f68b826fd806e70c85d66cf82620f785ae17c8a728dba3061119a166c780aa017813e35e41430e584be8c89c2e7859b1d04ec0de0779bf60339bbe0799c2a1739c322af813a70286761b28ea62e49f4904ec0de6ac86122c7a30670b95226c74137037812f07781276f7846a021411b3958ea21b29bf5040dbf619d80fb702917a6d740f71fd8089018c06203d83d607840f71b1812603e810203d839103ec12603e816a05c814602c40fb03e8165042c1020e440fb0058fe648182c618640f707a80164818fe6019870e186406f2af806e2ef40e305980e205240ef024812a32c81ae85e9f3a01a8632035cc5a036408f0198f0a035874e02380ee04e810a04d40ef0238f0a03b812e00b86be1b540ef023810a04a408f03586d61d3801603b808e35780b22668265023cf0a02340ef3c2811a00b40d70358f0a0738709035c0d6357a08202c40d728e80ee1c240d30fc80f502bd4a20058161025c24e3ef407302c8072195814901ec0962ff807a79388a21d98922160409701e82822288096274887208b809627488a21a54097228807a025844a1b5409721a8872248822e293407b01e80d214f88a2025881e284a04e4148d2269a89220908cfa21b814206380261c140970348d1901eca1201e83e203488a234696ae2bd871501ec0fa02b81ca035809601e40d702b80fa03580d2228859208a822e0ce889a293808a24881f2819833d02bc0d6037849e22688a203480d603e8622037849e800808a7fc80be02b8c3507cc0be0e983b61fb87fa16a9ae902bc5f613783b61df8cce02b402300886a5040c022040405b008805907bc022129410f008810d07ac02208441e3008848105cc02205c41530088151076c02215f41d30088535073c0220c441c30088d6906fc02215941bb00885a506bc02209141ab0088361068c02273d419700896c1062c0220f240df00880dd061c0225fd418300897e505ec02254d4177008976905ac0224a4416700892a5058c022600415b0089701053c0225fe414b00893a904ec022515413700897a104bc02251d412b008946d049c02247d412300896fd041c0221d540ff008971103ec8a20348a4a248881e21b40d78408ae2228a00203484a22dd881e69a40d330a802279388a2034889a0229f5a1ec80be30687626f480d608b917a1748a122928836248836e21a89f21aa83b2132979a1af974d035ca5a295892245f40d3034974e1818c1a00888a24149e4e1d89bd245e80d604a826a34c877a5fd40f728a974e2848405034c8a2034821a08d8a5a14c8a5503cc18a58f40ef00881f20c440db1d796c9033c022037819902dc02251780165e740b3008830d02bc0225fc40a35998089019c066024c02209186f9019c02202480661d1802b00a88021a240930248d5e0124093008832901fc02201f947101ac0225e64067005806a52580226209ec2019872501ac01601a9496005808a7b090660b180927fba2fe87e92f250fa2ea1879036021406b01a8325024c7521ac408b0598089023c6b600b408b00897d9021c0223e593f9020cea21b2406b28e806700b86b6586404b008946e042832900fcd1a00f823a092821e090802e505814a1b0825230d8d22285858664da3fa18287ea1ca8476193403f090824a7f2402b0088cf20fb802601283e2019a1e231a9a4a1794023165879626a80ce00888ea14f402301aa24e00880ce1e589aa1cd88ea06f802e00f87325ea854e020863e0e2832e00a858e0218d326e3850a1f3408700897aa06183c2121810a19595f5020c06a00897aa1e589aa03388ea06fa24e068934600a8022068934626a8732153802e85d8a16163863a020855a021403f1e589aa033806a00888ea06fa176285a24e00f863e023858e022403f033806a008879626a88ea00b873605399be0cb858e00f408f01a80ce008a1762858796) (ReplayFast.packedGroup 6 0x59980be00940070038002037800a12780061288c2e13783b63338021003c02a13a8de613a800a000803600a802e3498af600380a68e3400f03784a200e849e0018032009808a144800d00bc03600080de002849e03284ea1289bd2194803d002c00200d802a01084ea0118d2230b80d2002802d011c00223a404323a80f100fc06200c802602281fa68a403b16e9f2d002c2ee05584ea112802a0a9800a14198b6101403700480360228002018888601e829a0604037004887e7dc4033037849e128882900aca1200440277059a12708882a03d401f0448089006c116004c002004961a87e80dd004c1aa00480b20008e62062801a1c88d5e0e4837a23a9b4d006ce620428129004c01200b80b20d68d5e00686be01a401b00b835a3578129004d74e20780b206aa2ba33c801e009802a0058722357943231680da0339f3a67981ba249894632b944a019808e16c806206c819a00485da0219f9a5c64013297801200698c684f8c3220b402b06a802a01281b900ac0d6009c04200983e20fa8191007d74e2079f423008f7632c9f760198105003d0ee7ca400b62c85060a940030028036005801e00a80023579075000c01e00d8016002802a1648086316800e00086f61a2870a2078c5e1b681062149f3a251a22a35781d207081be57980320d9400b00d801e005800900dc00205e8592003808604a803605d803a00ac02a02c403b0c6839a01b40370038036003817500dc0361c7819603f40370ac8592007812a0c680860d78e0e39fa24e02c89c221940331c78e0e3848e7e39989c215c80b22f7a0b5007c07a22d8f0e00081a2164808607da04e5999856255808a53b8032005803a1be9499003c592021800207d800e3c388b601e801e8a7a04e59980b2255808a00c803a1b9403304a81da01c814a060831a01b80ea06d401f003800285e81ba3068435003c0021b5800e85e802e06e885631680ee21480161ad9065003e24e06a400b893a385000c00200283aa023800e0058049003d6ea8e14003164800a021824e08b86d630a8002106840a4d1867e0c5400330a8c1a1b5800a093800616480860ea825608b80020f8833a20a808a007800e2cc802389380b1003c03213e800e71e9e9a2129ea5007d68e4ba89d22e58321000cc2a30686d6002824e00183aa090822e28d859201d84d2000804e03c884a003843a84e8faa0dd808a248894601b87fa0e8811d003c0ce01f86b635680b690380ad002c6d6164800a0078c1a30a8c2e243803600f802208780060218776203800e11f87c5003dc3a73c9cd62128556003403f00d800a05f86d500dc01e30b800a1b585168f4825a0258035007c6d6002820e00f86d5002c5921b5833a007824a14e904a14886ae0028089007e24e01186d601484f6007405326d86d5007c05200786d6164833e0aea18a06a4053007822a01181d608c86d6164833a014882a2a1808a01981f23038c35011c6d6007822a08c85920ce8c2a6f4882a022a24e02180b22cc87c5007c01e30b8606096401f01685921b5801e29f869e09682fe30c89b60f993465d0892a2538ce605487fd007c6d6164801e2bd8599007c05a0f886d616485e200780e62b88082011401f1b5801e01589b5011c2ca0718046017892a25382d2338846e05484dd016c6d6164833a1f685ca02785d603982f629f805201680830b3865e0e1405b0b285d6027833a0f88046017892a5aa82a1014c23208a833e20a81f2022403708a823a30a86d616480360b4a36e02382d200b8052016854607b8625014cc6a17040375d0834d003d42e0058159001c006119802d001c006003853e1e0802d003c09a00340070268006003cc2e03e400700b878200d809a0018cde00384a203781f60018ac230c83a600b8a3a59e400f0018052003803639a847202a84dd014c48a3a680de020819e026841601440830268416030403703180363c4809a02080fb30a8051031c0361338f1202680de12880c100dc03661c986e0318405030cc2e01440830959a4500dda06001850e6988e9a69e802e02084a22b880de1b79ad26ab88b600d8f0e6b1807235f9fb608b9a21020c02e026805202088b60374083001802e681850e6988e9a11680826ab409b00b80fa02680de11680c2040802e0308781040c53e122808213740fb23a809b00b88b67d68592030809a021833a14f8eae0c784521f0409b22d809a090a18a7e787b5030c0fa03087b103ec4fe00b40cf053801652740c7284802d030d66600b40ab00b808302080a902fc4fe1ec40ab018803602185da12b88ea02a80be05b820650a80ba10d8c2e3068aee1158eb102fdbf68b180b23b5808a7fc87f66fb40bb018816e043811652640ab23a80626b29a06333816e04380b20459882526403730a8c32307802e001807a02080aa69e9ad26b18b7e18d9a220218916128803669840ab30a80820188c327d6808617684a22db8d1a022a21623a82ea08187f26fb4083164808501bc73e048405f))) (q (ReplayFast.packedGroup 2 0x4a4007001974d002c5ea061400300580020028181000c0120038002018400f00581f602481860079666003a1520228efa038888637496bd007c0160248186076831a0be80a1003e0ee599801e018400b01e8011001c00223a8002037800a12784a20f8803600380060e986f600480ba) (ReplayFast.packedGroup 1 0x2004801a001843600240030488002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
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
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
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
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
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
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3696:=zb 39 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27206 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z907 u26 26),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1862,(zp true [31,38,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2821 120),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z172,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),Z172,Z172⟩,⟨Z1105,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1105,Z1105⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z360,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z360,Z360⟩,⟨Z1371,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1371,Z1371⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3458,(zp false [17,53,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨Z613,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1582,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1582,Z1582⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3691,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [11,31] [32] 0 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z982,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R Z1939 u102 102),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2942,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [28,37] [16] 1 0 (by decide)) u38 38) u102 102),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1159,(zp true [14,31,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3260 u128 128),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u88 Z393 88),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1422,(zp true [21,28,35] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2476,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2476,Z2476⟩,⟨Z3506,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z692 u16 16),(zp true [11,21,31] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1608,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1608,Z1608⟩,⟨Z2652,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1009,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1009,Z1009⟩,⟨Z2054,(zp false [3,54] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2999,(zp false [6,24,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z272 u38 38),(zp true [35,62] [32] 0 1 (by decide)),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3327,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩,⟨⟨Z477,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z477,Z477⟩,⟨Z1487,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1487,Z1487⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3578,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3578,Z3578⟩⟩,⟨⟨Z767,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z767,Z767⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u38 38) u102 102),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1065,(zp true [14,19,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [5,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R u64 Z3063 64),(zp false [9,20,30] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z323,(zp true [47,62] [32] 0 1 (by decide)),Z323,Z323⟩,⟨(R u90 Z1287 90),(zp true [19,31,62] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3392,(zp false [17,24,30] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1533,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1533,Z1533⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3620,(zp false [24,30,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1782 u102 102),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2757 u38 38) u56 56),(zp false [5,20,53] [] 0 0 (by decide)),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u90 Z926 90),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1876,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1876,Z1876⟩,⟨(R u120 Z2867 120),(zp false [5,30,57] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z184,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z184,Z184⟩,⟨Z1115,(R (R (zp true [14,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1115,Z1115⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z3201 126),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(zp true [7,14,28] [] 0 0 (by decide)),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1397,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [3,5,39] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3464,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R Z617 u92 92),(zp true [11,14,59] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1586,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1586,Z1586⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3710,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [11,47] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z2020,(zp false [3,6] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [28,62] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1163,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1163,Z1163⟩,⟨(R u107 Z2241 107),(zp false [17,54] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3270 64),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u38 38) u102 102),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1432,(zp true [21,28,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R Z2484 u128 128),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3521,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z697 u16 16),(zp true [11,21,41] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1617,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1617,Z1617⟩,⟨(R u120 Z2661 120),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u88 Z1021 88),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z2072 u38 38) u56 56),(zp false [5,17] [40] 1 0 (by decide)),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z296 u102 102),(R (R (zp true [37,47] [16] 0 0 (by decide)) u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 (R u88 Z1246 88) 120),(zp true [19,26,47] [] 0 0 (by decide)),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨bk107.2.1.2.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3352,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z488 90),(zp true [7,28,31] [] 0 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1503,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1503,Z1503⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3589,(zp false [20,30,57] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z775,(zp true [11,28,35] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [26,41,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,18,20] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [21,28] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1088,(zp true [14,21,28] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,18] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3076,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨Z333,(zp true [7,11,28] [] 0 0 (by decide)),Z333,Z333⟩,⟨(R u90 Z1343 90),(zp true [19,35,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3399,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3399,Z3399⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1544 u26 26) u62 62),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3639,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,59,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.1.2,(zp true [28,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [5,24,53] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(zb 63 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [7,47] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z941,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z941,Z941⟩,⟨Z1884,(R (R (zp true [37,38,41] [] 0 0 (by decide)) u38 38) u102 102),Z1884,Z1884⟩,⟨(R u120 (R u88 Z2876 88) 120),(zp false [5,39,51] [] 0 0 (by decide)),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z189,(zp true [26,28] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1127,(zp true [14,28,31] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z383,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z383,Z383⟩,⟨(R Z1408 u92 92),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3491,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,19,31] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1590,(R (R (R (zp true [22,37,38] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1590,Z1590⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3719,(zp false [30,33,51] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z992,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z2032,(zp false [3,20] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u126 Z2983 126),(zp false [6,17,53] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z247,(zp true [31,41] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1167,(zp true [14,47,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk43.2.1.2.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1436 u26 26),(zp true [21,31,47] [] 0 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3536,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1622 u87 87),(zp true [26,28,59] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2669,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [14,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u88 Z1028 88),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u120 Z2083 120),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z300,(R (R (zp true [37,59] [32] 0 0 (by decide)) u38 38) u102 102),Z300,Z300⟩,⟨(R Z1275 u26 26),(zp true [19,28,59] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.2.1.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3375,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,28,62] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1514 u94 94),(zp true [21,38,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.1.1.1.1,(zp false [3,20,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3602,(zp false [20,51,53] [] 0 0 (by decide)),Z3602,Z3602⟩⟩,⟨⟨Z810,(zp true [11,28,59] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1731,(zp true [28,31,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [21,41] [16] 1 0 (by decide)),Z159,Z159⟩,⟨Z1093,(zp true [14,21,41] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2177,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2177,Z2177⟩,⟨(R Z3102 u92 92),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z348,(zp true [7,11,59] [] 0 0 (by decide)),Z348,Z348⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (zp true [19,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk109.2.1.1.1.2,(zp false [51,54] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3433,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,59,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1574,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1574,Z1574⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3654,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1833,(zp true [31,35,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2807,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,21] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z959,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z959,Z959⟩,⟨Z1888,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u38 38) u102 102),Z1888,Z1888⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [5,51,57] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z194,(zp true [26,62] [16] 1 0 (by decide)),Z194,Z194⟩,⟨(R u88 Z1134 88),(zp true [14,28,62] [] 0 0 (by decide)),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3220 64),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u88 Z389 88),(zp true [7,19,38] [] 0 0 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1418,(zp true [21,26,38] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,9,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3498,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,19,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1601,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1601,Z1601⟩,⟨Z2648,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (R (zp true [13,37] [32] 0 1 (by decide)) u38 38) u78 78) u102 102),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z999,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z2046,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2046,Z2046⟩,⟨(R u90 Z2988 90),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z268,(zp true [31,59] [32] 0 1 (by decide)),Z268,Z268⟩,⟨(R Z1173 u24 24),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3319,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩,⟨⟨Z463,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z463,Z463⟩,⟨Z1467,(zp true [21,35,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3557,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z755,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z755,Z755⟩,⟨Z1626,(zp true [26,31,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2674,(zp false [5,17,24] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [14,62] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1042,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1042,Z1042⟩,⟨(R u120 Z2094 120),(zp false [5,39] [40] 1 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z310,(zp true [41,47] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R u90 Z1281 90),(zp true [19,31,38] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3384,(zp false [17,20,51] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,31,59] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1518,(zp true [21,47,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3615,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3615,Z3615⟩⟩,⟨⟨Z821,(R (R (zp true [11,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z821,Z821⟩,⟨(R Z1778 u102 102),(R (R (zp true [28,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2731,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [21,62] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1101,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1101,Z1101⟩,⟨Z2203,(zp false [9,20] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,(zp true [19,47,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3451,(zp false [17,30,53] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨Z596,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1578,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3683,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩,⟨⟨Z883,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1850,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1850,Z1850⟩,⟨(R u120 Z2815 120),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(zp true [7,21] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [7,28] [32] 0 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z908 u26 26),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1864,(zp true [31,41,62] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2827,(zp false [5,30,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z176,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z176,Z176⟩,⟨Z1112,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1112,Z1112⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z366,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z366,Z366⟩,⟨Z1383,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3460,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z614 u92 92),(zp true [11,14,21] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1583,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1583,Z1583⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3696,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [11,37] [16] 1 0 (by decide)) u38 38) u102 102),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z983 u87 87),(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1996,(zp true [41,47,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2946,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [28,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1160,(zp true [14,31,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3261 u128 128),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z394,(zp true [7,21,26] [] 0 0 (by decide)),Z394,Z394⟩,⟨Z1423,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1423,Z1423⟩,⟨Z2479,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2479,Z2479⟩,⟨Z3510,(zp false [20,24,30] [] 0 0 (by decide)),Z3510,Z3510⟩⟩,⟨⟨(R Z693 u16 16),(zp true [11,21,35] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1610,Z1610⟩,⟨(R Z2653 u56 56),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1010 u24 24),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2056,(zp false [5,6] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z273 u38 38),(R (R (zp true [37,38] [32] 0 1 (by decide)) u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3328,(zp false [17,18,20] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R Z480 u26 26),(zp true [7,26,47] [] 0 0 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1488,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1488,Z1488⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3581,(zp false [20,30,33] [] 0 0 (by decide)),Z3581,Z3581⟩⟩,⟨⟨Z772,(zp true [11,26,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u88 Z1659 88),(R (R (zp true [26,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨bk49.2.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [19,59] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1067,(zp true [14,19,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3065 64),(zp false [9,20,54] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z328,(zp true [59,62] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1306,(R (R (zp true [19,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1306,Z1306⟩,⟨(R u45 Z2312 45),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3393,(zp false [17,24,53] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1540 u26 26),(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3633,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R Z826 u78 78),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,(zp true [28,38,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R (R Z2759 u38 38) u62 62),(zp false [5,20,54] [] 0 0 (by decide)),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [7,35] [32] 0 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z927 90),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1879,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1879,Z1879⟩,⟨(R u120 Z2869 120),(zp false [5,33,39] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z185,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),Z185,Z185⟩,⟨(R u88 Z1122 88),(zp true [14,26,47] [] 0 0 (by decide)),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u43 Z2225 43),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(zp true [7,14,31] [] 0 0 (by decide)),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1403,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1403,Z1403⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [3,5,51] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3465,(zp false [18,24,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z618,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z618,Z618⟩,⟨Z1587,(R (R (R (zp true [22,35,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1587,Z1587⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3715,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(zp true [11,59] [16] 1 0 (by decide)),Z35,Z35⟩,⟨(R Z988 u87 87),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2021,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2021,Z2021⟩,⟨(R u126 Z2973 126),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [28,62] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1164,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1164,Z1164⟩,⟨Z2242,(zp false [18,20] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3271 64),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u88 Z399 88),(zp true [7,21,59] [] 0 0 (by decide)),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1433,(zp true [21,31,35] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R Z2485 u128 128),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3522,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z724,(zp true [11,21,47] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R Z1619 u87 87),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2662,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,28] [16] 1 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u88 Z1022 88),(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2075 u38 38) u56 56),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (zp true [37,47] [32] 0 1 (by decide)) u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u120 (R u88 Z1247 88) 120),(zp true [19,26,59] [] 0 0 (by decide)),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3357,(zp false [17,18,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1506,(zp true [21,38,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3591,(zp false [20,33,54] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z776,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [21,35] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R Z1089 u87 87),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2155,(zp false [6,20] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R Z3099 u128 128),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z335,(zp true [7,11,31] [] 0 0 (by decide)),Z335,Z335⟩,⟨(R u90 Z1353 90),(R (R (zp true [19,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk109.2.1.1.1.1,(zp false [30,39] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3412,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z565,(zp true [7,38,59] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk113.1.2.2.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3641,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.1,(zp true [28,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,(zb 63 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [7,59] [32] 0 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z953,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z953,Z953⟩,⟨Z1885,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u38 38) u102 102),Z1885,Z1885⟩,⟨(R u120 Z2878 120),(zp false [5,39,53] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z190,(R (R (zp true [26,37] [32] 0 1 (by decide)) u38 38) u102 102),Z190,Z190⟩,⟨Z1128,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1128,Z1128⟩,⟨bk107.2.1.1.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z384,(zp true [7,19,31] [] 0 0 (by decide)),Z384,Z384⟩,⟨(R Z1409 u92 92),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,6,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3493,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u38 38) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1591,(R (R (R (zp true [22,37,41] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1591,Z1591⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3721,(zp false [30,39,51] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z993,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z2038,(zp false [3,20] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u126 Z2984 126),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z249,(zp true [31,47] [16] 1 0 (by decide)),Z249,Z249⟩,⟨Z1168,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u38 38) u102 102),Z1168,Z1168⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 (R Z3289 u56 56) 64),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1438,(zp true [21,31,59] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk49.1.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3540,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1623 u87 87),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u120 Z2671 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,47] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1031,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R u120 Z2085 120),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨bk107.2.2.2.1.1,(zp false [6,39,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z303,(R (R (zp true [37,59] [32] 0 1 (by decide)) u38 38) u102 102),Z303,Z303⟩,⟨(R Z1276 u26 26),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2294,(zp false [20,54] [40] 1 0 (by decide)),Z2294,Z2294⟩,⟨Z3376,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3376,Z3376⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u38 38) u102 102),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1515 u94 94),(zp true [21,41,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2521 113),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3604,(zp false [20,51,54] [] 0 0 (by decide)),Z3604,Z3604⟩⟩,⟨⟨Z811,(zp true [11,28,62] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R Z1754 u38 38),(zp true [28,31,59] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [21,41] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R Z1094 u87 87),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2178,(zp false [6,30] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [7,11,62] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [19,38,47] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3434,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1575,(R (R (R (zp true [22,28,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1575,Z1575⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3656,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1837,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1837,Z1837⟩,⟨(R Z2808 u56 56),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,21] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z960,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z960,Z960⟩,⟨Z1889,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u38 38) u102 102),Z1889,Z1889⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [5,53,54] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u88 Z1137 88),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3237,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z390,(zp true [7,19,47] [] 0 0 (by decide)),Z390,Z390⟩,⟨Z1419,(zp true [21,26,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3500,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,19,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1602,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1602,Z1602⟩,⟨(R Z2649 u56 56),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1003,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z2047,(zp false [3,39] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u126 Z2989 126),(zp false [6,20,39] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z269 u38 38),(zp true [31,62] [32] 0 1 (by decide)),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1238 88),(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3320,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩,⟨⟨Z466,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z466,Z466⟩,⟨Z1468,(zp true [21,35,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u49 Z2505 49),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩,⟨⟨Z756,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z756,Z756⟩,⟨(R u64 Z1629 64),(zp true [26,31,59] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2678,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1044,(zp true [14,19,26] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u120 Z2095 120),(zp false [5,39] [46] 0 1 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z320,(zp true [41,62] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u90 Z1283 90),(zp true [19,31,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3385,(zp false [17,20,53] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,31,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1521,(zp true [21,47,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3616,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3616,Z3616⟩⟩,⟨⟨Z822,(zp true [11,35,59] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R Z1779 u102 102),(R (R (zp true [28,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2734,(zp false [5,20,30] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [21,62] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1102,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1102,Z1102⟩,⟨Z2204,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2204,Z2204⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z353,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z353,Z353⟩,⟨Z1361,(zp true [19,47,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk109.1.2.1.1.2,(zp false [3,5,17] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3452,(zp false [17,39,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z602,(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z602,Z602⟩,⟨Z1579,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1579,Z1579⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3684,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1853,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2816 120),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(zp true [7,21] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zp true [7,31] [16] 1 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u90 Z920 90),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1870,(zp true [31,47,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2830,(zp false [5,30,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z178,(R (R (R (zp true [22,37] [32] 0 1 (by decide)) u38 38) u87 87) u102 102),Z178,Z178⟩,⟨Z1113,(zp true [14,26,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1384,(R (R (R (zp true [21,22,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1384,Z1384⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,5,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3462,(zp false [18,20,30] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,14,28] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1584,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1584,Z1584⟩,⟨bk49.2.1.1.1.2.2,(zp false [5,6,18] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3707,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [11,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z984 u87 87),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2006,(zp true [47,59,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [28,47] [16] 1 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1161,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1161,Z1161⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u88 Z395 88),(zp true [7,21,28] [] 0 0 (by decide)),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1430,(zp true [21,28,47] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R Z2482 u128 128),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3517,(zp false [20,24,51] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1611,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1611,Z1611⟩,⟨(R Z2654 u56 56),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,21] [16] 1 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u88 Z1016 88),(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2058,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z2058,Z2058⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [37,41] [16] 1 0 (by decide)) u38 38) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1244 88),(zp true [19,26,28] [] 0 0 (by decide)),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨bk107.2.1.2.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3339,(zp false [17,18,24] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z483 u26 26),(zp true [7,26,59] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1489,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1489,Z1489⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,24] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3583,(zp false [20,30,51] [] 0 0 (by decide)),Z3583,Z3583⟩⟩,⟨⟨Z773,(zp true [11,26,59] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (zp true [26,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk49.2.1.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [19,62] [16] 1 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1076,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1076,Z1076⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3067,(zp false [9,20,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z330,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z330,Z330⟩,⟨(R u90 Z1341 90),(zp true [19,35,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3394,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3394,Z3394⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R (R (zp true [22,26,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3635,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z3635,Z3635⟩⟩,⟨⟨(R Z827 u78 78),(zp true [11,47,59] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,41,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [7,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z932,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z932,Z932⟩,⟨Z1881,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1881,Z1881⟩,⟨(R u120 (R u88 Z2870 88) 120),(zp false [5,33,51] [] 0 0 (by decide)),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z187,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),Z187,Z187⟩,⟨(R u88 Z1124 88),(zp true [14,26,59] [] 0 0 (by decide)),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z380,(zp true [7,14,47] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1404,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1404,Z1404⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,5,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3488,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3488,Z3488⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,19,26] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1588,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),Z1588,Z1588⟩,⟨bk113.2.1.2.1.1,(zp false [5,6,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3716,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [11,59] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z989,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z989,Z989⟩,⟨Z2022,(zp false [3,17] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u90 Z2976 90),(zp false [6,17,20] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [31,37] [16] 1 0 (by decide)) u38 38) u102 102),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1165,(zp true [14,38,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3274 64),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z401,(zp true [7,21,62] [] 0 0 (by decide)),Z401,Z401⟩,⟨(R Z1434 u26 26),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R Z2486 u128 128),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3524,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,21,59] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1620 u87 87),(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u120 Z2665 120),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1025,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1025,Z1025⟩,⟨Z2080,(zp false [5,20] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [37,59] [16] 0 0 (by decide)) u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u88 (R Z1248 u87 87) 88),(zp true [19,26,62] [] 0 0 (by decide)),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3359,(zp false [17,18,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,28,47] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1507,(zp true [21,38,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3598,(zp false [20,39,51] [] 0 0 (by decide)),Z3598,Z3598⟩⟩,⟨⟨Z808,(zp true [11,28,38] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [21,37] [16] 1 0 (by decide)) u38 38) u102 102),Z141,Z141⟩,⟨(R Z1090 u87 87),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2175,(zp false [6,20] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z341,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u38 38) u102 102),Z341,Z341⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk109.1.2.2.1.2,(zp false [30,53] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3417,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z579,(zp true [7,47,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1572,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3652,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3652,Z3652⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u126 Z2778 126),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(zp true [7] [16,32] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [7,62] [32] 0 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z957,(R (R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u38 38) u78 78) u87 87) u102 102),Z957,Z957⟩,⟨Z1886,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u38 38) u102 102),Z1886,Z1886⟩,⟨(R u120 (R u88 Z2879 88) 120),(zp false [5,51,53] [] 0 0 (by decide)),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z192,(zp true [26,47] [16] 1 0 (by decide)),Z192,Z192⟩,⟨Z1131,(zp true [14,28,47] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u88 Z385 88),(zp true [7,19,35] [] 0 0 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1410 u92 92),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3495,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,19,41] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1592,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1592,Z1592⟩,⟨Z2626,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,⟨Z3724,(zp false [33,39,53] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z997,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z2043,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2043,Z2043⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z258,(zp true [31,47] [32] 0 1 (by decide)),Z258,Z258⟩,⟨(R Z1169 u24 24),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3317,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩,⟨⟨Z455,(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z455,Z455⟩,⟨(R Z1439 u26 26),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3553,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z750,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z750,Z750⟩,⟨(R Z1624 u87 87),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u120 Z2672 120),(zp false [5,17,18] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [14,47] [32] 0 1 (by decide)),Z88,Z88⟩,⟨(R u88 Z1034 88),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u120 Z2092 120),(zp false [5,30] [40] 1 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z308,(R (R (zp true [37,62] [32] 0 1 (by decide)) u38 38) u102 102),Z308,Z308⟩,⟨(R Z1278 u26 26),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk45.1.2.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3378,(zp false [17,20,30] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,31,38] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1516 u94 94),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2522,(zp false [3,24,39] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3613,(zp false [20,54,57] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨Z812,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z812,Z812⟩,⟨Z1755,(zp true [28,31,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [21,47] [16] 1 0 (by decide)),Z161,Z161⟩,⟨Z1095,(zp true [14,21,59] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z2201,(zp false [6,51] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [19,38,62] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk109.1.2.2.1.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3437,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1576,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1576,Z1576⟩,⟨bk113.1.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3660,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3660,Z3660⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1840,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1840,Z1840⟩,⟨(R Z2809 u56 56),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z970,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z970,Z970⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u38 38) u102 102),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1140,(zp true [14,31,38] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3255,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u88 Z391 88),(zp true [7,19,59] [] 0 0 (by decide)),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1420,(zp true [21,26,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2435,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,⟨Z3501,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1604,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1604,Z1604⟩,⟨(R Z2650 u56 56),(zp false [5,9,30] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1004,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z2048,(zp false [3,39] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [6,20,51] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (zp true [35,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1239 88),(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨bk43.2.2.1.1.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3321,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3321,Z3321⟩⟩,⟨⟨Z472,(zp true [7,26,28] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1471,(zp true [21,35,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3574,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩,⟨⟨Z758,(zp true [11,26,28] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R u64 Z1632 64),(R (R (zp true [26,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2681,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(zb 53 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [19,26] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1063,(zp true [14,19,28] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R Z2097 u102 102),(zp false [5,51] [40] 1 0 (by decide)),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3047,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z321,(zp true [47,59] [32] 0 1 (by decide)),Z321,Z321⟩,⟨(R u90 Z1284 90),(zp true [19,31,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3388,(zp false [17,20,54] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1522,(zp true [21,59,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3617,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3617,Z3617⟩⟩,⟨⟨Z823,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z823,Z823⟩,⟨(R Z1780 u102 102),(R (R (zp true [28,37,47] [] 0 0 (by decide)) u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(zp false [5,20,39] [] 0 0 (by decide)),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z166,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z166,Z166⟩,⟨Z1103,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1103,Z1103⟩,⟨Z2205,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2205,Z2205⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z354,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨Z1362,(zp true [19,59,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk109.2.1.2.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3454,(zp false [17,51,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨Z609,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1580,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk113.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3688,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3688,Z3688⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1856,(zp true [31,38,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u120 Z2818 120),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (zp true [7,22] [32] 0 0 (by decide)) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [7,31] [32] 0 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z924 90),(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1875,(zp true [31,59,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2839 u87 87),(zp false [5,30,53] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z181,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z181,Z181⟩,⟨Z1114,(zp true [14,26,31] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 Z3189 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1385,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1385,Z1385⟩,⟨bk109.2.2.1.1.1,(zp false [3,5,33] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3463,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R Z616 u92 92),(zp true [11,14,31] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1585,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1585,Z1585⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3708,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z985 u87 87),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2018,(zp false [3,5] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R Z2970 u26 26),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1162,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1162,Z1162⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3263,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z396 88),(zp true [7,21,35] [] 0 0 (by decide)),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1431,(zp true [21,28,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨Z2483,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,⟨Z3519,(zp false [20,24,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R Z695 u16 16),(zp true [11,21,38] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1614,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1614,Z1614⟩,⟨(R u120 Z2659 120),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,21] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1018,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1018,Z1018⟩,⟨Z2067,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2067,Z2067⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (zp true [37,41] [32] 0 1 (by decide)) u38 38) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u120 (R u88 Z1245 88) 120),(zp true [19,26,31] [] 0 0 (by decide)),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3351,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z484 u26 26),(zp true [7,26,62] [] 0 0 (by decide)),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1490,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1490,Z1490⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3585,(zp false [20,30,53] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨Z774,(zp true [11,26,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [21,28] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1077,(zp true [14,21,26] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3070 64),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z331,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z331,Z331⟩,⟨(R u90 Z1342 90),(zp true [19,35,59] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3395,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1542 u26 26) u62 62),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3637,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3637,Z3637⟩⟩,⟨⟨(R Z829 u78 78),(zp true [11,47,62] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨bk107.1.1.2.1.2.2,(zp true [28,41,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u126 Z2769 126),(zp false [5,24,51] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(zb 63 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [7,47] [32] 0 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z936,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z936,Z936⟩,⟨Z1882,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1882,Z1882⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [5,33,57] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z188,(zp true [26,28] [16] 1 0 (by decide)),Z188,Z188⟩,⟨(R u88 Z1125 88),(zp true [14,26,62] [] 0 0 (by decide)),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u88 Z382 88),(zp true [7,14,59] [] 0 0 (by decide)),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1407 u92 92),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,6,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3489,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,19,28] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1589,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3718,(zp false [30,33,39] [] 0 0 (by decide)),Z3718,Z3718⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z991,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z2026,(zp false [3,18] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z244,(R (R (zp true [31,37] [32] 0 1 (by decide)) u38 38) u102 102),Z244,Z244⟩,⟨Z1166,(zp true [14,47,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3283 64),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z406,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z406,Z406⟩,⟨(R Z1435 u26 26),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3525,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R Z747 u16 16),(zp true [11,21,62] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1621,(zp true [26,28,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u120 Z2666 120),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [14,37] [16] 1 0 (by decide)) u38 38) u102 102),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u88 Z1027 88),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u120 Z2081 120),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,30,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (zp true [37,59] [16] 1 0 (by decide)) u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1254,(zp true [19,28,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3373,(zp false [17,20,24] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z505 90),(zp true [7,28,59] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1513 u94 94),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3601,(zp false [20,39,53] [] 0 0 (by decide)),Z3601,Z3601⟩⟩,⟨⟨Z809,(zp true [11,28,47] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,31,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.2.1.1,(zp false [5,18,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (zp true [21,37] [32] 0 1 (by decide)) u38 38) u102 102),Z158,Z158⟩,⟨(R Z1091 u87 87),(R (R (zp true [14,21,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2176,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z2176,Z2176⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [7,11,47] [] 0 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (zp true [19,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3432,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,47,62] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1573,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3653,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3653,Z3653⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2787,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(zp true [7,11] [32] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z958,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z958,Z958⟩,⟨Z1887,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u38 38) u102 102),Z1887,Z1887⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [5,51,54] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z193,(zp true [26,47] [32] 0 1 (by decide)),Z193,Z193⟩,⟨(R u88 Z1133 88),(zp true [14,28,59] [] 0 0 (by decide)),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3211,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z387 88),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u38 38) u102 102),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R Z1411 u92 92),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,6,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3496,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,19,47] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1599,(R (R (R (zp true [22,37,59] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1599,Z1599⟩,⟨Z2628,(zp false [5,9,20] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3733,(zp false [39,51,53] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (R (zp true [13,37] [16] 1 0 (by decide)) u38 38) u78 78) u102 102),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z998,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z998,Z998⟩,⟨Z2044,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2044,Z2044⟩,⟨(R u90 Z2987 90),(zp false [6,18,30] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z261,(zp true [31,59] [16] 1 0 (by decide)),Z261,Z261⟩,⟨(R Z1172 u24 24),(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,54] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3318,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨Z459,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z459,Z459⟩,⟨Z1466,(zp true [21,35,38] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3555,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3555,Z3555⟩⟩,⟨⟨Z752,(R (R (R (zp true [11,22,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z752,Z752⟩,⟨Z1625,(zp true [26,31,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u120 Z2673 120),(zp false [5,17,20] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [14,59] [16] 1 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1039 u92 92),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2093,(zp false [5,30] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z309,(zp true [41,47] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R Z1279 u26 26),(R (R (zp true [19,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk45.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3382,(zp false [17,20,39] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,31,47] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1517 u94 94),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3614,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z813,(zp true [11,31,59] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R Z1756 u38 38),(zp true [28,35,59] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [21,47] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1100,(zp true [14,21,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2202,(zp false [6,54] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [19,41,59] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,5,9] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3439,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1577,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3680,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1849,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u38 38) u102 102),Z1849,Z1849⟩,⟨(R Z2810 u56 56),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(zp true [7,14] [32] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,31] [16] 0 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z971,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u38 38) u102 102),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1146 u94 94),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3258 u128 128),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z392,(zp true [7,19,62] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1421,(zp true [21,26,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R Z2457 u16 16),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3505,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩,⟨⟨Z688,(zp true [11,21,26] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1605,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1605,Z1605⟩,⟨(R Z2651 u56 56),(zp false [5,9,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1005,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z2049,(zp false [3,51] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z271 u38 38),(zp true [35,47] [32] 0 1 (by decide)),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3322,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨Z474,(zp true [7,26,31] [] 0 0 (by decide)),Z474,Z474⟩,⟨Z1477,(zp true [21,35,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3575,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z764,(zp true [11,26,31] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u64 Z1638 64),(R (R (zp true [26,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [19,28] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1064,(zp true [14,19,31] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3052,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z322,(zp true [47,62] [16] 1 0 (by decide)),Z322,Z322⟩,⟨(R u90 Z1286 90),(zp true [19,31,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk45.1.2.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3390,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3390,Z3390⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,35,59] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1527,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1527,Z1527⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3618,(zp false [24,30,51] [] 0 0 (by decide)),Z3618,Z3618⟩⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u38 38) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1781,Z1781⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [5,20,51] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z167,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z167,Z167⟩,⟨Z1104,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1104,Z1104⟩,⟨Z2206,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2206,Z2206⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z357,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z357,Z357⟩,⟨Z1365,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨(R u109 Z2328 109),(zp false [3,5,24] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(zp false [17,51,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1581,(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u38 38) u87 87) u102 102),Z1581,Z1581⟩,⟨Z2575,(zp false [5,6,9] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3690,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3690,Z3690⟩⟩,⟨⟨Z906,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1859,(zp true [31,38,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2819 120),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(zp true [7,26] [32] 0 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
