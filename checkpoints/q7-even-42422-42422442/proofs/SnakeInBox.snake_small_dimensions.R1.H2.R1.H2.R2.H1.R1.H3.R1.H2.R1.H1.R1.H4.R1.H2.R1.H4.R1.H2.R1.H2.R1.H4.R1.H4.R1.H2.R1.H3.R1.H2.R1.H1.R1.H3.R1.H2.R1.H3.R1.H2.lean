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
private def s27206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301992559493136) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 1116985074618007580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877768) (lf 9371873836529263165504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718415) (lf 1098955282677465100) (lf 17114718415) (lf 17114718415))) (node (node (lf 84122371432583) (lf 105564055535662) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964941) (lf 1116979577059917854) (lf 59926403964941) (lf 59926403964941)) (node (lf 729159) (lf 122606956314666) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 855775199403425830) (lf 17114816755) (lf 17114816755))) (node (node (lf 44531361898505) (lf 927820693310242832) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638307680295) (lf 837764092583591980) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 630578718380752904) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 8781713118765142343716) (lf 3522845) (lf 3522845))) (node (node (lf 7969714099905612644488) (lf 1143997876691763224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956063) (lf 927847081589604398) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 720654015100207116) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 1062963868517138492) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 864774695835664408) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 864791188308672540) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053955576127045770) (lf 139654620758136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224480056519836713138) (lf 765699907113009166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743847) (lf 9150449838557864919070) (lf 34637770743847) (lf 34637770743847)) (node (lf 1826967) (lf 1004417077119418404) (lf 1826967) (lf 1826967)) (node (lf 1148555360443547838) (lf 129753110380600) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10805715085) (lf 774698303832293392) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136297) (lf 7379535393577343860780) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890896033) (lf 87970057486344) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 801734196187250730) (lf 3326247) (lf 3326247))) (node (node (lf 10478020865789331144716) (lf 7084324427007554584600) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117023) (lf 1144027563506122798) (lf 140200686117023) (lf 140200686117023)) (node (lf 108807751456828358694338600) (lf 738678309214519308) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 136352529055772) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 13422362652) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 1071979315988381704) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 7010564466812788293646) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 1144024269602144328) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1581229) (lf 1116985074618056744) (lf 1581229) (lf 1581229)) (node (lf 14564368585) (lf 122606955495466) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 1071986464424575084) (lf 3326211) (lf 3326211))) (node (node (lf 46731190509573) (lf 100065222246416) (lf 46731190509573) (lf 46731190509573)) (node (lf 94902964506261946789871642) (lf 113261241024556) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 1098971775351881770) (lf 3506487) (lf 3506487))) (node (node (lf 105014031999119) (lf 100065759117336) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 123157516910646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315742763) (lf 7674584201973245181964) (lf 7315742763) (lf 7315742763)) (lf 3342701))) (node (node (node (lf 10134610055) (lf 1008913530189774888) (lf 10134610055) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 8264898036627138740254) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680003) (lf 1062972117002059788) (lf 680003) (lf 680003)) (node (lf 8121131113) (lf 7010528441314304147476) (lf 8121131113) (lf 8121131113))) (node (node (lf 81605370723237347941498886) (lf 1144037463741677664) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308986035) (lf 9371810772940340330536) (lf 16308986035) (lf 16308986035)) (node (lf 1007643) (lf 122609505796156) (lf 1007643) (lf 1007643)) (node (lf 3375377) (lf 7010564478907416199204) (lf 3375377) (lf 3375377))) (node (node (lf 10268893319) (lf 113259361976336) (lf 10268893319) (lf 10268893319)) (node (lf 35738221912093) (lf 864791188308672558) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 882780298319200264) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 8707718984583891894322) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821472912) (lf 136349643374616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276495052932) (lf 139650460008506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639370194860933164) (lf 8707628891700623392780) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 878307490117713936) (lf 155655) (lf 155655)) (node (lf 11611185285) (lf 1008900880973791260) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 116561655005256) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960233) (lf 9002866868873060663308) (lf 16040960233) (lf 16040960233))) (node (node (lf 92919001391241) (lf 123158389325870) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 100066161770526) (lf 59927477723149) (lf 59927477723149)) (node (lf 974871) (lf 122608298491966) (lf 974871) (lf 974871)) (node (lf 16443613405) (lf 93469226237994) (lf 16443613405) (lf 16443613405))) (node (node (lf 1225023080250851336) (lf 6862900443329807499280) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015642841255) (lf 954857684640055340) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843421) (lf 7674476113383164837896) (lf 1843421) (lf 1843421)) (node (lf 3473695) (lf 801731997163995174) (lf 3473695) (lf 3473695))) (node (node (lf 972865490711117960) (lf 9150296712871999160344) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576082975) (lf 1144019866924613678) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040927463) (lf 639588116658765836) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 1099005860212703292) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 1008913529116033048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1144014369366392860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 1004380791356112904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675405039932047444) (lf 1062937482520002574) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 13624270987) (lf 1144016570873266234) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585067) (lf 136350046027806) (lf 61027123585067) (lf 61027123585067)) (node (lf 9076798002143725928598) (lf 1071979317867429924) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817057) (lf 114359947362364) (lf 8523817057) (lf 8523817057))) (node (node (lf 14026940553) (lf 94567664025616) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023577) (lf 9371783753541599313964) (lf 66524816023577) (lf 66524816023577)) (node (lf 1013431976714764448) (lf 1062937482117349384) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244331) (lf 93462515351594) (lf 3244331) (lf 3244331))) (node (node (lf 10478164998020038557708) (lf 7822194189957278826520) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200551833759) (lf 1117015860944044078) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257833) (lf 87970325954572) (lf 15638257833) (lf 15638257833)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 107212987285534) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 15033171996) (lf 11342766217) (lf 11342766217)) (node (lf 1513254010252492816) (lf 950349690724188172) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800631) (lf 1044913185855340558) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 15033172003) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1384593) (lf 8264961092519480180776) (lf 1384593) (lf 1384593)) (node (lf 16711950553) (lf 950373881993625642) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 747687702123823140) (lf 3211529) (lf 3211529))) (node (node (lf 10268876947) (lf 7084387473004291375120) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276715) (lf 139649520484396) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990891) (lf 7010528434717234380808) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 9002866885365735079978) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843072142) (lf 7379535382582227583000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 581699) (lf 9371900852629469298742) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 6272640659568023879692) (lf 16846266603) (lf 16846266603)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 878304193461829676) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 6862963501421172195358) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728659) (lf 1004393985898496014) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 747687708834709540) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 113809185431687) (lf 6862873421732043227152) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443138197) (lf 9371846801737359360040) (lf 16443138197) (lf 16443138197)) (node (lf 1810635) (lf 130856849883196) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 1062939679261130788) (lf 3522833) (lf 3522833))) (node (node (lf 12282224791) (lf 139647641436176) (lf 12282224791) (lf 12282224791)) (node (lf 1423171021246398492) (lf 954863182198259758) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 6778560549) (lf 1071931485487333384) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 127550328635448) (lf 3293509) (lf 3293509))) (node (node (lf 303139) (lf 9372062965723380514840) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 9371954898024021098554) (lf 15503794375) (lf 15503794375)) (node (lf 1941733) (lf 8707664920497642422284) (lf 1941733) (lf 1941733)) (lf 3244417)))) (node (node (node (node (lf 1204357) (lf 1008913528579162128) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 105557411610652) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 116562057658446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958097) (lf 8560226075896518934540) (lf 1958097) (lf 1958097))) (node (node (lf 7379382255801213173892) (lf 878304194132918326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 7084387480700872769566) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777863) (lf 950352990869733412) (lf 1777863) (lf 1777863)) (node (lf 16779149532) (lf 1044928582776586282) (lf 16779149532) (lf 16779149532))) (node (node (lf 114908697059469) (lf 756683905322778640) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974220161190) (lf 6863008545114027376684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1040479) (lf 639585917903945736) (lf 1040479) (lf 1040479)) (node (lf 3227941) (lf 1044926379994841126) (lf 3227941) (lf 3227941))) (node (node (lf 3959676955) (lf 7084306412609045069848) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672815) (lf 13825065006) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577781927) (lf 8707502790911056789516) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 8560172060188781084734) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 107214597963804) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1008908577555300380) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 950352988990685192) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712114405) (lf 8707601871202370748430) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973385241) (lf 122606687060006) (lf 5973385241) (lf 5973385241)) (node (lf 211114689232960) (lf 134151156957244) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 3422724115) (lf 864770297587679248) (lf 3422724115) (lf 3422724115)) (node (lf 11511308769138242404376) (lf 8265006130714777223212) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 876645) (lf 738665109706276872) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 1062942977796014122) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613777399822) (lf 819738698689396760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287689374) (lf 9150422830154240180278) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136904835899561) (lf 1062937482385784844) (lf 136904835899561) (lf 136904835899561)) (lf 3260777))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (node (lf 15637749925) (lf 1144027563506122780) (lf 15637749925) (lf 15637749925)) (node (lf 15101206735) (lf 116007872462860) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 7674728318260832927758) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (node (lf 11289668611578869858322) (lf 9150422822457658785832) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711884953) (lf 1062972119015325738) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 765702100364902436) (lf 3244301) (lf 3244301))) (node (node (lf 954846693886673028) (lf 9371783738148436525072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078634) (lf 9371873825534146887724) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1597603) (lf 9002776794681489833992) (lf 1597603) (lf 1597603)) (node (lf 3277117) (lf 8707908131370195288106) (lf 3277117) (lf 3277117))) (node (node (lf 123705863954585) (lf 9150422813661565763608) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 8560036924712169029644) (lf 16040943819) (lf 16040943819)) (lf 3277173))) (node (node (node (lf 40133852274697) (lf 954857689941966892) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 7822194193255813709854) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102762089264516544363790356) (lf 122605076447246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121531563521933528) (lf 882795697656070180) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7600770206283894702214) (lf 9150269686876188377104) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16376021140) (lf 139649252048936) (lf 16376021140) (lf 16376021140)) (node (lf 1826971) (lf 1071984269629177960) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 936838887815741476) (lf 3408153) (lf 3408153))) (node (node (lf 10330573011789929414664) (lf 9372062961325334003728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244527) (lf 864793387331960878) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638241445) (lf 8781505937789120135176) (lf 15638241445) (lf 15638241445)) (node (lf 3424585) (lf 1044939574134423612) (lf 3424585) (lf 3424585))) (node (node (lf 1351843) (lf 1116979577059786780) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 9150485886046581620800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438094895) (lf 1062926485121597452) (lf 69826438094895) (lf 69826438094895)) (lf 878285499884830736)))) (node (node (node (node (lf 1204359) (lf 774708756306296856) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 123151745138716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769480) (lf 136353669906516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908945) (lf 9003056020057410568204) (lf 1908945) (lf 1908945))) (node (node (lf 1138699) (lf 1144014371850010678) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 9371783745845017919518) (lf 15906218149) (lf 15906218149)) (node (lf 2023635) (lf 116009483075620) (lf 2023635) (lf 2023635)) (node (lf 8523735103) (lf 97867272781874) (lf 8523735103) (lf 8523735103))) (node (node (lf 14026940559) (lf 7600815242275805528080) (lf 14026940559) (lf 14026940559)) (node (lf 35737953558569) (lf 7600878308063751618604) (lf 35737953558569) (lf 35737953558569)) (node (lf 2089183) (lf 6272559592575707807752) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 936839987327369254) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 9150341748868272947224) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 17046683694) (lf 106115691405471) (lf 106115691405471)) (node (lf 66527500509225) (lf 666609714423037964) (lf 66527500509225) (lf 66527500509225)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 1597468) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 927847081589604380) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297806) (lf 122604673794056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114389) (lf 765690006005432334) (lf 16712114389) (lf 16712114389))) (node (node (lf 80999653353768227677749252) (lf 1116999922857476160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328850567594819598) (lf 864783491727212584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120901705) (lf 950357389318963242) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 1044949473497514064) (lf 3195139) (lf 3195139))) (node (node (lf 46730922074131) (lf 1116971880478523408) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638710399027) (lf 7822320301741961707564) (lf 34638710399027) (lf 34638710399027)) (node (lf 942147) (lf 6272640657369000624136) (lf 942147) (lf 942147)) (node (lf 3227955) (lf 936842186350624810) (lf 3227955) (lf 3227955))) (node (node (lf 88521357582479) (lf 1116976278525034520) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260921) (lf 8265006136212335362102) (lf 35738356260921) (lf 35738356260921)) (node (lf 136904835670185) (lf 6567779557548658819084) (lf 136904835670185) (lf 136904835670185)) (lf 3195245))) (node (node (node (lf 2617319431) (lf 1144003926154002462) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 756691601904173086) (lf 1400875) (lf 1400875)) (node (lf 14027399313) (lf 950373879980359692) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 87970862825492) (lf 17114783927) (lf 17114783927))) (node (node (lf 43433863553039) (lf 1008922877850550356) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550856883) (lf 7600923341861002149928) (lf 12550856883) (lf 12550856883)) (node (lf 1007709) (lf 14965768248) (lf 1007709) (lf 1007709)) (node (lf 3211535) (lf 8560054952304818077732) (lf 3211535) (lf 3211535))) (node (node (lf 3691241495) (lf 9150449830861283524624) (lf 3691241495) (lf 3691241495)) (node (lf 9224227823600260169882) (lf 9150593961442522431532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 936823494652919816) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 1044932977064640562) (lf 3408193) (lf 3408193))) (node (node (lf 123705863905425) (lf 109961363914776) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026937276696404162) (lf 113262180548666) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9224444023324234301610) (lf 765688906493804556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 1144008874291871788) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 819741997224280094) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117540287063797563540) (lf 950352989795991572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089211) (lf 1071946882005975076) (lf 2089211) (lf 2089211))) (node (node (lf 927828394254614662) (lf 837748699420655632) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 9150593959243499175976) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 720652915320127496) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 8707718976887310499876) (lf 3375389) (lf 3375389))) (node (node (lf 88520954929289) (lf 837753097467166744) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356211743) (lf 1116994970222805038) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547845) (lf 8707800026287440527368) (lf 16443547845) (lf 16443547845)) (node (lf 3440975) (lf 1044942872669356092) (lf 3440975) (lf 3440975))) (node (node (lf 1351717) (lf 864783491727163420) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718443) (lf 936825693676208140) (lf 17114718443) (lf 17114718443)) (lf 774708755769425936))))) (node (node (node (node (node (lf 90117) (lf 837748700024881168) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 1144006672784883740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 9371900858127027437632) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485263) (lf 7231979437793722482700) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 110511187370119) (lf 109964249595950) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124849165) (lf 1144001175226794014) (lf 33538124849165) (lf 33538124849165)) (node (lf 974937) (lf 10738098232) (lf 974937) (lf 974937)) (node (lf 17114816747) (lf 1044926383753330726) (lf 17114816747) (lf 17114816747))) (node (node (lf 44531361882121) (lf 1008885487810871312) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 864785690750468140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 630578718649188360) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 765703200144965670) (lf 3359007) (lf 3359007))) (node (node (lf 972865490711134356) (lf 6346391613663047041048) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576148527) (lf 954868679756480558) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047274535) (lf 6051171644292049518604) (lf 7047274535) (lf 7047274535)) (node (lf 3342673) (lf 1071971067906097212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 819747502366670982) (lf 12214255644) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 87970460139534) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 13087752250) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 9371810767442782191646) (lf 25841409253391) (lf 25841409253391)) (node (lf 2023623) (lf 1044951123033391140) (lf 2023623) (lf 2023623)) (node (lf 1148555359906676926) (lf 134151156957240) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 114909770817677) (lf 6715389541134645952528) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279136281) (lf 102266124582956) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622460577) (lf 87970057519112) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424553) (lf 7010564482205951082538) (lf 3424553) (lf 3424553))) (node (node (lf 10478164980977407000588) (lf 7379472332187444281368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 1008922871206674478) (lf 105015911309471) (lf 105015911309471)) (node (lf 13282196222757367775272) (lf 747685508469276684) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 139651063988252) (lf 10000343173) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 1117002666804314140) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535523123217) (lf 1004380791624548364) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523817079) (lf 78069352562702) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652997286160605188) (lf 13826023502) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1417361) (lf 1144006672784932904) (lf 1417361) (lf 1417361)) (node (lf 16711885013) (lf 950363986388828202) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935))) (node (node (lf 10182728842672787832836) (lf 8264961079325340647440) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665770) (lf 116559775957036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351)) (node (lf 3178809) (lf 7231979454286396899370) (lf 3178809) (lf 3178809))) (node (node (lf 8191075032088930599054) (lf 8264961083723387158552) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575585) (lf 136351656640566) (lf 12953575585) (lf 12953575585)) (node (lf 7449960491) (lf 8560027917512914272268) (lf 7449960491) (lf 7449960491)) (lf 3162479))) (node (node (node (lf 11208351879) (lf 1116985077504344104) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 9371702681051725103134) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1745107) (lf 1071979316256817164) (lf 1745107) (lf 1745107)) (node (lf 8121131065) (lf 8781415872393642328084) (lf 8121131065) (lf 8121131065))) (node (node (lf 87420906365067) (lf 1144050657881211000) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061901273685835922) (lf 109962437656616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608356753915930) (lf 127558314950716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408145) (lf 8707664933691781955620) (lf 3408145) (lf 3408145))) (node (node (lf 12282175639) (lf 116557896908816) (lf 12282175639) (lf 12282175639)) (node (lf 11658630518499585654812) (lf 900819985864507438) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7315693605) (lf 936823494652952584) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 104457765879864) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079192) (lf 139648178307096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 8265069188806141919290) (lf 1630279) (lf 1630279)) (node (lf 1639370194860933164) (lf 8781415867995595816972) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900799095143686160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 1144008871808172060) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960209) (lf 7674728317161321299980) (lf 16040960209) (lf 16040960209))) (node (node (lf 110511187435657) (lf 136350381572142) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234469) (lf 8264961087021922041886) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038938879508502) (lf 127558315409512) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 137455329968348) (lf 93469226270762) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1225023080250834952) (lf 7084261372214724771856) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105015642742935) (lf 1008900880973807660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810645) (lf 8559919828922833928200) (lf 1810645) (lf 1810645)) (node (lf 3490079) (lf 8560090982201348735014) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 756688303369289752) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 13422362670) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577798375) (lf 639588116927201292) (lf 16577798375) (lf 16577798375)) (node (lf 3539285) (lf 1071986461069115452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 1116982327987077144) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 864793387331960860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929432590) (lf 122606285029384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114419) (lf 1071944681774759950) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 1144021520219095098) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 139648580960286) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777753) (lf 950352991003951142) (lf 1777753) (lf 1777753)) (node (lf 8523817025) (lf 127554087092284) (lf 8523817025) (lf 8523817025))) (node (node (lf 14027071633) (lf 9150359758868735950864) (lf 14027071633) (lf 14027071633)) (node (lf 66524279021593) (lf 7379562415175108132908) (lf 66524279021593) (lf 66524279021593)) (node (lf 1013431976714698912) (lf 6125057697579801018376) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260715) (lf 855777391849963562) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 1144037459110920238) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136904835915977) (lf 882793497290637324) (lf 136904835915977) (lf 136904835915977)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 837759151492251678) (lf 11074117765) (lf 11074117765)) (node (lf 15637749927) (lf 16643981340) (lf 15637749927) (lf 15637749927)) (node (lf 1513262256791027728) (lf 1004392886252634124) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712130803) (lf 1062927584633257998) (lf 16712130803) (lf 16712130803))) (node (node (lf 94567664820362) (lf 15033983072) (lf 94567664820362) (lf 94567664820362)) (node (lf 1581201) (lf 9150404808059149271080) (lf 1581201) (lf 1581201)) (node (lf 15101272217) (lf 1044951123436044330) (lf 15101272217) (lf 15101272217)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))) (node (node (lf 10268876933) (lf 102264245534736) (lf 10268876933) (lf 10268876933)) (node (lf 105015911211163) (lf 7822347323339725979692) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925315) (lf 7231889363602151653384) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 8781532978078582079530) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140077751713934) (lf 102264782405656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9371954895824997842998) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 747674507715854348) (lf 15906726091) (lf 15906726091)) (lf 3178869))) (node (node (node (lf 7305658333200028598407) (lf 900827139401121836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837764100167843978) (lf 7084324430306089467934) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1744981) (lf 950352989393338382) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 765702107344224292) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 113810124972175) (lf 7084234350616960499728) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443023509) (lf 116559507521576) (lf 16443023509) (lf 16443023509)) (node (lf 2056413) (lf 1004417078864248894) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 1098968476816965668) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 9150512881256066826256) (lf 1253401) (lf 1253401)) (node (lf 1423172670715166748) (lf 1008906378532012078) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 15906709733) (lf 7231979435594699227144) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 129749620326456) (lf 3342661) (lf 3342661))) (node (node (lf 319523) (lf 819741997224149020) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 9372062984415078187066) (lf 13490512007) (lf 13490512007)) (node (lf 1941677) (lf 76969840934924) (lf 1941677) (lf 1941677)) (lf 3342721)))) (node (node (node (node (lf 1335429) (lf 1116971880478695440) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 109955994992668) (lf 30239724199943) (lf 30239724199943)) (node (lf 7969930299079227113608) (lf 136353267253326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709713) (lf 8707800028486463782924) (lf 15906709713) (lf 15906709713))) (node (node (lf 7379454313395251101828) (lf 13087719478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 102265185058846) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023641) (lf 1004396186398179364) (lf 2023641) (lf 2023641)) (node (lf 137455329968348) (lf 1062942981286101034) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 88520417992841) (lf 7084306408210998558736) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107989974220161174) (lf 7084369473998944649260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778271) (lf 7010402333927667777544) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 1062940778772758566) (lf 3260709) (lf 3260709))) (node (node (lf 10671579283) (lf 92369177608216) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 14227767342) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 8781289767206029213708) (lf 15503777959) (lf 15503777959)) (node (lf 3473751) (lf 8560226103384309628990) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 102265520603164) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1116994970222805020) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 1004396184519131144) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114389) (lf 747675607227482126) (lf 16712114389) (lf 16712114389))) (node (node (lf 15944059559947) (lf 1008911880586788928) (lf 15944059559947) (lf 15944059559947)) (node (lf 61027123585039) (lf 94569274638376) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510288969) (lf 1004407181648838694) (lf 6510288969) (lf 6510288969)) (node (lf 1729451534196670528) (lf 1071961175657136190) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 12013707411) (lf 900799095143514128) (lf 12013707411) (lf 12013707411)) (node (lf 94300641436780481776779288) (lf 9150449846254446313516) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 827427) (lf 7674584199774221926408) (lf 827427) (lf 827427)) (node (lf 3457327) (lf 1098971775351849002) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613777367054) (lf 837753097467314200) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019871287656606) (lf 9371783759039157452854) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16712016073) (lf 1098966279404814348) (lf 16712016073) (lf 16712016073)) (lf 3309929))) (node (node (node (lf 13221798021) (lf 1008895937332641822) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 1117015860944044060) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448465) (lf 122604942229516) (lf 14027448465) (lf 14027448465)) (node (lf 17114783987) (lf 8560226076996030562318) (lf 17114783987) (lf 17114783987))) (node (node (lf 25839664226315) (lf 16644595832) (lf 25839664226315) (lf 25839664226315)) (node (lf 11289920815357227327522) (lf 9371783751342576058408) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9150593986187708924056) (lf 1071972721200316458) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3260685) (lf 765702100633337892) (lf 3260685) (lf 3260685))) (node (node (lf 1677910035) (lf 105562780467216) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372998078618) (lf 8265096202707324796972) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 801715504489578504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326269) (lf 8781695107665167712298) (lf 3326269) (lf 3326269))) (node (node (lf 106113677910161) (lf 9371783742546483036184) (lf 106113677910161) (lf 106113677910161)) (node (lf 11953940559313576148996) (lf 9150449853951027707962) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 8707610877302113878028) (lf 16040943787) (lf 16040943787)) (lf 3309941))) (node (node (node (lf 40134926016521) (lf 954870334929666092) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 8264916051025648255006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762974726248130400632852) (lf 1004407180038225934) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708339416) (lf 936838893184614436) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 927820697673220230) (lf 9371630615761105649680) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134152365310100) (lf 8265069178910537269288) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728715) (lf 1071986468652433516) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 1044925280483246116) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560988180) (lf 756688302966538264) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244511) (lf 12482723886) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413)) (node (lf 3457353) (lf 1062953972912341052) (lf 3457353) (lf 3457353))) (node (node (lf 1368227) (lf 1144001175226662940) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 113262583201856) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182222) (lf 1098955282677432332) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 89619861569552)))) (node (node (node (node (lf 1335431) (lf 878296495538143256) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 136347495284764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 139652204838996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130857723298000) (lf 8781713105571002810380) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1006739467) (lf 864793393975787578) (lf 1006739467) (lf 1006739467)) (node (lf 15906218125) (lf 105563719991326) (lf 15906218125) (lf 15906218125)) (node (lf 1728663) (lf 122606552842276) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 10737909816) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88520417976457) (lf 8264898028930557345808) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 8264961094718503436332) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 1044926379994873894) (lf 3211559) (lf 3211559))) (node (node (lf 12550627467) (lf 9371702677753190219800) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117051) (lf 954876376337989678) (lf 140200686117051) (lf 140200686117051)) (node (lf 13282196222757368004680) (lf 666609714691473420) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 123156241842204) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 1008911876090232860) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125265038) (lf 950373879711924232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443547861) (lf 7674611224670521081870) (lf 16443547861) (lf 16443547861))) (node (node (lf 9887580933094851559428) (lf 1144021520621748288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953428137) (lf 900812289283047464) (lf 12953428137) (lf 12953428137)) (node (lf 5973286937) (lf 116009885696042) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 1062963872007028816) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509587) (lf 1143993478645399568) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638710399019) (lf 8265042159511796252716) (lf 34638710399019) (lf 34638710399019)) (node (lf 106994141370981130044981282) (lf 747672308692598792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 1044928579018129450) (lf 3359031) (lf 3359031))) (node (node (lf 105014166282391) (lf 1143997876691910680) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592317) (lf 9150449851752004452406) (lf 4362592317) (lf 4362592317)) (node (lf 9150634525732254580904) (lf 738667308461096972) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244397))) (node (node (node (lf 2617368583) (lf 92369915854888) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 6715371534432717832222) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206673) (lf 1004417075508805644) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 1062937482922655764) (lf 16577781943) (lf 16577781943))) (node (node (lf 43433863667727) (lf 1144030866671910996) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388627) (lf 7822284270745919422504) (lf 12282388627) (lf 12282388627)) (node (lf 761883) (lf 127558314950712) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 8707628904894762926116) (lf 3244303) (lf 3244303))) (node (node (lf 3691175943) (lf 9371810759746200797200) (lf 3691175943) (lf 3691175943)) (node (lf 35738222026797) (lf 9371954890327439704108) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 1044909887320424456) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 1062947375842558002) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454617) (lf 9150485864056349065240) (lf 123708011454617) (lf 123708011454617)) (node (lf 954873085387358340) (lf 116560715481146) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 7010528436916257636364) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 1144021519279570988) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 837756396002197534) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406036) (lf 122606553661476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056435) (lf 765703206855852070) (lf 2056435) (lf 2056435))) (node (node (lf 1187857) (lf 864770297587531792) (lf 1187857) (lf 1187857)) (node (lf 34638441930803) (lf 9371954888128416448552) (lf 34638441930803) (lf 34638441930803)) (node (lf 1663131) (lf 6051162634893771505672) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 8707800041680603316260) (lf 3391773) (lf 3391773))) (node (node (lf 88520954912905) (lf 10200776728) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 1144016568389681198) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547813) (lf 8781587002582412951560) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 1062957271447273532) (lf 3457359) (lf 3457359))) (node (node (lf 10773096719422698307588) (lf 900812289282998300) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 1044912086343712780) (lf 16040943823) (lf 16040943823)) (lf 878296495001272336))))) (node (node (node (node (node (lf 155653) (lf 864780748316999696) (lf 155653) (lf 155653)) (node (lf 11611218085) (lf 94561087356956) (lf 11611218085) (lf 11611218085)) (node (lf 114912455614601) (lf 9150593972437638709312) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452495) (lf 8560145011103226118156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84122371432581) (lf 1597486) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723173) (lf 6863008537417445982238) (lf 59927477723173) (lf 59927477723173)) (node (lf 729111) (lf 14966587448) (lf 729111) (lf 729111)) (node (lf 17114816699) (lf 1062940782262845478) (lf 17114816699) (lf 17114816699))) (node (node (lf 1224988445433233416) (lf 1116971880478375952) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104703966975552176150) (lf 11543101484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820701) (lf 7010393326728413020168) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 7010528451209908797478) (lf 3408159) (lf 3408159))) (node (node (lf 972861642219094152) (lf 6862900447727854010392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148511) (lf 1008911876090232878) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449927751) (lf 6124958620587021942796) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 1062977062656868412) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 1008906378532012060) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 61028331806735) (lf 9372063005305799114848) (lf 61028331806735) (lf 61028331806735)) (node (lf 1675405039932162148) (lf 87970460172302) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11476770955) (lf 1008908582051905594) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 116558836432926) (lf 61026049810471) (lf 61026049810471)) (node (lf 1630359) (lf 1044957720103157796) (lf 1630359) (lf 1630359)) (node (lf 1148553160883421374) (lf 104464342564924) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14026940557) (lf 6862963493724590800912) (lf 14026940557) (lf 14026940557)) (node (lf 35737953443865) (lf 8264979109117012951084) (lf 35737953443865) (lf 35737953443865)) (node (lf 1013431976714764496) (lf 936836692550746120) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162411) (lf 8560090984400371990570) (lf 3162411) (lf 3162411))) (node (node (lf 10478164998020038606868) (lf 94568200896536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140200551866551) (lf 1117009263874179118) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282196222757233557544) (lf 765699906978791436) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 774708756708950046) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 13825064988) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412305) (lf 116009215295500) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 855761998687174670) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 14228414548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953395345) (lf 6863008542915004121128) (lf 12953395345) (lf 12953395345)) (node (lf 14564368537) (lf 1004407181917274154) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 6567788577942053109796) (lf 3547567) (lf 3547567))) (node (node (lf 10182981044251920580612) (lf 9150404794865009737744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 123156845821996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 6567806576947399835656) (lf 1990887) (lf 1990887)) (node (lf 3227961) (lf 8560145027595900534826) (lf 3227961) (lf 3227961))) (node (node (lf 8191210140627843104918) (lf 9150404799263056248856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953567392) (lf 139650191573046) (lf 12953567392) (lf 12953567392)) (node (lf 7181262891) (lf 8707601870102859120652) (lf 7181262891) (lf 7181262891)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 1144006675268616232) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 774706000413687838) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728707) (lf 122606285078542) (lf 1728707) (lf 1728707)) (node (lf 66528306077753) (lf 9002776801278559600660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 113809185431691) (lf 684626310076760080) (lf 113809185431691) (lf 113809185431691)) (node (lf 12013838485) (lf 8265042157312772997160) (lf 12013838485) (lf 12013838485)) (node (lf 1827037) (lf 129756532932668) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 90163980468260) (lf 3440913) (lf 3440913))) (node (node (lf 10671546515) (lf 123154966773776) (lf 10671546515) (lf 10671546515)) (node (lf 1423172670715281452) (lf 12214255662) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7852564549) (lf 1044909887320457224) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 107756703416376) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453079184) (lf 9150593950447406153752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 8265096210403906191418) (lf 5302198343) (lf 5302198343)) (node (lf 1941739) (lf 801717703512834060) (lf 1941739) (lf 1941739)) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 100059182383132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119311039013001) (lf 136352864600136) (lf 119311039013001) (lf 119311039013001)) (node (lf 1958125) (lf 8560172032700990390284) (lf 1958125) (lf 1958125))) (node (node (lf 110512261243017) (lf 139648916504622) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234445) (lf 9150404802561591132190) (lf 11611234445) (lf 11611234445)) (node (lf 1777875) (lf 130856850292846) (lf 1777875) (lf 1777875)) (node (lf 16779215084) (lf 882798996190953514) (lf 16779215084) (lf 16779215084))) (node (node (lf 79724190736521) (lf 8264852992934283558928) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 1116987273641312300) (lf 135802505322663) (lf 135802505322663)) (node (lf 794719) (lf 8707493781512778776584) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 91263492096038) (lf 3178789) (lf 3178789))) (node (node (lf 2080612379) (lf 6715371531134182948888) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705567) (lf 954873077803057198) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257831) (lf 7010402336126691033100) (lf 15638257831) (lf 15638257831)) (node (lf 3359063) (lf 1099008059235991612) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 1116999920173121560) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 12482723868) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 1004392885984198664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114419) (lf 6272631653468280750094) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 34637770711055) (lf 9150512888952648220702) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510288981) (lf 1004396186532397094) (lf 6510288981) (lf 6510288981)) (node (lf 8523620417) (lf 129753110380604) (lf 8523620417) (lf 8523620417))) (node (node (lf 7674566190327676371080) (lf 9371720687753653223440) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11511056563710617518104) (lf 105564659515436) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1013431976446263456) (lf 6272631650169745866760) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309867) (lf 882798990016839722) (lf 3309867) (lf 3309867))) (node (node (lf 10551960965571011592206) (lf 9150359763266782461976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287689398) (lf 1144050653250650158) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16712016101) (lf 936836692819181580) (lf 16712016101) (lf 16712016101)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 878304192522305566) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 17046683676) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085573321) (lf 950352989259120652) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114800375) (lf 1071934784022216718) (lf 17114800375) (lf 17114800375))) (node (node (lf 94567463469188) (lf 16643981347) (lf 94567463469188) (lf 94567463469188)) (node (lf 105564660367504) (lf 9371765736944066543656) (lf 105564660367504) (lf 105564660367504)) (node (lf 16711885001) (lf 1044957720505810986) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 8707610890496253411364) (lf 3326217) (lf 3326217))) (node (node (lf 14295441557) (lf 8264979093723850162192) (lf 14295441557) (lf 14295441557)) (node (lf 138001528610987) (lf 8265069181109560524844) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925283) (lf 7674611221371986198536) (lf 1925283) (lf 1925283)) (node (lf 3178813) (lf 8560226092389193351210) (lf 3178813) (lf 3178813))) (node (node (lf 88521357598865) (lf 7600896311467144855576) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630403) (lf 105565599039546) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 747674507984289804) (lf 15906726059) (lf 15906726059)) (lf 3195253))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 7379472335485979164702) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 64327135043605) (lf 1004396184921784334) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437736) (lf 90170691354660) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 113810124955787) (lf 83572547584016) (lf 113810124955787) (lf 113810124955787)) (node (lf 11946721428) (lf 123156577386536) (lf 11946721428) (lf 11946721428)) (node (lf 1810587) (lf 1062972120357503038) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 855774093315112996) (lf 3277077) (lf 3277077))) (node (node (lf 31337759285257) (lf 9150593946049359642640) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1116992771199516718) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 7674701293364533772296) (lf 16443580645) (lf 16443580645)) (node (lf 3375433) (lf 130849266171960) (lf 3375433) (lf 3375433))) (node (node (lf 352291) (lf 10603446300) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 109964048269376) (lf 15503843527) (lf 15503843527)) (node (lf 15906676909) (lf 855760899175546892) (lf 15906676909) (lf 15906676909)) (lf 89619861889040)))) (node (node (node (node (lf 1597573) (lf 1143993478645571600) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 376860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560226109437932765320) (lf 139651802185806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941737) (lf 8707908114877520871436) (lf 1941737) (lf 1941737))) (node (node (lf 7379454317793767399558) (lf 1008906383028650038) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125901) (lf 8264979101420431556638) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777815) (lf 116009483042852) (lf 1777815) (lf 1777815)) (node (lf 16376496348) (lf 1098971778305130538) (lf 16376496348) (lf 16376496348))) (node (node (lf 9731956873) (lf 7379454313390888255504) (lf 9731956873) (lf 9731956873)) (node (lf 1107986125593821334) (lf 7379517379178834346028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 7674485120582419595272) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 855775192826740774) (lf 3309861) (lf 3309861))) (node (node (lf 10671579275) (lf 7822176175558769311768) (lf 10671579275) (lf 10671579275)) (node (lf 69823216607263) (lf 15033172014) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266164902) (lf 720657313635139596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539287) (lf 8707800059272789360708) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 105564055535644) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 1144016568389681180) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297862) (lf 122604673761288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040053) (lf 747675607495917582) (lf 2040053) (lf 2040053))) (node (node (lf 15944059559941) (lf 1008913531800387648) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142112669538808283150) (lf 819747494782418984) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120967257) (lf 1044957720237375526) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 1044942876427747396) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 9664053264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242289688) (lf 109962706092076) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 855777391849996330) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572064459407374) (lf 900803493190025240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019321196298398) (lf 105565330604086) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16712016041) (lf 6125057699778824273932) (lf 16712016041) (lf 16712016041)) (lf 3342697))) (node (node (node (lf 1105927) (lf 1008913529518686238) (lf 1105927) (lf 1105927)) (node (lf 15637749897) (lf 1144037459110920220) (lf 15637749897) (lf 15637749897)) (node (lf 15101206729) (lf 950363984375562252) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 765699907515662356) (lf 16577880247) (lf 16577880247))) (node (node (lf 25840603766799) (lf 17047249022) (lf 25840603766799) (lf 25840603766799)) (node (lf 11289920813158002606098) (lf 7379562412976084877352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 761939) (lf 1071979318270083114) (lf 761939) (lf 761939)) (node (lf 3293453) (lf 7010528450110397169700) (lf 3293453) (lf 3293453))) (node (node (lf 2080579607) (lf 7600923328666862616592) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998013082) (lf 9150539918246993887276) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 7674647250169005228040) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9003083058147849257002) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954577) (lf 105563317338136) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115941660810297348) (lf 9371810782835944980538) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250155) (lf 6567806579146423091212) (lf 16846250155) (lf 16846250155)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 1008900885470511148) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 9150359766565317345310) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 1044957718626762766) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905574121688) (lf 1044925284241702948) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 927828394321764490) (lf 756683904920027152) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134152365310100) (lf 9371873823335123632168) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056403) (lf 5239505895649074839560) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 1062939679261163556) (lf 3490073) (lf 3490073))) (node (node (lf 10330573028832560988168) (lf 774702701744455704) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956091) (lf 927843783054671918) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933)) (node (lf 3539273) (lf 1071961172301299772) (lf 3539273) (lf 3539273))) (node (node (lf 1400995) (lf 92362064068636) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 116561118134336) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538450182190) (lf 855760899175579660) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 79169333723152)))) (node (node (node (node (lf 1597575) (lf 819744752580083736) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 139646432821276) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 136354475212896) (lf 15772278987) (lf 15772278987)) (node (lf 7852679219) (lf 738678309348737038) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 878307492936286266) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 7600923336363444011038) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827015) (lf 1004407181514620964) (lf 1827015) (lf 1827015)) (node (lf 140204310388927) (lf 104464342564920) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 9731940489) (lf 9150341744470226436112) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 9150404810258172526636) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 738678308946083848) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 1062940778772791334) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 774702701878804504) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691372703) (lf 1008919572671741998) (lf 106115691372703) (lf 106115691372703)) (node (lf 13282196222757368004648) (lf 7010429357724455305228) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 123158389325852) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 1116998268757737500) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 1004417075240370184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007269) (lf 8560054940210190172174) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 13423370312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611218065) (lf 11274666024) (lf 11611218065) (lf 11611218065)) (node (lf 8120901657) (lf 122606955462698) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 1062977066146562152) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 6863008529720864587792) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 9150485875051465343020) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 747672308961034248) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 1062942977796046890) (lf 3408183) (lf 3408183))) (node (node (lf 105014166282383) (lf 6863008534118911098904) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592313) (lf 113261912113206) (lf 4362592313) (lf 4362592313)) (node (lf 1925227) (lf 738667308729532428) (lf 1925227) (lf 1925227)) (lf 3260781))) (node (node (node (lf 9597689991) (lf 819747502097350696) (lf 9597689991) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 6862945487022662680606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322158224) (lf 1044951121422778380) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9372063017957968363702) (lf 765693304271880212) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 81604190059559036492267526) (lf 1117015865977405536) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308953267) (lf 8265006128515753967656) (lf 16308953267) (lf 16308953267)) (node (lf 679963) (lf 130856849883192) (lf 679963) (lf 679963)) (node (lf 3293455) (lf 8781415881189735350308) (lf 3293455) (lf 3293455))) (node (node (lf 10268893331) (lf 109960827043856) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 9372062976718496792620) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 1062924286098341896) (lf 7047258149) (lf 7047258149)) (node (lf 3473729) (lf 1071954575231516722) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454609) (lf 116558433779736) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 123157785346106) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 200118431989860) (lf 7674611223571009454092) (lf 200118431989860) (lf 200118431989860)) (lf 3219847))) (node (node (node (lf 79791760605869320014209030) (lf 102265520603182) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538124898317) (lf 864777994169073694) (lf 33538124898317) (lf 33538124898317)) (node (lf 9002984002601856041108) (lf 122606687879206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 91270202982438) (lf 2056427) (lf 2056427))) (node (node (lf 9346855575561) (lf 900799095143366672) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 9372062974519473537064) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056347) (lf 6272523563778688778248) (lf 2056347) (lf 2056347)) (node (lf 3440925) (lf 8707908128071660404772) (lf 3440925) (lf 3440925))) (node (node (lf 119307817394313) (lf 1008889885857382424) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356146207) (lf 900825483422728238) (lf 35738356146207) (lf 35738356146207)) (node (lf 15369543845) (lf 9002947931467330224136) (lf 15369543845) (lf 15369543845)) (node (lf 3539279) (lf 1071964470836232252) (lf 3539279) (lf 3539279))) (node (node (lf 10773348923201055662114) (lf 11274616860) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 57729796874249) (lf 8265069192104676802624) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 1062926485121630220) (lf 17114718439) (lf 17114718439)) (lf 79169333870608))))) (node (node (node (node (node (lf 90119) (lf 864770297789153296) (lf 90119) (lf 90119)) (node (lf 15369314469) (lf 11543085084) (lf 15369314469) (lf 15369314469)) (node (lf 128107132035269) (lf 9372062987713613070400) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696983758) (lf 8707718963693170966540) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 92919001325701) (lf 123156241842222) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 7084369466302363254814) (lf 59926403915789) (lf 59926403915789)) (node (lf 581655) (lf 14966587452) (lf 581655) (lf 581655)) (node (lf 16846332141) (lf 801734202898137130) (lf 16846332141) (lf 16846332141))) (node (node (lf 1225023080250851340) (lf 1143993478645252112) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407757334) (lf 927836086473179180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305045) (lf 7231754255613330292744) (lf 15101305045) (lf 15101305045)) (node (lf 3440927) (lf 801731996895559718) (lf 3440927) (lf 3440927))) (node (node (lf 972865490711134344) (lf 7084261376612771282968) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823216705591) (lf 1116998268757737518) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927719) (lf 6272532573176966791180) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 1071984262045827132) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 1008895936929988632) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 1116992771199516700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100948774286038799349235726) (lf 1004379691844468744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724918087124272316500) (lf 936836692953399310) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476787339) (lf 1008913531397734458) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 123155906297886) (lf 34637770743823) (lf 34637770743823)) (node (lf 2023575) (lf 1062972118612672548) (lf 2023575) (lf 2023575)) (node (lf 9408965512754617893054) (lf 107762877497404) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805715081) (lf 7379472327789397770256) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023593) (lf 9150422824656682041388) (lf 66524816023593) (lf 66524816023593)) (node (lf 8302034753247350751392) (lf 1044923083607834632) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195179) (lf 8707664936990316838954) (lf 3195179) (lf 3195179))) (node (node (lf 10478164998020038606860) (lf 7600833261072361553944) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140200551866527) (lf 1144030862041055278) (lf 140200551866527) (lf 140200551866527)) (node (lf 16712016103) (lf 87970325921804) (lf 16712016103) (lf 16712016103)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 878296495940796446) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 14227767324) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 122606285062156) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 936826793187835918) (lf 8523800679) (lf 8523800679))) (node (node (lf 79174300680324) (lf 14228676692) (lf 79174300680324) (lf 79174300680324)) (node (lf 1581225) (lf 7084369471799921393704) (lf 1581225) (lf 1581225)) (node (lf 15101272265) (lf 950367284923760682) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 747687701855387684) (lf 3178761) (lf 3178761))) (node (node (lf 10182981046450943836164) (lf 9371765723749927010320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 136350985551916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 765686707470549000) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 8707718980185845383210) (lf 3277113) (lf 3277113))) (node (node (lf 8191210140627843104910) (lf 9371765728147973521432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 8781388846397831544844) (lf 16040960235) (lf 16040960235)) (lf 3342703))) (node (node (node (lf 11208417415) (lf 837764099630121004) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 6715389548831227346974) (lf 129205167038635) (lf 129205167038635)) (node (lf 1990867) (lf 1004392886386851854) (lf 1990867) (lf 1990867)) (node (lf 8121032761) (lf 1062930883168141332) (lf 8121032761) (lf 8121032761))) (node (node (lf 87420906365063) (lf 684626311284719632) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443138213) (lf 9150485872852442087464) (lf 16443138213) (lf 16443138213)) (node (lf 1810643) (lf 129757338239036) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 1044925280483213348) (lf 3457297) (lf 3457297))) (node (node (lf 10671546503) (lf 136349106503696) (lf 10671546503) (lf 10671546503)) (node (lf 1423172670715281436) (lf 927841584031383598) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852564517) (lf 1062924286098374664) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 114354578489400) (lf 3260741) (lf 3260741))) (node (node (lf 1008911880453030032) (lf 9371954879332323426328) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893181639) (lf 9150539925943575281722) (lf 13893181639) (lf 13893181639)) (node (lf 15906726061) (lf 8560090967907697573900) (lf 15906726061) (lf 15906726061)) (lf 3178881)))) (node (node (node (node (lf 1138821) (lf 1008885487811190800) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 102258474074140) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 139651399532616) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958121) (lf 9002893890470824935436) (lf 1958121) (lf 1958121))) (node (node (lf 6198790635083801870468) (lf 837769597188259894) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218155) (lf 9371765731446508404766) (lf 15906218155) (lf 15906218155)) (node (lf 1827033) (lf 1004393987374891044) (lf 1827033) (lf 1827033)) (node (lf 16779215068) (lf 936842191719497770) (lf 16779215068) (lf 16779215068))) (node (node (lf 9731956877) (lf 9150296708473952649232) (lf 9731956877) (lf 9731956877)) (node (lf 855784546461073558) (lf 1144008871808188460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778319) (lf 6272532570977943535624) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 855775192826708006) (lf 3195173) (lf 3195173))) (node (node (lf 3959660571) (lf 6862945483724127797272) (lf 3959660571) (lf 3959660571)) (node (lf 34638307647519) (lf 1144024264971190318) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911015) (lf 8559928838321111941132) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 7674728344649111994430) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 100060054863900) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 927843783054671900) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300559) (lf 1004393985495842824) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007283) (lf 738668408241160206) (lf 2007283) (lf 2007283))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123585063) (lf 9150593953745941037086) (lf 61027123585063) (lf 61027123585063)) (node (lf 8120901717) (lf 122606687027238) (lf 8120901717) (lf 8120901717)) (node (lf 8120967233) (lf 130852622024764) (lf 8120967233) (lf 8120967233))) (node (node (lf 1204243) (lf 837748699420803088) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404392) (lf 7822284272944942678060) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 843877) (lf 738665109437841416) (lf 843877) (lf 843877)) (node (lf 3326251) (lf 1044928579018096682) (lf 3326251) (lf 3326251))) (node (node (lf 10551960982613777399830) (lf 9371720692151699734552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588751548574) (lf 8264979114614571089974) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638241481) (lf 1044923083876270092) (lf 15638241481) (lf 15638241481)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 1008919572671741980) (lf 11342749833) (lf 11342749833)) (node (lf 14027448521) (lf 122604942196748) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 8781505941087655018510) (lf 16712130791) (lf 16712130791))) (node (node (lf 94567664820356) (lf 16644333688) (lf 94567664820356) (lf 94567664820356)) (node (lf 1466419) (lf 8264979106917989695528) (lf 1466419) (lf 1466419)) (node (lf 14564270233) (lf 1062965521945559082) (lf 14564270233) (lf 14564270233)) (node (lf 3195149) (lf 6567806592340562624548) (lf 3195149) (lf 3195149))) (node (node (lf 14295408773) (lf 9150422809263519252496) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 9150512896649229615148) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 8781415865796572561416) (lf 1990851) (lf 1990851)) (node (lf 3244349) (lf 8707800044979138199594) (lf 3244349) (lf 3244349))) (node (node (lf 106113677910169) (lf 8264979098121896673304) (lf 106113677910169) (lf 106113677910169)) (node (lf 1663171) (lf 7600923351756606799930) (lf 1663171) (lf 1663171)) (node (lf 16846282987) (lf 7010510422517748121612) (lf 16846282987) (lf 16846282987)) (lf 3228021))) (node (node (node (lf 22541666230281) (lf 13087637548) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 94568603549726) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726248130400632900) (lf 122605076414478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437720) (lf 90170691387428) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 711647915559436422) (lf 8264825971336519286800) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16376021156) (lf 136350717116456) (lf 16376021156) (lf 16376021156)) (node (lf 2056415) (lf 1071979319612260414) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 882795691481989156) (lf 3375385) (lf 3375385))) (node (node (lf 10330428896601853558792) (lf 9371954874934276915216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244535) (lf 1144014369366392878) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241477) (lf 8560145008904202862600) (lf 15638241477) (lf 15638241477)) (node (lf 3408201) (lf 134148203708472) (lf 3408201) (lf 3408201))) (node (node (lf 417827) (lf 1008893184392282140) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 7822320312737077985344) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 1044912086343680012) (lf 1957999) (lf 1957999)) (lf 684626312694005776)))) (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 113254932529180) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8560262138234951729288) (lf 123159530176596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941713) (lf 8781695091172493295628) (lf 1941713) (lf 1941713))) (node (node (lf 7379454317793767399556) (lf 1008913531129298998) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611185293) (lf 9150422816960100646942) (lf 11611185293) (lf 11611185293)) (node (lf 1728711) (lf 122606552809508) (lf 1728711) (lf 1728711)) (node (lf 2089087) (lf 97867272749106) (lf 2089087) (lf 2089087))) (node (node (lf 10805715087) (lf 92368640737296) (lf 10805715087) (lf 10805715087)) (node (lf 1107989974220062870) (lf 100067101294636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827023) (lf 8781289765007005958152) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 882796790993616934) (lf 3326245) (lf 3326245))) (node (node (lf 12550660251) (lf 8264898033328603856920) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405495) (lf 16643981358) (lf 106115691405495) (lf 106115691405495)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 8707908152260916215888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 1335324) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999399) (lf 12885426204) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 116007604027400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 7010510423617259749390) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957921293) (lf 1116998271643877440) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 837761893560336424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510288921) (lf 1071979318001647654) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 1062957274937262148) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1008885487811018768) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7600959372857044434988) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 8707601867903835865096) (lf 942183) (lf 942183)) (node (lf 3195187) (lf 882798990016872490) (lf 3195187) (lf 3195187))) (node (node (lf 88521357615247) (lf 10200924184) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15638012073) (lf 6272631652368769122316) (lf 15638012073) (lf 15638012073)) (lf 3178861))) (node (node (node (lf 1006706695) (lf 1116982328389730334) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1144050653250650140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085524113) (lf 1004407179904008204) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783975) (lf 87970862792724) (lf 17114783975) (lf 17114783975))) (node (node (lf 43432789811215) (lf 1008922875703066708) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920815357025861650) (lf 105564391079976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 761931) (lf 1098994318964588586) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 7674611236765148987428) (lf 3162383) (lf 3162383))) (node (node (lf 3691192343) (lf 8265006115321614434320) (lf 3691192343) (lf 3691192343)) (node (lf 1126002723126591642) (lf 9371900847131911159852) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315726437) (lf 74770817679368) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 855781789896474674) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454623) (lf 9150449835259330035736) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 9150485882748046737466) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 765688906225369100) (lf 15772246187) (lf 15772246187)) (lf 3424633))) (node (node (node (lf 79790579942186610048679940) (lf 1008913530458210348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 9371720695450234617886) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406084) (lf 1071979316391034894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833403) (lf 1062939682751217700) (lf 8523833403) (lf 8523833403))) (node (node (lf 927828394321764486) (lf 79167924437008) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16375906452) (lf 9150539916047970631720) (lf 16375906452) (lf 16375906452)) (node (lf 1728667) (lf 5460866824533992112136) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 1071946878650122276) (lf 3522841) (lf 3522841))) (node (node (lf 10330573028832560971784) (lf 819738698689249304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356211759) (lf 1008908577555300398) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 936856480001851452) (lf 3359055) (lf 3359055))) (node (node (lf 1466531) (lf 819747494782369820) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 123158187999296) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 882782497342455820) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 711647910458277904)))) (node (node (node (node (lf 1204363) (lf 864774695634100248) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 837769590141796380) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 139653010145376) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 747685508603494414) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 900827140340645946) (lf 2885804043) (lf 2885804043)) (node (lf 1062944631225090188) (lf 8265006123018195828766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023647) (lf 950373881590972452) (lf 2023647) (lf 2023647)) (node (lf 1148555360443678942) (lf 127554087092280) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 114908697043081) (lf 9371702673355143708688) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772715033) (lf 9371765739143089799212) (lf 31339772715033) (lf 31339772715033)) (node (lf 12986944728738600517712) (lf 765699906710355976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 1071947978161750054) (lf 3309863) (lf 3309863))) (node (node (lf 33537050976269) (lf 6715389545532692463640) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200686117047) (lf 1117005965339246638) (lf 140200686117047) (lf 140200686117047)) (node (lf 13282128667113555558440) (lf 8559955859918876213260) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 136350381572124) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 1144019866924613660) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1044957718224109576) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 801718803024461838) (lf 2007253) (lf 2007253))) (node (node (lf 9887652997286160605194) (lf 1008916280780783688) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1417385) (lf 1008898681950552104) (lf 1417385) (lf 1417385)) (node (lf 15101272277) (lf 116009885728810) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 1099005863165591656) (lf 3252619) (lf 3252619))) (node (node (lf 46730922074117) (lf 7084369458605781860368) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638576115755) (lf 9371846803936382615596) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925349) (lf 7674593206973476683784) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 1071950177185005610) (lf 3424567) (lf 3424567))) (node (node (lf 105014032031887) (lf 7084369463003828371480) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362575929) (lf 116560447045686) (lf 4362575929) (lf 4362575929)) (node (lf 7449976939) (lf 7010501415318493364236) (lf 7449976939) (lf 7449976939)) (lf 3309933))) (node (node (node (lf 11208302727) (lf 837761900606865448) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 7084306415907579953182) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 696403) (lf 1044957718492545036) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 765693304540315668) (lf 2039929) (lf 2039929))) (node (node (lf 81605370651179753903570950) (lf 1144037461594194016) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824083) (lf 9150449844055423057960) (lf 12550824083) (lf 12550824083)) (node (lf 614427) (lf 122608297689148) (lf 614427) (lf 614427)) (node (lf 3326223) (lf 801730897652367396) (lf 3326223) (lf 3326223))) (node (node (lf 10671562903) (lf 9150485859658302554128) (lf 10671562903) (lf 10671562903)) (node (lf 33539064438813) (lf 837769590141796398) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 855758700152324104) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 8560145031993947045938) (lf 3506497) (lf 3506497))) (node (node (lf 864779649745617040) (lf 123155503644696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 136351925076026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639370194860933164) (lf 8560054939110678544396) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3416479))) (node (node (node (lf 79791760605869320014209028) (lf 107214866432046) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59927477723179) (lf 1008893184392413214) (lf 59927477723179) (lf 59927477723179)) (node (lf 9003002017000365523092) (lf 116009886548010) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 91270203015206) (lf 2056379) (lf 2056379))) (node (node (lf 44531361898509) (lf 9663905808) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638441930791) (lf 819749693805674540) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956932425629850) (lf 6567671468958578475016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 9003056033251550101540) (lf 3473693) (lf 3473693))) (node (node (lf 720660063086346376) (lf 1116976278524887064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956079) (lf 12885426222) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 5460875833932270125068) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 1044949469739221052) (lf 3211601) (lf 3211601))) (node (node (lf 88255274378863047984037892) (lf 1008898681950502940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135164195684672269221896) (lf 9150512907644345892928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911055) (lf 1071933684510588940) (lf 16040911055) (lf 16040911055)) (lf 819734301515366416))))))
set_option maxRecDepth 524288 in
private def p27206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c1b346b79aaa187412e86270e6a0ee63ed87ca86cf349409080c686c734247f18d1b028e01941228fdd1ae60d8c6be846d0aca35646b183b91fde067c1b3874f0d7e1f3c31486650c2a35da1b1c065048a3f8c68d81471ab207c42bd820d001e012c1738d091aaa358c0cf813106720bec1dc82d10e6a1adc3a68363051209f46bc8d4d08371734137406580ca358a12ec13105a101960328d6d1fe635f412e833905ce355212ec1471a7e019412e8d4d1fc6346c35d8d09033e1cdc69f81471ab201946b682ff1fe635f42bd81eb1fc6346c0f8800f014e083468a822d04a20b9c02d8d771aaa106c09887428e6f07c46b6873704de17346bc828914091cde15782ad1fb11aee69f81471ab201946b682ff1fe635f42bd81eb1fc6346c0f8804b014a0834116825105ce35dc6aa858302620b4439b86bb0e36085c157826f0ba635ea12ec1471ab201946b683b91a7e0bfc7f98d7d0af607ac7f18d1b03e20a8419d825d1a12012c106822d04a20b9c6bb8d550b0604c410b87439fda0b4212ec19f013a09f41b1825d0be71c943a640659fe635f43a18d631af201946a6827f0b8234fc0f58fe31a3635641738d5502620bf419e82d10e721afc39485f304c501967f98d7d0e86358c2bd8d3f03d63f8c68d81471ab207c4032820d045a09441738d771aaa04c417e8c3b0132029c0528d151a12016c01a841b0e361aec35c8737001614e416a4c3b9a363554098858303d630ec61e826f04d6152c2eb85d3066e0d2c6bd82d10e6e1aec38d821708360ac402a8d15005204d425281c1086a03e2032cd7903e2003c025826f1a12174c14480651af51d0e6b18ff31afa15ec69f8fe31a36051c6ac81f10c2a18346bb8d171af608dc33387431a9a1734137800f014e02941068d151a120b1c0cf82b114211d0e7f98d7d1a7e07ac7f18d1b1ab20b9c6aa813105fa0cf4168832f0e6a1f6c3a14ff39a7e3f8c0a381f11ac63fcc6bb82510ae2083402586151fdd3fce6ac86650ab208dc2c18ff30b393fe61e580530afa0f727fbc46b08da35cc7fac3cb00a615f41ef4ff39ab219942ac8fe31a361eb435d87cd0c5211ac2368d731fe30f2c029857d07c13fbe6848d1b033e3fba392c7db0e493fbe6bc8289140d3fa62c1859c9fc7051c0f8804f1fc635e42bb820d04a20b941758d771aaa35f42ac8fe89fdb1c6c3ee87369fc7013c0a38d5903e23f8c68482e505d6358c6aa8d7d03de18742af8fe9041a14f429f85711aee199431287cb0d6e1c6439a8feb1a7e3fb41698337067a353405282709fdb0be41124feb83de08dc17e8fea9fd318740f78fed1ab13f8e7f18d4d009e0b941758d6305123fa27f6c22d048a094469f8d7705fa199431287cb0d6e1c6439a8feb8836002416a4fe99afa35540a38d5903e23fa4106824504a234fc6bb82fd0cca2c5c5a38651062a12543384fe9828e35640f8853d0a7e15c41038d77156608dc69f8fe7844e3f9600b826e9fc702741408fe31ac53f7e2678418828f3f7c6b9857d053235e46b182971a120a2c6a68209013a170413a8fe31a36051c6aa82e718763f9236ac7990da93f961e583dd07c21304375c50b08f5051e01a819f079602740f6833d0262098c39286b70dd6051c23583e09fc717040f682e505d635646aa8d7d067a157c30e82630e4a1ca435b86bf0e9a1f2c39c83650c4a0c741694fdf852e34241458d4d013a0a646bc85c103da358c13a85611fbe355419e8fd304c53f7e01c83c705ca0b9c68d8d7d033e11b406083d70da21d963ea87649fbb07c4029857d041917ce04f8d15013a34240878297013209a602580c880cb2c1443682a50562353468a8065014e09aa032c5d31af6175c61e8269160a3f742f98d3f055e35b41a48d551fc62c5c1d28fdf169201942f8843516813f8e17e8d589fc31eec699c7d50e2117ce2e985d7160a3f741348d7b0b9a35e42de854310da018c11582271fc235b4122824b1a6635dc2b185810bc21edc16482c70d6e03cc59687c308460dfc2f94fe180c63f7e1d180ef022e34927eecd7b187a345421c82b3168235b42f880db16920e9c5374fdb8bae02b41384fd99a2a35ec7ebc0a71fab174c1374fd38bc23f4639287db0f6d3f3e28384bf0a4d3f360f6805b054608626b8c7e30e05353e2ba868a81ef122c38387d90f2103d607a801701ed2636193831d065226324dfc321065626fa68bcd63077e3562689c0590b060862687cd131a1e345c1538d4e9a1f0acc1548d0e9a27352468982ab1ae13f2e28a85230d3e13e421a47738f921dca7e4c515099214a27d9c5171f653f1e052828d01893f162ea826e9f433e840e58fc3832a00a220dc5830435105620d849108293f061e584750af20f822e8c5590cc216822e7c5d10b9e13fa7dfc4cf03093ef626781868b4b1f7c3c345a38b4a14bc2d14fbb8f121f6437e4fb98a06068c28f8fb78df61f7c3ce4fb5883e10f27d9c3e708753ec634286a29f5f174c1394fad8a2612f40aa832903663eae0ba8fa98e061f8c377418989a2061a0bfc189092a05fa7d3c3f907a6112c1a8c7630fba1dfa1a7c35109fa0d3a7d2c5c10bbd3e8e2c085c30bed3e860b28193039528267d08a3106b628227d0c35d06c22c922f6c513031a3e722f3c5e70bda154a7cfc19703893e761bc8f9b82b206ba7ccc1e903fd) (q (ReplayFast.packedGroup 6 0x2cc63578b2f8d5a2d72595c495094e19ba535c64f0b4e19aa182d0a7060a29cc5358847108a146433f86af14ea193434f8b13a0762c0e306868c93430b6480343058cfe0e9c0cb835306aa07dc7eb830516062acc58d83190a3226845854b03860a19fc1d3819706a607dc7eb83550d5e2acc33f873b163a0c6428c8b0d13430ddc1088f0f1f963ec2182c67f074e1cec598830516651cee28c864d0d410c1633f8197074e0d4c0fb8fd716260b3c55984b51ffa0c8432289a102ae2cac37787e30e760c141088b02965705cc0ba8137027a01d45978b2b0e3b118c285863f0e393f5e32c8fd720a53ff61d385191ffa073416650a79692429c59646eb8c661baa853c6ad16894296258907a829b118c285814ca143057c28d81cd0386061c0c180e32141428e346866f0bd217948304ffb8c6a3fea850c1490109427e1088306a13b113c7d947e585721f94399c7c90e65426e7d481ae9faf1a141d2819721323f5c1aa50998a3605a40cb81caa12f142c3495095829600a2188c22706290c3e18784a70621424e282813d2123055480e508f8cb240fa846c4eb09da0d4a811c51b2045422e28a9084a06713b42729032a1130e9481247df8a2a41da042c085010200a23a5c5190cf219641cf86a08e7b0c0c1a2873d0fbe1d2a843c7e30e75421626585288f1b1f8c3c6848aa107194c32b8552a103145422a84c70a4941fe3f2877b8f921dea83ec07102e9349631f8d24a0f704f40b950798a2a402a83bc45b0a5541d62f48f9f8c7a1a2a23dc51b074e3e7a0a6c14d08f541ce229843aa0e31944337506f8b5a154c836c5e50cfa1a2a834c51b20d141ae25984470a3d41a61cc8f9e9ff7118c7fd4d5588c63552833c4fd0d1d1cfe3ec873ea0cb1e7c831c7d90de54186327864b0aa5417e284905d8cfe1a3a82dc6010869416628c83a1038a13f43505037a06e1c0a82bc6830d02154a82ac4670d021882829c5190d0a0e9c353505188c611ea385c75f0e1606c223bc46308ed413e0c7835d034941360d2904b8df61bc2800c18d02aa40040d740979f5205ca04ac095001a025a824c679208f142434750138b5a404a81dc64d0a3218ac31886792075411609e901588be4052821c2d9069d4106326903f8a3219e4350503d85b20d4a81dc69f207317e42fe8552a06f1f8c3cd50358a360e74819c169038940462689010a063065407181c2a03b12c422f901ca05f1e8c3d2875ea05b1944815c4cd0b6619ca3f0c7e30fc140a607e81a2a04f19440b4902585b20c4a811c3a302d23e7a7f6c3a51fd9405e28a9016a0430f9c20c501f8a260dcc0c881ae8f131f643c4501d88e605cc3c3c7870fbe1bc280dc6850c9a14641cd86a0a0331e1c3ef8704a02f1324805501588e61e243ec86fd0349404e32685190b4e154c34185f90d3d40460b18182a01f146433c864d0d3e17f42fc866f201b18ac31885528e171e9438546fb8fbe1bea805c5090a51402638187e30ead401e0b186590625401618e8e9ca00706342f69001834a3ffe38187e30df13ff60af8f9e9f9f14547e74ffb8a16130c23d4ff78c9a18e4261866e9fe712dc28f41ff807e07fa7eac0a51fa91c6603c87190fb61b1a7f7c5930b2212a27f6c6851fcf1964350454d8a9a150c02f82268deb1e9437a4fe58d3217d27f1c10f01893f6600680c69a9b0bfc2c38d4c8e87199c2ce40cf8596032e065800f019d1c463a187109fa713440c24fcb8b1e174c7f2822a8f77173413645e38e221f543dd85e29f83170c155809f04c135f62c6824b0d6d35ee24884931f951d463e287509aef19e43474d73813e0a8c1304d5983ee0c241124d558a0e11ea6a6c1e9045e0abc10b4d3f814e09ba692c50b0d1d0f5e1e383d69a37003407747698f321da268bc5550e1930f62c185a087d70fac0144c3b878e11b41ea4a058b7e177a3a7c7110faa1d3c1b247d1898212a233ac0511f8119b633684930ce91ebe3ea87ae8d9f1f7436747cf8e520ee47e647c180c609bc2a1822a8d731ae400547438faa1d3a0e0c1c101dd1cd62ea84fe8e4f1f343ee87ac8e3b130423d46f78fb61cd2362c6c50ded1a3634684eb0d291b0e03484a88d7f1d9c35dc7c50fa10f861e583e08c4f17040f6809d0c4d1ade03182268d6b088c11280170a8609ca313cfd304c1172636187c08aab1f6c38c43b98d7e1c721b3c5c104bd0d8e2e485cb09fd051e38d87dd0e4d01960a381f100ca09143a68d4d06c635b41b3820d001a088c1848d5507720cf46b143b9828e01943a68d4d048a0d8c6b681f106ce083400682270b1e35ec2e18223061235540258d09013a0be43a18fe31a36097439c8d630d7e09f4394826286c701943a186bb06c50d9e7f18d1b0af635f40a38065048a3f742b884151fee35646bb86650aaa14f43a68d4d0e8635cc01e83c703e20894113805500c6345404f86b706ce35b41848d5502621874005862707721ad235bc2f91fc6346c2bd8d7d028e01941228fdd0ae210547fb8d591aee19942aa874306c635b418486b68e9b09140f88737041a14f429f8fe68e8709140a381f103da07bc6a68d550e6e083429e853f044a0b641364737801a003c113854304dd1aee122814703e20cdc1b38d4d04da09ac29f800f04190d9e19d8d6286c7051c032824503e20d8c0078017041a14f4113436386c6) (ReplayFast.packedGroup 6 0x1c2a381c14d06ba063c28687030d5a29dc8698b0f163e3e748048fd68e17434c58f47038e060dd41b88b0e8e0743d41ae85030a1a12cc356887b10f20f043af87a50f4641ac28f892d0882439c5a8414d8d5a2ca2045cb2d060a2acc045848f09261c0c33c86a106da1c2c26384cf098243840a690e10a061abc4d68b2716aa0d7409e904f0ec343641e0470b95660c14596808b0e0619e4249848f0d3e1804350836d21261d848708b2f097e2c8c0c7835d215a1c2c4ce80751fda260c5aa499d96722cdc5368505027a143c80049839fda29c45848b4b01b63eb2385c99d134e260c287870a965f43845988a0916b2063c85391031fce29ca3b0c4cb16891c0e38184c7165d1c063b0870096632c9c3578b248e071c0c59890fd21f612fc870907b0d5626b459e901f16a941ee4d78b3f16ae407e03a8fed8a0a04f458ec16f2096413a381c4cb165d022e59683051566022c870870316663fb433c8b1d029b2c945048b59031e05347f390a6963b3fb433c90e10a1a1abc4d68b27096e063c1ae8b1d21be29d41b990f2963b0d7433c8fe7163a43e40ab875b0fb21bcc83d8d2516a91c0e5598b2d011643841828703218a424c7cd8b3b164a29cc4d584bb00ea05540ba8fa9203d431659890fb1f371424872470395662cb404590e1060a1c0c33c8fe71f3643141ae82cd20ee429c5ac50778a1241da493c075124d429e4d58b0b16360dc432290a6a18b42b45924703965a2d1c372c6ab1691022e596830515661b947f690c501162ccc5928a09031e05341938b58829b2ccc5928a7306e619e428c91032199022e33c850d0a061abc5938a7521be063c1ae8373169e43cc18c8b1d02c605345aa84ad21fe1c0c3f186f90f36413c28f8137088a0614045892aa20317942a950f3a1fe432638187e30eae0f02862d0a921922d1284dc6af168d3fb65978b338a124202597cb33165e2d62599c6af16651b965968305156643cc88085190dca2cec59e8b210a12402c29290a9064e063c1ae81d908a229b44938b370a260dcc7f646e5a2021464596830515664414284900b0a4a42a40ec845114de2d1c0c68513087e0c9c8838659218a1b947ce87030fc61d5c84d83c106ba2492372cb190dca248a862c3792189441e33c85190c221a7a882cab3060a2cb48798b44a207144c3008b0b169a1c2e06d870aa2032acc1828b2d21e6440459e86ab167d44065598b2d21f614542848525215210fc22d845114de2d1c355892d16a21b9606b86e4a1fb2c9c3558b28a1f72ccc5ac50f39662424e33c8f9b9f361abc59e4f9b8d5e43cc0c7835d220219642868b1d06de424c53a8f9b0e061f8c3cd90df21f9424e281850d21f61d7c3d287a320d643f4849892aa203146428686a10d3e0db430090fd0f361e8c3f187a50e061d7c87d8fe70d5e43fe53a8b0d169e036c0d850fd8966140c28686af0a3e11045a750fb8d5e43e65868b1d21ef0c647eb50f58d5a2cfa39cc7d50e7143ce3578b26a1e31934877c4d121a1403e268900ea1db16cc87450eb8ca219ca874c6350cd9439e0e6815f0a3603ac0e18193032a02140c450778a2a075483b46e580e61b9286fc5190c02433634f86a30cb20eaa262c4c502993f9e28d83a91fcd424e28d860101d61a7c25190728e77117c23843058e7614248588ab3165a433487083050e76142428a81ab0cfe439424984bf21be1a3c34886232126183434f5093935e424c5ab50df8e760c140d58509219a43945598b2d21c2437a872c5150a521494871c45b03bd438619383251359437e39d84bf0a1243341828b2d0cfe1a3c31186ab135a424c5aa50dd827a407286dc0730215436637d8758a19b1cec26585090a2a14a40ec82cc8dcb3ff408487710fb21b9284dc76d1ffa2d027f6c0d70e171c2c1e04b1587ca1002589c7770dc11cee5a290cd1fda1cec25684b7162a26a239dcfed165a1cec85e86ad10f218d416c82ef05e2013c10685770d191cee7f68b2d0cfe18d4356873b21361464326869f2196130c43988711625426e5ab8b158a1642c239dc305165a4334356818d1fda2acc31a85130cfe436428c864d0e761a7c1b690cb099a2c5418c8f9d02b21c0c3f186ef20f6206440d8b12962b144c58a899f00ea0c940aa909b02e943660c68513135e2c7c1928155027a025c7ce50cd9fda1344866887510ee435e31a90a2a02b141480a50d589a219ba866cfed219a2cb2869c65121a318d433750cf83e20bba866c4d10c6a1ab4337864d10f621e485150cb8c9a19ba85cc2ef21720bc27f6cab3060a063459690c916b20c9c28986ab16b614647f68b0b16360df41088f9d0c8a05644d0c7070e7e0c1a1d2c3a5134143268648b46829b18fc0a650c98d5e2cb2863c15502e543161be8afea187182434650c180de05d285fc51307263e6a85ec5191fd942ee22f813708e542e6027820ca16f144c1c78f9aa0b70f9c82d50b58df61b8a182c305215a29ba374c7610dd142ce83186e48eef1f8c3bb50b18cfe18d434750af8cfe40f2856d0ad03aa0b324d1c06f00e6268a856c5090a2a14ac20dc45b059905de0fa841a82df05dc242816ea1570e4484f50a98a12421628a81d12109429e0ab900784223f5c18390870ead1bae23186ea8907121424183069ffb166425c807307ca110c2004fd786ee0f02599c6ab16b5))) (q (q (ReplayFast.packedGroup 6 0x16943ce851e884f121c21346758b66106420a84a30cea2062866c38503222ce2862c50920f5430e37d81a2a17719fc34850ad82ae0c8c85250ab87520712853c38d06091de68318778a13302840645093894e07127d7c5b50cd910061f280d708021de2385cfaf08e510063858400a0f7131c2945073843e196c2ca46a7808e02422dcc65907521a9a2d8c66d0b7216c41ee4fa79f4e05ba837c05d012141ae1d390658d0a1a8282dc6a10d3e0db42f781b3085241563bd8708a08b188c85d47738092031232ac65505ba1882245c48b0ee61002819c41d0bf610d2818c7a90f59407e0cb81ca90d71ddc21547798e0e1de443545cfa1061a7a219c5cf08661082809ca6b01161a3a808c157064605d2805c3e5084d401e02383daa00313242924fff9ffe06b27f9c4bf20f135f60b280289a7f34fc319850b1af934fe3198d3e9fdb070c0cb83ac90e71694385906308e605c4311848710e53f96284852a9fb713242964fd789be109a7eac55d1f313f2e0b281349f8b11fc7fc82f69f83176c3464fbb8cf21a8a7dcc5091f6b131c2924fb18ade0f727d7c78702e13eb628384bf0a493e9e33184729f4318047cec6790d3d35f6261866d08ee41442d88d129ae711dc828814f07b934fe2dc866c9a2701441ee4b558a1611da439c87308012d36045869e969715bc1ec481b863e206a435c50f10d52cf61e38fa6937f144c80047eb8a0a41123f1c51b1f411f762868fb88fb7192485547d98b023f92313c2810c4d1f5e227905a8fab145c83947cd8a1a41aa0ffc56903fd1eee0f987ba8d6b07d435a47c183ea1f023e4c55714091f1e0fa87ba8f8b07ac6b947c383ea3f2a12ec327137d07be0f7825c8f7308e4689436783da0d9a39bc1f50e6d09b60f9826c8363144c0d8421583d6085216ac1ef05a90b4e0f782d285af07bc16b42d183de0b4210cc1eb0431085e0f5821684c307b4130426383da098a12fc1ed04bd0f4e1e383d287ab0f1c1ea41fd83d207f2101c1e90405109e287842688e7117c239446f88be11ba0dac513036906b628981ac8367144c0d9469b8a221a6a216c50f085910ae287842a8853143c214420183d208020fdc1e903f51af63ea86bc8e8b1f543a246b98fba1ae23dac7dd0f991d8e3ee87628e1f1f7438747a98fba1ee2373c7c90dcd1e3e3ec878e8e471f6439147998fb21f5a271c7e309c51d263f187488e631f8c39847558eaa1faa3cbc7550f8d1e563aa87b48f071d543c1476b8eaa1daa36ec7990db91b2e3cc86ca8e8f1f143a346ed8f8a1bb229dc7db0a751e4e3ed87c28daf1f6c36b453b8f5214ea271c79709c5122e3c9848a8f231e54245478f8f22122a360c78f0915002e360800a8d7b1af40054b3b8b06086e0f5821a967305640d7c513035d147e286851e966f13448754b3183ba1f7a597c51920152c9e0f68fc0963b07d469f46b783e61ada585c1f51fa92c260fa8fc494e714647d84a718a2e3ed2536c1f51f5d0f661e583d887bf0f2c1ef462188ce188209ac469026908360f8820c845307cc114422b83e608aa135c1f504d514ae28a852a8a53145429445278a2a149a292c5150a49089e0f98226844b07cc112422383e6088a23fc46308fd11e6231847888fb118c23e4421879e10821edc3cb07b50f761e583dc886f145c21b452d8a2a14b21f8c3cd07e109ce0fa8272935b07d4136427183ea09c2137c1f504dd10e628b8438886b145c21a443b8a2e10ea21ec51708791a9e28c86a68d3f146434f46a38a321a8a171c1f705c5072628d81c88387146c0e141c58a3607120e3c51b038d1a8628c86a08d4b146435249a3874642624cfc65320a926760f98d7c930707d47ed474d85161d32439c5970cd919be337866d14d6192c83746818d061a042fe901310e3403433641cb8a36072a1f4c3e9095121ae0d684df084d206e0ab84b70a1a05d48328ff2903313343f2c5b30cd51e96020808e8f470ea481947718cf23f9a3afc5e52105162e2c585ba8d2b17a431e86948e07146c81840e381c6039c01446eb82be11ea20dc1d120450c162898155035d0536282813d209d022e33e867b0aa502065968ab301160204268814d064a26920a6c08b010213442618b2d09922acc18284cd083605345918ab30956130c26684d10cf2124c247869f0a060d742fc85fd031e1bac38186f28e171f643b8447188be04f48278fbb08e11c0e311900d10e2411440c46f3a18619b220dcb3b164a2d4c4d58075064a3fb20a6c14d064a1ab44d7414d829a1ab483d40818116106c04046eb903621cc80f886a8837193486843118bd24402040c08121da022a040c08b165a0c14559808108360c443758b49165a0dd45a28f9b165a2acc045841b20ee434c1ae892913460f043ad87d90de62c5c4d28b3502ae12ec0ba46eb860a2c8a188c3110299106e18c832521a6267a188c5030d5a2cfc4d7907b00ea1bac09b8b1c8103022c5968ab301020c648698b1681032d245598305165a022c3818b2306ba0dd40408ab321a60c4428a850908361492188ca7316162c6c3248159200d02065968ab3060a022c3818b2321520dd433b82cd039a21dc43a90e7169a2d6c0af8ab3161617c43858651031219cc33790110102169c17483108e172c2c5ad85110a360eb458d81c90c92084406887e50d351c0e38183190d5a) (ReplayFast.packedGroup 6 0x45cc7a3827d1c0d45ce13f82891bb545c67b98f35050237d28b7c17b011d45b600d801d210545ae33c860d0d4545a62bb820ca2cf0cf419f8f148bbb155c2ee51658046420a40cc4ad1031458e3338dea9e8b3d1419f83391e753d167b8833d1e89458637487a6a2bf073c0e2515d83b641e28adca2d22b302dc4a551579b4a09dc6d04fb7816e25026a7c2871da518ee285863b1a9e11da448cfb7034d223e447889120713b8e2e989ac9bd3455c771827b04f237a2771cee3050236e28abcf271d9e0a1c6ea4b258026005484141a9964a02dc4a641a18342136c0d451558a1617a431d868aa29710a426b851ea28f1a8c352865720ad21162db8844a28b013405080c6a2870d3c1a9819b04dd430e8618704a27712f40b950ed89d613b41aa441f883e00a27e1c43b0872129427d81ca81c743b407190ed0392071c0b38fc2a267028407951318b3e44b63ca8716a243065c0e35109892a129420b40e987de03a421b51018d522602876c19302ca07127e5c1931f9502d61cc81c6801702d400550dd8b3e01e485fc6cb0f6542be33f90938bd61a42848c4c72211416633f835290f7055c43d4d7d82ce35f204bc13d0962063404b4529a12214a4249849520b1424627684eb0742424c80ec3a10d41122e28783e509153ea6282815721b935de0c68304979317ac3464b5987ca03da0dad13b0369025e0ac809716712c865bb86a916f52c6e58d8b21072a0e2c5424b2194f20e345af4b1b96320e1c1c98a7a96330e3c1c1839115312c4628090909607055404b830494d701441f049ab8a0211ca4d3c08b0e2315b48a2436b83fa1c441b5492b8a3614641da492782ae05ca492c6430c8a2f22491c00f04dd21ee0aa8a8c908f11442954295852a05da422c3e7089e1062302c60516851dae33684a30c6e106489084108c0b18144d2470b88a2269a302cb2d0c0a075c0ee8a070ed629bc5998509108a24ac423870b21d9211e0aa84b1027a188c82e8879124a2c84038884690f305544d587070cc6418c852484582aa1d2c258813d125a2cfc81480710c4605c482e86ef1ae244c23b5c1d703ba1dac4228a6f0a120554491862320ba2d1c33190a50dde35c44d590bf162121160eb8a6f0a1240043b581dd1246188c33686130d191dae28481d703ba1dac53781551f5240a43118845229635dc58f48459aee2d723b5c50903ae197c2649001108a1dac814862314d619b486585ad0c2621e443d91008e1712c409e850502aa40a4493870a924704f428284b108e61e146b89029217e248a57fc393072a2bfa302c605134926a62768875872e42ba435c5a70cd918163028b45224e44b2423c1710dde35c453789ab16451e7e0ab8b168c0b281c3028b2d0f3e211c3a5912f16b5211e09e8505108e21dc43a8b1b16b22d6c0ab83230c8a42b433c901d0dde188c843868d0bd21d7c81f869f06da40e418182cf133d211e09e850522a226a4423848702ae2c7c33c83a10d462bfc58185ef0c02188c58c8473088a03644358784908f141409e89a9108e1c2c03790ed858e2aca423c847074244ba423c62316062c7c5ae8323108d2c0e33c8b030d4526a60e987f90ff626a44969147203a0e8481f86230ebe1a32423c13d0a0a4074311868d169221b4437875f207d1e7e3cf887710ea44cc5ad479f965a281c302813d0a0a211c0e99143125a1e7c8768b3e908f4544596484594ee211442391328f3f01c43e684470f3d454e26685b30821454616581e08d03193435086810d49453e26490d2925724ac8148623229a2d1a495c18d096204f4282892b229a188c23987851ae20c141ca8920a29b1324838502982aa0634258813d0a0a1c2c23987850f1635c438090290359138e27186f8a297055409e8505064642b480e86ef0c4635c482e90cd1aee2ca27d4c13d0a0a451c496901d0cf23ea22c4c5090b113ea6311868e8ed714240ee87f90ff624ac496858989921622059cfa9217d002e05983d30ed6002a8a4c0a700511f0605387c0a28f248c191892aa28b15ac3465143874241028a0c39d032e268c16c834f06a6029c584513f8ba609ba812c5090cfe4094348913d8c2e149289dd055085544e62748524a24f18d4893868ca26f40fc35186530ebe40e489ac63d0d1944ce33c903b0c9a1bcc34f51318e962ca40c8830507122c3a439d06302e11e7e3ce88730f3d430619590c0a25f2d24896c6a9168d44ae052826ea253421c37747a580be1e92893c6150cd944963af9123a0721a7a890c04707c1447e1e784fea23b140428f511b8c0210d288ccd710f361f3288bc4910869429e311905c8b1319e4326869f219619cc34886310c5616248535115871e03540d95025892a124c1cb9024a227065c85751119ae226aa853c5c70aa52d4e34283529357064485349a982ae055449181d314cd181630289a9096e2d4a302c4b1095a26aa301c6050c06154a076c19501da070a85fc18d217d443e0c681ae87e30fc42544427884e06b2886cd710361442e2bc83d8a21316dc22a8418a20f17a41ee510589461062881c3e708694406045868a8ebf17a43af46218c9618820c0c493094e060287fc4a7030543f62da90e8a1f715e41ef50f989a216d433950f58cfe1a4a81bd0370a3d43ce044817ea1d719e4873c64d0d3d43860448186a1bf1dec3d0481988e6)) (q (ReplayFast.packedGroup 6 0x8f46474caf995e336c1198c96a3c7012c8b451e18a7e08328efc04d07c147768e58200a3b715c48ecc04b041930be11d822f185d475e6278283192d320628c851b0e9a31be64083b294c70edc8d08a63022e31bc1df8c7098f7311c63d8283190d475608b80f4a3a7163411251b18d5a2be2531d19f076e46c453191a095e70ba43474a638a2e145428d82c914c61ab45308af301b62afa8d8c3b709de13948d0812722d646c427784e5185a185434851d183220c12129c57104a545ae28a84a10a36123c8b5425384a64726022820c986b4724143828319cd30b66168c35192d473e38a86cb00ed30d661a823f19b5473603c91cb8d961c528e4cc9b0512329a207c40f0125471e31f83e0a38b18bc2a951c39492292c8e0c6a9149946fe4828907237b1aa44814fd19fa23e92656ca3b147a1aa451f46278ac2189a114c05f0451320624f84a1062e0c548d38f5e95472e145c486a9170d2a467d28fd1164d2a0e28c851b15062a445518b7098eb163c1124c6d87863202620c22d19ba08f411d8cf1236a3102614c22d18de319c11e823b18ea46d46144c6998d20ac41528c6c98d331a41558caca31f127c2508316a307018c1114a9195222a0e8c78a829523146428d8b7115220e545ea4b718a32146c5c48b71187e460a8ddcb8101ae24c28c1cb6114fa0dec53c4b6187020e4c5b04a838a32146c5418b7b070229ea541c5190a360dcc1ba8a82a07b146428d8b1b1506460c5b74fa3884a3e8a61fc4f109de40f2616cc2d048208ec6524c2d987e08f4616519b8b1a466a8dcc05f044d46de02f8222a36b017c8d9c58d044d46c6175868ea35f13bc272909294c7145c28c851b14c62bd406d8ac28e9f1d3c78351ad8d5227fa8d4c0fd00ae01da52dc51b2352296c52c8393156946a628c851b14c646a456151ab94b6298c8d4c38f1599296e1ca839114b5460655f8ac30d522b0252ec519230229741ca838915a5297628c851b14c60e2c52e4d179a2e46128d3c5190a360d241d851a58ace468e30e8624a343145428d81e4a33f321c1df8c84a33b13c4277849f0a32128428d8353062a0eca8cdc227003a154a8ccc22106292dc628c851b16e229f41c68b88a2fb01648be4aa387120e2c55151978b1e089a8cac5170a36045407a519385fe085a8c8c2a7013e09828c7c5190a360dfc1be83711531463602c821aa3170ff42cf51899a2e07f28c3c5810b3d461602d82b122f93d7e28c851b1ebe0eca8c1c38516f5460628c851b156e2b0c1c68a58a2ff043c07a517d8b0e08627afcf5f07612dd628b85190a362a0c5d080d712752c6e28c851b163524be28b851b14f62dd406b892ea2f7145c28c91798ba6163c3035177814e29b28bac18d0a06068a8b5c18503c5459e3cd911c9ebf13c42778f5ea23b12b488e4f5f85b20d5a7abc2e70d253c9627784e50d213c462cf8f0f8f2a1c82785c58f0d6d3c1e01b81fa9e0b145c28d80a700c603e2770c4d10ce529a61c5839514d13b3e177847505d93b2e0188f989d8b01a403184369bd317341478b1c8bc7158c2f18db9806e3e626adc8c7118a00a26a0c4c30a1618cc23b4d358bfe0fb421a487d881615bc02383de90c719142cc866885230a4402580cc906308441c88f0e85771d2c33c903f0ca620c415d8dd50a82008c013854b002a45ac34882c705820334106826f21da0b8c6f4886e90bf217c7738ecb046a34d242fc85f045e08ec6a0485f9ab608c4788485d912e20a441e8fa911b1200625e8505027a11cc3c586c50e0242b40d180b71001216e28583e085770b2c33c86a30c1e216c15d81f503e2004c01081f7106203246dc886c90b720c478581f503ee0d3c0f881f310b63c1c7678edf1dc23b141508f0510f9216e0fa81f7069e1d2c42e885f10b6410443181f71062199c7ab485b8706216a783cf0b03e607dc1198f069e1707d40fb834f03e63c2c7ac8f5f1e4a0cec150887ca2cb15d42bc868c9a37346c0634f21864208446e540cf8582033a6eacdbd207e1d7c89a4db99b72459479082831ba9459613b82791bc936e67678edf04fa36e276dcedb1de209e46fc4edb84fa09dc6e04ed79e7237741418ed69bc30bdc09982e29b7b40fc329867920721a8a6a7cde11a9e376413d8dbc9a9f0a046a74de19bfa3bd413c8f3c9b8b371413e82831db537166f082771b893ede063829e9e0f08f47834f059dc20cec7674dc98542097a447c2811f0121a6007801f02a1219e006801902a120c633c86a30c1a19e416082cf207e194c35186910d1a423431e886910ce0b0433c86910e9640fc35188310d1a0b3c846863d22ca3c144474869858219e4348874b207e1a8c418868d059e423431e82cb019645948b88dc922b6223c19f833910d23cf414382451da5372616086790d221d2c81f86a310621a34167908d0c7a0b2c06591651b923c1616388689b93374c6e4827f1b99223e8b38f0506723c0a434c657044920c633c82c1059e40fc32986a30e9621a4180916b0d221a34846863d22ca17e444782cb06720cfc06591751bb207c458b8fb71062420a8bac0cb067e0ce46ec8f3d1da60a1c58b517380460054066516583ea174c8b2827090d30b0416786790d461d2c8b58691211a3b8c16580cb22e245cc58b82fd1ec5219e4338869207145ce58b82fd16460cf47955171a2e2) (ReplayFast.packedGroup 6 0xb8a2f1c2870bc5218e19088629647456c5914c5f897a43025b0c39516c1315e021916e9033140440c4c4f82b24452625c4bd20210d0e2bc83428f4b09243d24c4782be457a148c0a50521310e053826a988313248654c3382d242aa3ebc3a322251eee28c87d683ff07a40ff428f851e1eea617c28f0f8d2f560af8bd4985b132c8ae452983ae14a2615c509200130a633f8d24984f0b844cf441f887610e41f7841e97ab073c83447d188c61f42219c4ff015210ca5e9c65921112e860cb81c2830f07340af81870e0602125bac6350d192dc625f850708ed2d7600a8541169f093c1064b2989fa1a4258fcedb1dad1e168888784963707e46a782851b890d2e1a584fe9633199c76c4a658a3211941e6865914c92c2e33f84fe960f230c22088bc91c7114c57948b991721abc35688e2917322e4580c6a911752bfe70786611c192bce1e783cd22352a3e1e583cd22a52246280889122392a0e26890d294eb094485c4a6984a2476a533c18f0fd529960b184a894c70e8415d4a5f8796350252ec169062d24be26890ca924309443364475865244ea1a1c47507bd0d061a184e106811fae25887ea89e3132c59744e5814e44fa250c00d002e032224fc04d093b15d41f042dd97aa2f443548bd2852b13c42778295093a0db41aa8a83058e46bc24e84f109de0a541b68355150624848c78a5f03e6127c250831305ba299c52e84e5185224bc65e8c930476330411e8c33199a15342b5919a925f13c4277836d06aa29741538a6300be089c2c68a6504ee0cec13e892f023a312a532ccd919c608f464d4a63985a298c13b8c3904763362531cc9b04fe185465344e5893a13c4277829506da0d5452e91af1242463c24f84a10626299c2728a5b05ce298c657820c94c7012c0228a6314ca29a41208cd904fa313a534cc2704fa30e2532cc5f04fa338a531cc33199a090465e4a5f8a2e146c8ca80f5058a29743a786b7133a14f41068c2c9243146428d8b1b207a2a3c58c838917651d3e28b851b001a003c07c449d852a298c24e82950e9e3d7c1e1892118de3192490c921188e09f46434921a35e145c28d8c65190a465407a8c2b058a2acc12082351916267463e474f8a2e146c63980f5022e322224ec74f052a46bc490849d14be0aac531ccc518da3d7a52fccd519d20a8c13e827704fe32dc6318ca919e609148f1492194c6127c24790d10a32145449082cb1545248628b85150a362dd449086a914fe24dc06b8b9c9243145c28d8b9f1502035c49c474f852a298c8d785170a362cb43a78b0714ca035c16589208e9f034428b849f0a32123c24e874f055631a465e8a5f0ce633343338b4f0be22d7252fc58d0496296c1138ab31926017c11d8c328e9f33541518cb70e9e296c1258ca918822aca52dc58d048a15c4106800d044d1d3e66e8517093e146c2478cf10ce6199c5a780db14e912763068f24852b298c8d784ef052a3c946f485cd0c1a26b48a1826f066e30fc1708017001e008c052849d14b6327466f8c7319de315c1418a5f056232cc111822d0e9d297e3068cef0a2e2c1c212861719d5296e8d78f250c1a17344d6829509de450c170826f001e008c24e80a51bd2299c5348a5b18ce0a0c6214a5b9e4a18348d785cd04de02944d6829509de450c170800f004612745338a6914be0acc52d4a5f98c60a0c6544a5b852a299c8d78f250c1a17344d684ef22860b84137800f004612740528017187e297c28b85190d322dd45d082c5084a31ec52d8223024e04ac6308c2f194112762bb849d04a20832534c60d1bd231c46748a690d32145c28c8b7517421094643812b19c129a615982ad19d245ec6584a67a35e146428d8a6714ca2c3c57f838d187e2c02533d1af0a32146c5798a7714ce30fc5344af3a35e14641ca8389071e2ca461f8b1e951f146428d903d16322c6c5474a678a32146c53b8a650722299a52fc295235e297c5798b0b18de298c6448c8d18ca0acc5b84af394be46bc5318b2d052a13c42778af306a60b8463b85cd04de008c3068615093a31ea5ffc5f117fd12762e681f5093a127c3a685770b2a154a63bc4e5235e298c59684ef1eae30d2579d1af14c62bcc5964a5fa35e298c59682952342048452f8af3950626b462b8cdf0b9a0a246764a5fa342049c14a84f109de13941a98af322d524ae13589ad001e478214ac5190a360a541e183b1234e467414a83c3234e146c28c83b3235e298c59681f51e0a1d348bd82ef234204840938c350b9a09bc0118a5f125618546164a5f8ae6087c8e2492b8a2e146428d8ad914be2b8455c80db0be231da14acf25052a1d348d7892b14c61f1c2e6826f002e02941118397233d31868eb8cd8852b13bc2728691235e24ac14a85cd04de003c6479169235e31ec5594c35986a314c625828518c131be28b851b22fd0a5627280a5052a47aa495c92b058e3202495c5190a3624ac1638c6e925709248f68309069224aa8f6c4a1091e061c8d784ef05da3c942e6826f001e007c6928150a3d713bc348519f98f62cb2531ca63233d47a6052829499a307dc0fa835699833344660827b19cd334613b828519a11ee60f587b8a3cf0b641d947a5823a1e928f2c05f011d44b62a1826e99b744b42ce4cb583ea09c42a58028995f15dc3494c8f8c2a45a46578c8f194a08bc65a4c8f846e)))) (q (q (q (ReplayFast.packedGroup 6 0xf9425e848b0f22199c36283ea8d2b19e428490490d221a54317912487370e6c15d51fd849646ca8fdc5090cf2335434851f9899234862848d20a3ef075c80b51f58ebe18347ce506589a2435a219c3a720ca1a8c25384990866407a8f9c50921613a5e034822682e7055c19181729caf420c7ce4e238bd62dd2690c6350cdd18de31b856b0cd90b1674d82c51cda0a1413b82831d423a248f48da6858b34841628da7033e0a2472b8ea1009e15dc163820c858b012c8f9820d048a0b1473e90991f8e388c1518e889a43348472b819f1b4e012c8f9820d058a032a690c04f05d63a8c8f9820d05ca091412782511d2e39f46908e9f0c3a1ee42ac871b0f6a198431251f38a7e15dc750827f05123a248958da6a2230d7488847cf8f9e1f128f8c58d0d6d1afe2b286bea3df15bc1ef51918b8246428f6c3f907a51afe2368c3b0d7e18a28f5c4250891479e09280ca9fdb058c26783e8940b158c50242638b82098a502c285140a080e7f082029a2f345c10043b39fda0eca051c0c50146070a8efc017001e024a6e2c017001e023a6a7cd4f1b8a0a2413f8db685ab187416a51d7813e2c9c07086dd0e5947162ae8200a32b0bf48ca4fb5845e0802003c219000e0982493c31b124d06ce0ac81b288af115c7da507d83b2422a1f5c4bb20f9020e26783eb0052020c20951a780ba44ca0c9c193038546860ed908aa33f05840e680e70385050e09881428193008c00a80c8a2eb14042818a469fff06347ff9174a33b029c1395161a2c2041a8cdc3a7032e419453984a709ca072a8cac5550dee463429b82d4a0ff41fc215518b80ae00b407e807890f3155c2c1918a8f0b075486245d58962141443c8785221909c62ea8270a31f0e741e242b984220ae28a9c64f0c96154c8069152a2ff1804875517b802e089a05cc035033e02e205ec09b01790fc67f783f0a2d317544d64fbd82be073c7de44278eee35c4213503d8a1619e434544e18c8a0c8481e4489a17a196413985d50d3d121e25281c2885b06cc0d884870912137c270842d20fe1a6a352c44522d212043cd86a4a2df1a1434f425f8b860aa412f511b805a155c850c3fb07a50d9e13f83669fb7116c7ed4187a142064c0c345d78bae09ba581c13d16051dee09e89be8d4b06cc0d884850d491206384911b0ef61204215438981aa0e22431c4b910c526ae25689aa80ff043403f4cb78bae32da33ac4cd0ce92cf60198b3c8b5716ac335516b898618cc8384b9f81ae03545cf516786f20df45b650e7888a45a48b3505b8d0a439a214c6a106da035c2228429090a120482d84df036945a62228fd6a2cb036c214515f923a01c4573453b8a7618928a5c0db22951f6e18f87daa2bb01bc8ae481b80ea206a8aec31f02e9456e00e8023079a03bc21b51538b5a19b27ebc7771ae2035c0d981b1090e3f5a884c08d0b6e133c8848184a2970df40d9511f88ca447a63dc1f718f53efe0418fbea287055423a49bd865226f289dc5b70821437e3b187ac89b701c40844389871244ea15bc1b1056e1ccc38444298d3e1a842f7836d223606c426d84df0a3e437c21446a589b6147a1cfc659073e1a92213c0d7084d44ee12d82b6a2371c246b8877b0f36452a88ac4532235444e1f687d4933f267c81c511186be2cb2886c13d08e51306828847f09823fe287fcadd0d522b82870c27b1d150d0e02883429ec30de47b050d9892210da3dec7510f7943063cb8720826b052409a47df8a121f7a859c63f1aa942ae0fb81f5069d427e8b283e0a12f18fc84b4c7d8a1631f2844c69f184e40e281ec159071e427a810c5750ae611da4d0c159071e42dc10889a0809301240a84fab82aa3eac0d6501180ba00a27e2d0d9034d06660188200826b066409a44d789ae069a7d8c087029605fa29dc53b0f953d861be8b5e99bb07dc66e497592ea08144b94f5f816e069a7abc06301dd3c9e6bd860108a213a4275843509461a7a792c32916053c168868756973b18045ce4845811a21121f4c65b07d1308e2628c229db70c9c18e8ac887b315d41ec4ed78cf20eac3504ecf8c7a4712707c4511f5937861468f289aab12fc6aa43eb879a0faa5a8c45116a135ee3008451108e35ec2924cf38cb21a7a678c7b900b21c62677c38106fa2eaa676c35723ce0d52675c679212533a61be837316ed19762a3854f0cba31b2670c4cf0125337e02e80ee99bb07c47674cd58c161a7a666d0b3021133166f082ee99830bac7fc8b70997b088c11280671fdd32de0568272996717341384cb199620e341c28bca99632fa41c98bae98fb18fc63e4407880e3ec2217c42f09fd32a624984950625087624a8493062a319410e4ca780ba023a64ec57b052e476264dc57923bd324e32c86a4991f323c1c6839516ed323e5f48389175532362298438991719e4348421d843a00a2644c0d5020d321e30086790d3e1d7c3484c858492320602f809298fb41442608fc498f707c41764c7781aa06c2639c25b068d31c6006800f01dd1136263844d204131be6378f471ec20cf47b94c6f98de3cf419c8f2698df0cfc19d8f5a98db0f3423284a8826b0b7c09a415d8a7e150c2dd413582ba04d2634c48d0936060a633c49321fd31960fb81f30629318e20c84130ade0f8203fc05d0082024a03ec07d000201fa630c16321c1187e17b82ed0c3e) (ReplayFast.packedGroup 6 0x1892114c6650ac2090431287270b45001674485db21c239ac3b383f318763a342b08c3d1f823a5413a84db0096476c1068e910a7a19943148e5505ca3a1c30e86250f961f4c2aa86f70ed23fac73d83d3000a00cc16a8d1f05f208a2314d1db1d2200f43144fc184ea15ec106804b09b530f661d8e8d0ece0fcc8708e6b045a093c1228d1f1cf600cc02c92391f8130ee8708e6b04ea15f461d8b4f1a3d30ee74490e11cd609d47ee822d0ece0fcc61d8e9505d60b9c72a8e87005e05b409882451cf601648d14c3ba1c239ac13a8fdd1876091473d4c3b8abe438473582751fba08b43b383f300b230ec72a802f02da01ec366879504a23a443328c3c9e1f04c48ca4c3b8abe438473582751fba08b43b383f305ca3a1c17e82511d2219942c18f0f16751d9e8708e6b246e4384735876704a23a441228e7b0b0648d468f80591d1208b401983fb18763a5491cc2eb05ce3954743816d0262468e03d91950d8d30ee1fd85570cca0f542d08e550f5a0b943da91a31d0d1d9e8708e6b0bb609d43b38e9123b6136a3b3d0e11cd6176c3b382eb0d191d9e91a8d1f21c239ac13a8fdd1d1a0fec01985db1caa18a426d46e380b2160c11c821a8c533f747468561193a3a542368c3b0ece1aec3718628a46f3fe47465235a1c239ac13a80450bb6093c26d91df823a477c0625233824a11d2918c16d1d113f8e0508fe289b7136c6d48da504fe36c2917ce6b1cee09fc73745378ace0fec11f81990e261c5c35d87950c4a14dc2d04ffd9ffa438614290e09ffb3a4c13b8eac9e4b032c6d44ebf8b06394223ec4c109b611f413a8577169e347c13e8d22969f01145a7447d88fa13023aec10312b913062608e6b05063a2a260c27d04f239ba23ec27508fa3fc4260865f1ffa09f426d8ea70aee3afc02782eb041a3ac4172822d048a09442b28e990eba39fc7928ea29d7f3ff413e806d1cb21d740bf8ebea43f168485f807a9ffb11f47f88e8d1ffa3a542b284db0aee130432f82750eba487c027820d05ca08b412282511d0e39ec7488f258b060bf41fd8f24a43f1d74745806d1caa05fc90f4ffd9d1601b491744c180da13047458ffd1d2a48be1758e5502fe1d7490fc19f02da25ea7fec4c11d12136c26086151d2219942d844c189b609f430a85b109823aaa792d18d1e1f3c3c2d04ebf82da248647680b712f511f631f847c8983199c3ae447d84ea130426d847d0b63259c05b8a4a88fb130c490847d1fba014c2d849218aee013c490820c8983130413a804f09b615dc10682510eba3a8c3328e9504fa3ac2751ce9104fa3aaa3aece8904fa3a6a260c50b09811b8e3328e8889b7136c749827d1d59136e14482811d15135e26b8ea30cce3afa26bc6630cc23a7a23ac27501950626044818886e7293423a8aab09b6278c3578c1f0a12132c83e852516661d744b4843f08a2303c60a8427169217ac85d8be106e63f5c3b68ffd057e2bc2213c0d7031a02dc08386e10dc6109c37d84d68ebb0d8491c44db88ea2aac0c684bd09b63c941be8b9889b7136c9194475a46611d483b896888eb487c5a4923513c6293426d84750eba0ca405b81a10dfa418c917521f9732142423a8371246d1d769188bc506ee2e6223ac47512d21abc83b8c1e88eb11d45cc44db827a487a23ad23513c629343578c1f24761d643ae86fb0dce11d45f0814d18363eb421f845108aa305460780d909b511d691a89e3149a1abc60f923b0eb6418c23a81570fae2f12917d22f02dd48ee91a89e3065229343578c1f0a12488c1e0923996920d7491bd0af17c148d685492338d5e307a918c35d0fae2f8223ac329214a11d490fd21f183548be0388b33181d31ce1ad8c72a36346c457e522d80c603ca915cc3309fa3f9a2dccc3309fa16e2914c1e703ca057c80f409786f20c6c04b52278a0a04f41b9835d137d43261b9831d21924332912c3e5088610aa121c2110485195633d8654a4470d841e0473b827a1cea620c63518814856282910ca0a313242838fad0c72414423b814f2429488631f8b70a43f04dc859506983ae41a424a9216a43b005c063521b8a0a04f40d152198c46417a90bc1d720f1402e221900a89c71444282845f031e053433b84e2a42b101c336521383b2405a2f3c5e716e9021e0438184a4230354907c3950361434625390d098ef0df463b520d8946104a905c38b0be219dc34d520983ee07cc18750a18ab64282903c1970d0a0e9c1aa52058a6e086a003c5870b860a9400345358aaa1c947e685350f89394e79d8f1b05463922728c2191e1e167268ace531a2a0fec7284f61874e41025afc63f0a1642cc5b8868d029e15d484083dc950b0de41b98bb094f707dc0fa835894f3057c0e145498a920b8a217c42f14f62a141b88a7894f70dbc1bb8a7a885f0dcc7b041998ace0662180c33f05420c045af41bf837e10ba813c5090a491e461d190268e03117c0a687010f21422e284908aa40742f48b48ee30d3d48060ca81c28dd70bac37551ff80220b8a7c4c6671f11475611d82351d9144d678c822f1de13e263318f888dd705fc16382c1239118b62f491348bf717ec88141b587ca110c06b81b48adb3b842b6892e8c43073437542e18c5a0b843105125837a475286fc7470f610f56017855907f611b41ea90df0b4136e62b182871b7102d60eb80b48917)) (q (ReplayFast.packedGroup 6 0xbd443b820510c1236e1e58d4111b52c161e58d4111b12b061d4904095770c6c8254639879618e45b84a778cfe146c0cb911e94bf0f2c9104a0b9ffa48ba4dbc6510a3605a463649b58a12424a4d7c4f509de12a24d3c5bf0ac6177c7f08eca9317173458e4929877a301a492cdbb1bae09ec6f8486da2c2147a3fcc35f1ebd1e7e2768b288eeb19fc3ba4779934e1a423bad08d0d211db605b89688e7b37cc385c6671c31048e09180ca8d7f16fc35f46c3837a337a302c28b169d122e0508fd9226502360468c2d011a075c7f990c505960e741d090170a12211c295843f126a26dc50a860516d22e9c5d28925171a2e6c0ab8511064601c4641848a8c0b2e2c0388b970ede2e42280c501131601c455d450180de01cc4da408d972a02341cc83a116e6140429dcb990d522e5a280c1cf136e0e745b28a150a021b9466e8d408a03073c1d0836d17320edc3248677031e055c31a8e230c5a3ebc3028655157a0d7c167831f0e7902361cc83a1224e14ec0469127172a0b2c1ce83a10d86286c2808a1c8d871b0c49c82c1161a0d7c05b8f248d871aa45b782c705822b0c587832105890236893839d07422e543618b6f143a2eb44dd83231d360b041af808c8d870b1c16086a916da1b0c58646e594be0f8a361c9b91582286c18f82c48cab433c85c453b96422de2280c6a9185a28620c4c15f031112e61cc83c4885718bc32a4401a42a1cec2b2853a838b057c1d681c487a3140443684010d562cb461683d11fd62cd2200c50107a21b0c5998b3e87a321b436186e50a020f440b587f908550f461e8886d0d86140428484b9135e1004355879e897321b43618501099646842928b2d0d562d42215c5010a1214041e88c3b0a551006385850087ff01c425c81550802199c3bc43d187ca21b425c86c307a21dd4494844300e20ffc3b68777160a036421585f1169124a63618b47125a282c3ba83d110da12e4280845b1f5a2d5c282813d0e761e2c3628929228641dc53b4b4790da1aac494c77502d61404284879f08b624a2503cb5f12c526962848b308f0f142483e47758f0e26921e8c50107a248843c38775140d1e1e280886d0d861e1c0ed8b1516591e1e84585008eeb26945a1877500e21e1c30285010fbe24a23c3c86d0d862c523bac86d0d861dd421f87870c0a2c5635583728f0f3f94280477590da1dbe09e850509721dbc58a86670cc205bc3c3910c8edf1dbc3ba85a50d8a3e9a437c1d51fb521b65a38501099221bc4368d20987b116c615476b8992420422a85b32056141c3b54b4188a230aa58bc3a919251de606b844307ca05543bc83ea8d8714043618b2d185a1fe428085090d862cb4616879f0ff741e424991fa8ff32d7c302479f8a023eb4302852a8d87281c2808b172152269434b86c3168e140458b90770ee21fe42848d7b16660ca459a8b41160a110c06c879f19991fe628087fb0ff21a5258bc501162e0edc33c85090d222d140ef90e50a56124c66a4b458cf2142434884cb22792c5e1db82c901012c0e58183bf0ef51b0e58b8b4887e31b0c1f84b1798821402559c18d0fd529d60fb90ce811b02345a24a6f9d0608f473447db8c9e169c339460982ae1f6a286ca7505dd14062808b44811b02348974501811a449c8974473872e0f121f1c50b098618cc337408da1364654235808d0c0a2cb43a582c715663f3458b8b05042239f418f89a4811b426c596874b162e426c5968a63168a4654582808d0c4629bc16590f105760db428084ad140e468c0c68b390e0a1c1c2d2873f08e611bc09b83d11252111c5a38b3509c24424559408d940e21bc84d8b2d05760db45a2919521e22c148ed818d16721c1c39f84ad234610fc0ac868d08be14345a3886d0c8a13843af878f15663e747d083e30c1230f40468fdea3b7298c537509b968a1abc5a386350de62d14875909aa347140c0c69037216d46568ae8b42a2070c6c881515d8cf23492881c1572097053482590a4a14300cc85050e38bf2176281ec63f207943868cd9206a03b475469e4485890a147a804c3c1201217b261ecc3d16813fae86290810a0e1812581c18d09622c0a3a0c15722b91bd63a086f521493f361128c750cae3e720e3c1c9038e129c27e901c9f83008c013819d223d3c4622791029e0b188c8244e879e0a0f023bdc5050ef539ee7f990e31f5933360388ccd07d539461e0902f223930f659a8441168930ee2288b4090f3124c87247d380ae0fec03c87b5a17e168a06ec2a300b63f3406e86dd0e3d176e21b8606800b438400285db245d1d9e2c1823700b60a8c7284229848a0b32002c229000a09fc2ed827509b63a9c74d857d1fba2d3c1168251048a348c7558e7f0b0601648f38ea907fa21e43d587b30aaa1b2c10d82fd1d320b9472c872782da00bc03d46df8b02167c3d58555054a1ee235fc587084a03842fb87970dbd18a619b82e28453001413f90e10bb609d491784db009608a4116824f04a209146918eab1cfe18a41518fe31c4918a62c183fb0ac23c443dc42298bb6438491784db0096001413f827523b6327475582291cb23a6c75882750cca18a401ec03d0d7d08a613f8c9d1d6209d4025820d0a7a476c75582e51d363a64114862987e60fec8ef8d2284531874332827f0452348c31485a3046e46e473f46298c3a19942b087ad0f6a) (ReplayFast.packedGroup 6 0x222641c83f90eca1e048f546bf8562026c35f48859bfe3bdc1438f8a826704cc0a84883832e2d4a301c60321d521fe5a080b490ef0fec6bc4629865e0d9417c8628886302840888431245921862ab85810f9240c42cf485d8556475a428c02d23511b0e05386c28d071a0c871473b89621cea426c659240520e62b091ec8adb19342b646a581ae1a921ebc56907ad066611d81988bf712c490a441d883a17ea414c509108d1fc61e787f0904b0a5c534429d853a478a2ebc0ad0bad204657980b4901b238c05a48098d6e150c58e48018d0a4222005c3c700151fc68ad80b487af00fc1eb476f8c9e1634770465d8a8608aa31cc503167d18861b08f5e8bab010484c451982da01ea287c05f232d08161d6808d0769071e77386611dd5062e77382391d8d03c623d84a720a502d607881c7161e02d446588af07361dba078c1c70a1203c407ccb31115d03c607c81ab161e071c05a88c3004600740788839096645cc1e88b330baa062c06b8d81115e22f428c8c2d07fe20920c5c4b307a2143c0c58509101230b482e8a5f0fe2188c4b190251001071e58780f90356230c1db81c710720814216843f09660f44213880c8bab02dc406442d8a12106e29590270996077a102c0b5162a071c22d902709261424587867f1f3a183434841c7972202d20b9c4931f3903e60e388a301f2106c2168851016a175445a87d7107a20a419482f511b204f400a802702a212f444b885d0c8a055c0b986230dde418c843875b11120ddc18383032446084416782048bab02d407c841b085a20a442882f5107a236409e87d7112e0c8c0ab81970cfe0e641a982cf14c6238432184bd02e61bbc843830307222222216c42d10a1151e253906a8837214428d80b50cbe057c2a385d50c42132c20d865c8c431754428854717aa03e405a8c6d11691756428854702be008c00e83a70c4203cc80f454790a203e40e388a70996074459781c7115602d42a386ab1139151e28d84cb03a2197c2ea84ed234103e607c885088f311dc175847885eb142c53b41d3a452448207cc0b50d5e22bc05a86a914c6235205ac0b5038e03e417a884c81f3074c28480f88a332c8422188bc81f303e445788d303a618e4463883903a6234c7e480f91642074c8d08b0f104a429c81440f991a6074c8a780f88a1f14541e784650a122c2a07cc0f9112506c60c681b0898f0f44259c509215d109e1b0842681f3074c46981c701f247cc43f40f9803a151c1158023016a03e41bc83b71186153c01380db05ea0b8c1d58e411c6e0bf472242f583a647cc46941d383a6232a05ac1d3119602d446981c711860bd425981c711aa3d8445144b383a2209441c84c9136e224c31c8861118e055c18d86490a1e117c25890a50dde1e341f2889f085b142453b42f5a02e234a05ac2f5085a22bc0e388a30046007407980b4885b074c45a82c103a620f40e388a707322f5417a8811002a008c43b80c5016e10b480f84a703a6204446988c3205622fc2218518885b0bd4011801d01e50bd646981d305ea075446542f5a02e232a0e9c8d3098e0bd40e388a303a63d8446a41d3838e228c461854b0a8e1a5c35688af0c0e22142f881d30732408c75988850722224a17ac4c711a6071c46182f5160e2d5c4518851085a12cc5b28b46885b0bd482d88c1085a220a5abc1c71146214417a88bd09662c1c461854b0a8e2d1c34b8606968f2354326868516ad131e4698b47003a008c078880d0a3a071c46183cb079a2da422e84cd0b66105c03684c70796350422288c7223a1e9c374810896d3111442880d71c4e228c28e81e5203623545b2c42d11092d1e4698023003a2c3c0cb8b47073203cc0e5849521a12d1e45788d3168e1ab446a4b479ec22c3e0e388a2885b036c2f88395090210b2263c0d7098d2a3e06d920e882704f449340b5832e02d20e3cc3b0826071c4654519902220a400a801d0122117445f80711a11071e0e38a8f066e20e4412876f0a32298c15d874b0cf20db47e0850b161e47443839063112642b44634b0f94c621423cdc63f1791071e0e382cb151d071e20988cb151e230c40681c70f360db415d876e8f37111425a88390a06147c3cd8fd710a11dbe35488d4838f203454781cf038e1dbc54781cf066e230c2a580230a8e0074046839d01b208ac13980f30c0e387c71082a51c551dbe5a38a8e838f008c00e81c68bab17541d08c46838f0e8407981c688272a3c61684128bab40d45b44413951e269441284130baa2a3c461883910a222f440681d700e2110c7f9876f118d175628a83370356297c5878679104a20e446a85d5118d212650583d0898f03644244413879600541e6801d098e2d9422a841298db1aac4704c3ba24e234a5b4c15f0cb92a3e4579127173620e45d28515066e0f2c284867916d23f04412877124422a3a5d2cba511a52e9e2f583d0974b1aac46a4b9ba24e234c4578b918d5e232a5c6c2111c65104e04784129717116c0ea8fce96d31464284867921523f025b2c3cb079a131c22a913a96bf03640844b57a2ca22125a8c3d116372c6c6a74b47804600740e7815f01e6072259fd037221d2cd616588ae965313f43454b21915e07744064b0f8a123f020c4c1cd03112c3671183d0951f224c0ab831b002a009c011801d2096356a430c455151d0bd622c8a8e840b))) (q (q (ReplayFast.packedGroup 6 0x105c33282410221083e65d80af186231e401780011922118c24d848d02da0614107822d048a09446558ccb00b2160c2ac866507aa331c7fa83f3243d083e0578c3102da000464884631fba331c236899503d708d41208cab14b6332a057c0011922118c24c848d049e32ec1698c79041e02bc02e8001192201141278115011e0b4c63488bd198631e40f88b0f189a32ec27b84f50932126c65f8355033e07ac1738cb906260bec19c8a1e83d700040f58c9085a7000464880af00ba093c08a8c5718fd02be0008c9109ea139c05782eb05a632bc5a742d38002324405782eb03d713d427382990d2502be6358cbb0002324402281f109ee13cc23284690932126c63c82d304ea0a5c14c8c4d015e32fc04d8035033e00a402a805f195607ac19682e7062a32e417e8131105e1af436880c0865b13d4273869285a731e465d80011922093c2318499091a083e5a782531fba14f42bd8ccb198e335c338846d0cca2bdc11b91b9195502e604d80b883f3139c246913c800332ec0008cab03e6119c232820f19a6163c2878c3103f2171c2a9856b0ae615d46658cd7198e199429b41f9865a0edc0008cab041e334c2878c31047600c465f81f9089207ec389874711260dac12582d323a50dae0fc80011956083c669850f186200c411d832d197e11240fd88930e261aec3a88747076e119c2348ccb06d6331c1e98cd70cca46943148cb887a7118c64d436b800232ac1078cd30a1e30c4018823b197e11240fd87150d961da466783fb223620e46268cc9086231ac02b836a865b32fc1df80011956083c669850f1862163c0f9846708ca125c24c848d065a171c2a9856b0ae615d46658cd70ce2331c20b866507f62fc21b5cb2f11450cb627a84e70d210b4e17c832d02d605b4583420f8bde32fc0008cab09ea13cc24b8499091a0b4c107843d133a332c11e869f0ce60efc3338afd058e301a107c2d3041e17bc0008cab09ea1264246869f06d646e42c68ccb0ce608f43338afc86d732fc1df85ef09ea126434f849709ce12346188031047628145708af5199e0b2c30b8615123e3324292841908861114572420f800232ac1168249049630c46658031041d0b4e169836b197e000465583bf07a6127c2c6824b237230c411d8ab90be22b6224fc499091a332c339866717fe2e1a1e9c5ef09e6125c598843c86d71a6466183c318fd0b4e34c8cc2841f15740bdd1c50b021d0a088c3fb15cd012612491b480030004117846305a61c5436580490ad2158c2b3855d198e333c66b8ccb093e21f46268c31006e016459f807900ee0fcc0b6834318f1012611782d30e2a1b2c2978cc7007e05ec626804905fa32e40fb820f161e30c402c81110142000463f81bd1a35083e0bd8c4d041e0dac08d8c7e86d731fc10782d30a5e331c01f800100920bf465c846705f211a41718cbf066e1c4c3a883c306d629da107c22f05a614bc663803f18d6345c669805b02f6313438a86cb1862083c080861119910dae13a8b0a841f08bc1e98b2100ed01260248cbe822303ec088807907f23322024c17b189a0b4c2978cc7007e1c4c3a3870d0aaa08bc1df832d02d6012463c8c7b02da30c45878c6b00b6345c59d8cd30c1e332a0bdcc7f168207e40bd846905ee010c2318af282f707e41178b41197e0a0c0bd8cb905d231e40cf83bf06d505ee10784f709ea118c234849909360b3c18a8357168e31e4021815102f631fa5a3c469026e187a5a0c2d30a5e331c38a86d5000231fc6188b3f007e32fc14188bd017a31aa449c29f07a114be38a86cb0a5e31345a0846311262d1c6188409200d2d1e01b8001045e118c2348059167e0f4c03b8c7902d6054259fc0fd167d2d06000822f008e01446188c7902da214459fcc6b166322f463f48938a5e313401b822f1992224c0238051186231e402c810307a5224e6648c4d0e2e1e5438a86cb08c6224c66585830b3e0fcc1ed489388c621f48f78c3107e60164449452f8e2e1e5438a86cb045e118c026852f199621f48f78c3107e600c402c807b165f1464590c16b160f012463c452f88c601342c1859f0b3a0fcc33290fb19ad0b4e169822f08c62c1a000c22f08c6000438d870f0a5e2c1e2b48563198e333c24f8c4d1e0e0a0c65f452f80021c6c38782d39f6a00ac018803b186231e45838c7e8003330c17f822f08c60b4c37b870d00022cec10d8ccb0a5e3ed401f8031198e21f46184001845e118c00080591f6a47146188569199621f466342d3997e330c17f84990936083c18b822f09ee13d4233846906aa0b8c65c833905a20b4c0049204961f0104232846901424042585c3bf06c929de166825514ee332a583c46308d22bce0bd815094ef15742c1822f238a1d0e38b87950e8511261428277199d0126231846900910f4e118803102da473c7da435187a60d4422448898202222235fc0ff0d7d29a62c3918514bf43042fb49b79e1e1b1a471c42511b3461438f86dd01c1232e660825691871604018823f07fa44c47cc420b84160bba460c01d004603ba45ec1bd0786045c89288bd08a2079234ec4a30d3a10d245fc4e9086922f60de83c3022e22aa3aec3f90eb922ae21681e4914700c40fd91cb00f5227e1d58cf30761051e2e182a522fa051c130434b869a0d2a44bc02d1127040c03c46bf80b61afa287c2490a1d) (ReplayFast.packedGroup 6 0xf945528b6917ea0fac165896287d70f945528b6917ea0aec1b680b3182e231c46283eb183243ac497856d0bde18ac30186a487d70f945528b6917ea2e4c0c8874b177e0aec1b68b390e0e1cfc27082c715d50f960598c1707d6306453183e487d70fac5318bf487d702cc60b8ac1177e147c52343e58d5e2fd20dac54708f502ce46388c5016647e460c40b387ca2a940da8bf50596258c5998c09170e27740598c1108860ffa059cb6518362e1c4ee83e5154a06d45fa82cb12c62ccc6048071148e02cc5df8155118e23142289027092240cc1f5870720c6317c575842b0c5a154c2d485ff20e50fae0c69211172502ce0598c4a87cb2d9460d86431832132490b8bf50f462efc3248b8713ba055c18d886f12c6291c6158511166611446048c1109760fac1f286ef0de21e3437d8e2309ba13543108b428c872d9460d86430d562fd2321cb33181241dc4b18b651836190c28481d720d23f944238bdb087e30441f28b93241617c406c907e970f42a46168aa517222fd25b2c8c5118e1a52219c1970a3610ca28fc51d16ca30645f38bdb06de147c5c34be7982e2e1c5c88f611549147e60b86af1832140c46388c521e2277418d84b7090a45fc7118c0918222d0c2209223205e147a5c8c1b5182e2da45c3c6ad18352da60da8c1716d21abc60c4b6996d2277446388c5201d120646388c521d645fc24285ef182230245c980db088212025b4c1b5182e231c46286af1832121460481b5182e1abc60c815521d645fc2f78c111726036c2208481229506d60da8b69183213240d583b71f3506d65b48c192426291c4b1818d170e306c1c087a3177e05646158b3308a2302460881b50be22e4a5c3cb691832231c462858896d3231c46286ab0d2a306a352c6a518212d963578c1696af26d41e847a38d56453c60c41d183a21e8c8424b5396a62d5c77982891b852d5e14282871bf52d4e70a8efd05063e1223cc2331a750c2e185830d07e102467fc84788037004c00d84d1099a02425a3c5ff22252d061198f0c967f366c73382811cbd2cc6806868c965f3ca41518e42964315cc1e84b0b961646c2492c9250d5e1ab45d6492597561aac5d445738ae63cc449282791dd1121e075845308721f5427d8486961f1aa45fc4adfa1fe2b7a585c6af0d562bea4cfc99f1cad2c1e006801701992bde02c858321b90d5e33f83568fa700cc3e949b7879e26da01ec66100792b3e1af8ace95eb0f341e7843501692bce50c89ef01b6293a138c2710d212b9e6588a8b152a0e1c55846078ba6181a570c67f22d12b6621a8acb89ca175c21b492392460832563cc190d52306a54cc6a915312a265118a89178218e44e04ac58f8e45a43484ab5807e15a468b49b7879a26dc05a4a85a20225fa53bc013004a054463d49919322323c53f838b156129be5f38a330bf6274252cc6a917c128161af8a6690d718d443549f789f234d404549f193361aa44cc49b788a610da4cac4d10fb640348a990d49323323c54a498d800a3a4a418c31f106125d60758c8c814701042ea80a2914709ac62180ab038511fe285847e9127058c0c284930625220e3548a1890731aa4518482f8d5227c23f2cebd1d6e0fdc75d47a18f4229bc73e47a18f423a7c1178e748f4308cc11b8e6c8ed33a6c69182411d5518e60aa84b70c711d8636588508b7316e478581c88dc3065c1aa46d38da62ad455b838715851b4e369838b07062b32369cac507222b4a0a1d1ab02862ad20b0c1611f7d159e05b90da890b40ec2b341ad8dc21b9c6b887a1090a06b2368cfc507811aee3b086208cbb2a14546836f152d066e13785d7135a066c27f4629873626b22e3c5c70c523b541408dbe8c530a1c13d8dda8b8f381c77c82791e8d15d64fb8327144d15ce4928281050e3b422b5cf330cc23cba2b3c4cd0c9a1f922accb711a26355229bc3a7110514be05380f28a3314644c8898d1331146628c8ac706462b7a28cc31b131a2b2a24fc55d047e3e6224ec5c3054a098224cc27904fa326224bc239054a119a234cbed18161ab46074467805a33c20e0c10f2265018603081c08893357c6a3833f1aa510c631187ea85a70b4c69e4419879a02d440688c10c0210f21eac0190022060c670817e87a7004404943938a061f321b5c2c307a106f60de8e4285a70b4c78d432d88ae077a18ac2a305563c7a17dc7490ead0b4e11f8ec88437134483842038ac6080c2f0420f802e19720f5c49909360c4a0a1cac307262962088c463092e123424e83d9008e106205cc247237102be10483d0800300046488111053213d42738693197602bc61880011922044414b8c4d005a32fc13a849b091a0bac63c8185033e05b44ba82e7046a090465c8cab1996050c4ce86ed18d61b4c07e80b8822302bc61880011922126c246811105d631e41078c9d197e31340cf8cbb030a05b40f58972841f02bc6188001192204441758c79005e08b41228251195632ec66580590b06083c66383fb0a321b1c2aa821b05fa0b9c65c420f80b2000464882eb18f200bc2318ff507e60b9c28c89b71971044605780011922118c66b820f022208b41228251195632ec66585590cca3fc46658583186201640008c91198e0fec2d087ab0aaa086c17e82e5197104460008c91009e335c6188497093212347ee820d198e32ec2b88ccb0ce2)) (q (ReplayFast.packedGroup 6 0x144121814d068f3fec09b84c30a06434c1a3904f0dfa418c1c089e3096e249a1c0c6330a16130c44c866e868f18cc28584c3115219ba121c67f032e334428d850b032e118c7fd8d4100a218cc261824321ea441c1b1902120c216ac2a9434580d63fdc059421b972a2f041088aec831310dc05a415386360c94564414d8312073410d851b076e0eb42788cbd01c63a0444c888d04222192035c14d0cd6449c03583b702a61e1c216845101ea0d141d885b912ce0e045548b9718262e7c2f886111c9d0d1633583b7029a054c3c3842d05ab14243914153a24e27840a69127056e2aa20a6c66b02a616e4854912713c2449c563912717be2334468814c82a719ac85481530cd6449c25983d10b62278433584b30e8204f40d086fd0f1248642fd4153a0ee19aa0a6c4e306ea19dc0c7835d029a1be43a483470b8a1fac1a2861d0dfa1e243f08505096211c42b285110c4a10043e586470dee1a6c16a858502a61c02391c67f0de7185c34846a586f60dd45d8463d89da419a20ec44f083a1a920ecc1d905dd099613382650aa600a432d9198841718f4105438186fe0e04540466b8b721ab48938c1c834b04f40d24613899e21122dcc06b224e30822d6d0e90c3230aa2d1c67f0c6a43bc87490b10b5a1bcc34684ed0bca184c6688af520c10ade09e82b689e313c45d9837116dd13c61bb836f16f510a61bd8375175d104e1438da887cb1ab44b243bb9b5202dc176c2bf07a101f62d190bf00f9025e09e8b490eda068404b86fc85c31254253866a812f418c04b8bc4856f2c0c1dd81a5831a14140d286fd20c612c44df83bd218d090e33f82e082e305c4081921a83b3411417641d189523fbc74b41418e820f941e840978962104a035c097076e05040b1865918ca01ac2658a6503a210ac27881d91156072633c869f0a12448c3058f9e80d7050432c884700d619e47ce8fe70bde090c60e84291f42304a035c84712ce050433c809702c6196463283a5108e01ac7ce86a10bde0db45ef818f048620347d085f90bfa3b3c5e483d1172e096c15b80db182501ae0b1865918ca0ea44e181cd039216e407580b500d505060a086790a121a4404b84cb0c2e409a15ac6791369050642383b702820ad41a083ab0cf2106446791368683052c33c841919d617ac31684e9118a40e43c642b5908e2f0c1e88361108e05042828243031a17b43828d710df61d5c3108b9721ee2bbc16489668487211c554414b8c5e309a0a0c847056a09d41a08731058617ac5e4862d0c4618bc15f8fcd02820d745ef4141908e052c2568505172e2f7c0c790150282259c4678bc311a62bbc81c8319042243dc78f8e510da23c743ad85bf02061c8c10182428e630e9c855865d95820df643c8fba8683211c60e42b5908e14141e88361183a43840a5837d0cba063c5cb825b0b62069c44886d10df210fc39887490682259c2228447181a304c5e183e70c020bf421d80d1056919764238bde86fb025c4238bdf101a2e5c467815f039a47d428f414b948e2ec41bb8b78810f052c0434097908e0df4415882d0cba196404b86790a1210ac83a912282134894589810886fb1974423885710f6423c1b6837d0ef62aa21bec097108e11ac1ae9049152e188c1be901914dd21ee85e865c86fb489c1be8b7890af1dc432ecb43012e2aec546884710f6197452e877b10ad2a3655d8097108e2bac5468b6d06fa1c142d290490c4617ea575c31b24323ea255dc84715762f0c563c15706362b1a55dc433012d2976423835d17620c6c4eecf051f51025e42389e113ba211c5b4809690af2a3455d8a96812f211c20c8097151a459c5814097908e025c18d8fa910ae188c8fa868c93bb211c1db8a5d13ba278252ec659075205a435084fd186629740e549dd908e2ce41db89dd15d52da632c903f06da2c0c5544b6597920f425a1c84713c12ce618d8bc295d7211c5e1884702ae2b1e8258bde95831a1489b4aa582d22f4a52ec11703cd291e1b8836f16d927760da81e7118f045c46349c38cb20ea452e49a19cb23a9c2368eb0931b0e9c539492f89d21762463d06b074e129c80f4359874e065c1ac48c58f3e3342400c801138510661e7841890f3180405a48478c6a1bcc87548018632265a179c15105e51fe682d8601016a1a143268635216218b42768cd110011e9e1088dce8f470ff457b478d9f3a420c1338682843b114c0758fc2821301c4221810881cf142443c8ed681130364912406b839a318424890f30112058c3818fb10292038c10e80290612039c03541a7831e0d740d341d3874e074a3a0c36107a10cb6196907a886719fc28484328de3134431a8b7521d231ec37990a30c262bd20d6cc8901aa06b2377c1cf231d1a9669a8ece8c87003490e4603851a032a2d4c4e909f21a3a2b6c741225218222b3c3211341151e0d090b502150bee17d8c728a3f0cdc1e888a304b6263226ec18f0ff1135616083d089034464908447b887a02d21ffd15107890df60aa837d221d0fae24d901e87cb02dc0d041918f4e1ba42b340b3832202cc60b9127158d06461f28aa516d22fd40c8839b17b506461f28aa516d22fd40c88a4706be0b045a1419187ca2a940c88b6917ea1d2c5df82bb06da2ce40598c1707d6120460c43eb87d627741f28aa516d22fd43a58bbf01660c8c8a88e9a87d7) (ReplayFast.packedGroup 6 0x2e1b581a501ce02445e083d101220afc2628bc9172a0244005835d17b9002e048837700d60c741e087570eb21d6c84386fb0b4a1e644b2806b063a0ddc32280970c460b5404881c9034e413c10d88c915da02cc241813b001507260488bdc80171414322886308de19a42ad800a836b3b3c34641a5832e0e04083415b979622540d040978426025a085c8c70369039e048806b0d5e277a04bc15b060d024603586ab0122042c05982b7034a025c16187410a12025c1db810b20fa06ac872849301ce10ac0e4810681cf01ac1db810b0a12025c83e81ab01ce0c2c86489d28393142433c880d1f3a17f42fc882303910c2e07389c6834b01ac3558509012e41f42598741034a115c82f86230616041c85e880d103a1a52185c1a5012201ac0858509012e41f40598505095e117c2898645063a17b40ac87050e0e16943cc878f08de19a41fa89d8834b024408581a50165025e03586ab012d0b5628280b2828311442164097812e050416a8679061633cc08581ab076e1844216430b821606ac1db809112c62ccc7938ed70c82258403584af08be144c4a0895d0bda05645ac42d592d205060a08107021606ac1db842d0cf218446794141821606ac1db842d087e05041e88741084e0ad42288bbc856b01ac18e834482830ad4083410b8212042c28483b708b641dc813849302820cdc0838679101a3e7476b85fd0bf210ac42781c99d9e0c4434541418216116c813849320ee041c4068f9d0bfa17e4549905f109e3b3a085c107012e19e42848515021642a47e084cb204e050432c8163085631940e44141821642a41db84cb0cf2409c1d586110d45042e0a0810b031e0d7404880b3076e0b52085c1410216024405988ed220625020a0c10b012202cc33c806b11d224241948fe713ba24f2085c09101660edc0a0835d031e042c16acf27016a19e4284877119e610b42fe85f90c161a2c31187eb102e3b3a085c18f06ba3c9c599809101661414284806b19d60f4405b84dd0dfe1b9c08584070d75042e1b7837116c62d9c08589b082830edc16a8509028233ac3a042d59e4e02d432c8771085a212c21581c882833c9c59986790a1201ac675814105aa0f041b6903f0d46124c308902685ab0c744de414187a2024405985050eae1d643bb86fb0282188409e84df136627244e680d92015025e04b84cb05aa409a04bc0970cfe14241db87d70d22185c2164097876e025c219814f83be1fec2164097829e12cc3a0809713c506861d3865c829f0244059410786e601aa048c4c5097e141c03583b7210239ec5c58e0f0a4a10fc0a78091065218fc85984771ae62f242b7863b07a21d0427e8921059a23b409b81a10dfe1b9c0b484bf08c614542a3810700da0344465830b0395024625f85070a4a41e4840863f185202448368d73179226b42f481231641053e035814f080f0c7419489c0829f141c840814f0cf2455431f8558829f0edc73d8b8b029e04244b4414f897e141c292907900d618fc85984771792053c203812307a202dc6f986611bdd107e57a841e8a2f19fc46244f1806622221acc68506b1127e018849e89c704342ea411382261b0a258c5050e7511ee026840688e31abc03540518cbe0142214c5fd0bf2180405a8552880343ac2fc85fd22fe02d480643e38af61baa1d7c2390dbd06fe28b81be858b09d416240dd813e03721bcc2ab1f450d1e7848e3f05623d7218dc425056229a2084c6ab00d70de41a3806b00a230a459983af07c6131431f90b316e22f2409b814f220e050481e86fb0eb22f0c08483c1063627821f1c3471f5a116c0288966865b2e7c54080d91559042e0388443021504261b786a517d501ae03580b307c60424262834700a20edc610863f16e242cc0a78509207a0cb488343e3821201443b88c2082130edc1a384c51cf613141a3907700a204244b343af8f361d02084c3471c1e2ccc0288b9700a2304c02885f101b227840848c0c811317c404443818d0a0e9c53d865c85f7063c17d9222868f0e041a386ad00a230821d6cc2901650e06035915d01650dee8fa861710210d1e0288c1c82a70f341e7847a81633db479482ab1c85014603580b100a20de426190d306f6054c2818d4107963fec09b83b71c4643f41a3808106c2400c356838086f7054c7fb86e50d5a21620a9c4c506f60edc0f18d3f18520d1c0a98cb1075e3a721bdcd410796214c1f1437980d602ca1a3c64d0ff23b5a1a2c37920110bd605a845315e9054e0a98800829b40347d7405180d60144058d05101650146028806b0162053435682f5098a02ca17acb05076e079c17a834522d622541f143458c6a2c145f288d7177e05a42158ba30cda169c71183110a3d0bd61db81e7160a1a5c17c837b01660bd41ae83ad1d490bd628584c30c6a2294337416f9c860ac47b6414d85ea02c603580b1016613140a68ff71a820f2c1a3414d9fee307a058c06b048602ca028c86f029a01ac05980510d5a13146a083cb104e0f8a028c06b029a0d1402886ad1c462822028c6ad01663fec6a08051026e18cc2858697076e45ac2148d3f02a60eb45e4906d07a23f744d683c10eb21d6c37d9063034205bc058806d0b8e185c33a9106868b053417ac6ad0689090e17a8242868b01ac0598b0504850536437806b068a236c60f80b308c6130c3198ffb1a82))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c6fc45539b9a03fc71a4547933a16348dc8e4b1ace015c212810110b90c5618a8f1f1e060aac71a43158a8e0c541528e4c8a8f3cfc1588e388a3f3ce413d8ef08a0f1ab452444fd943228743568a1089bf05f40bc84a889bb137435786ad14ad137652986ab14a9136650089f90d5e27fa26bca1b14221abc50c4431886232b2265c1f50ba62cc225fca1b11062872259ca01235a280a257c9251545120e13a89ac88ef06041e844719afa072a237c01704dd118e8bb85d3196e176a22fc04523c9115e11a8518886310c45254433949628dc218c6af1491069e45c88e1116a1aac46e40c38b0e069a05fc0bf0006030a217c02d00f1109e24884930b2a2d32209c0a71ead103e27484f90d21101e48e891f0d52246a1fac90511f61abc48143cba01a41841e0c673092216521ddc3fb10c10ec6392800682273dcc0898eac875b16042c38f1a874b310c58e8f57032e1cd21c4c3f307b90e063d6837f8e1e47121bbc58714be45f21bac1ff1ef50dc63e3867f03350dbe14585d312450d862e9834486bb015c08080e0868b0a34895424d849a47c21a0c05f049a047a194cd251fe10c2e85f9186823f010408f840e860f462c85f859e860715dc14c8b4e85f70a2c27242db8a6a1c340ff42d591ee24042f88906859f23d44b9807113f50ade17f8b3a856b2ee45c2821115b907660ec826584ca0dc41bf8a3484cb283c1ba8a1c84371424645420b926601d44884209841246ec06a80db12a908264858a9d01b229f206bc0d71202036c47b40d781aa035c50b41d9942228ac1c58a3e831f36546d5846d1b6506060028eac826b37ac77282791e51041e75684131cdd039e6f580919dca0a1c7b54087801602dc4a9406b9dee37fc13c8f3e8017002c043815501ce01ac1948091020e19e432c83d10d420db48878d710eae488a048c1350122002c0b583b7010e06ac0f1806b065210bc1d58e9c826b002c04382b70759021e043806b01221abc553408780d6024435786ab010e1dc460f408780d61abc0488135172a039c1e8806b0d5e02440838181010e0dc45d74181801601ac194809124461d5c3ad908720c62f0433c800b00d612f4194864502ae42b44938303016604dc167850b22aa18fc38e847f20da0f2c1ee8013133d04d607390e1020f2c5403540e788e2002c07382b7020d039e073842b026a024403588530d562ac4084c62d0cf204220adceaf054a3a2a09ac47101ce1f5c3b8800b012201ac3558bc917d2188c31f835d031e1fac0594109885233ca073c06b0d5e002c0738109031e0d740488135179617ac81e8bc9086202ca09ac00b01ce440c083c79b0165039e005806b0652024435786ab01ce19e469280b3056e2f243118fa9175e056c54540e780d61aac357800b065202445f48bcb179242bc311850b01033ea4059405183ce39fa005c47100d61aac09a810706ba014407380910102002c1d282c91299002e09a810706ba002c0488181020e04d41b0800b03930d041e84081826a041c1ae80e70122020433c83a5085622940e48cf2810304d4083836106ba002c04883b7010210641a0862d075622946de41358122041c1b08b5b00a20b0c4b74107826a041c32c867901ce058c679842b18ca0726316842883633cec7b882a11e3504d609a82b501222f0209ac05100160244558890d059201ac048800b151629fc18e8a6104223f34786405180a204d41ae81c88303229c45283b70756375209ac18100a202440ec820919d219640c6809100d63e742f7813503623a1c38483270e662f745ca838907a20afc57642098016014404883b701f607944c883b11d4907660058091076e03ec0f283ab085e3a920c0c0510016024455880910016215442983b701f6079403581810cf233cc2fe85f90c1e3b3c26b4181952a29fc1b883b715160eac802413581aa035c5ce40518016039c048806b076e19fc0288361026a06040b182d908560e9455888df11c22eac6118b5b031a12bc282820b18ee1c142d281d90412099467684ed215d0606005805106c20bb404883b7010206041a08baa830302440358181031a31dc383873f06822bec2708bca83030d045584051801602441db80fb03ca039c0288fb1098a3a6c0c0816317a62ac45d580d51c4a0afc84c83ba830301ac18e800b01220edc07d81e501ce2f1c5e58a8b16d612bc0c680d51c4a198c33380f5202a3aac7d0813704aa0602028c09100160edc07d81e500d6014410d90bd1562249457d8cef031a03541938e8684373b6c74d400b80d61aac0054213816a03ac4db420782920b6c7e5400b88e2002a0cac1950395074e2e180590b0e0a940d3c219218217d2043c36f06ee2dda005c0e7020e002c0e6922b05920734048806b1db63f3410d8e7c8017041c00580e7010e1dc4048836100d6074c0d3893712862534109831d031e0bec26c86d0834f069c048806b063a2f020d3c4c5034e0d840488b6b16ee2e8c1b7818f0a0a1aea0d3c3610392063c1b881a683a702440de4087820e002c07382d5074e1a1455282750d42124c1db809103a6057c043909900d6081c18e815a840f0e9c34286a10ca6065c53d8275131a466c3068429040e15ca16ac275076e0b32109c93706ee250a0dec0b712c9069e17d84d90d75002e238800b0ee2041a0d2c7610e29025e7b181bd1d35) (q (ReplayFast.packedGroup 6 0x136c1e1830f22e2169c18086d304821712261c68d0af6083400a862f03e20e6c6458679085224ac27485d90b9d115e1d7810b05820b4c346857b169e0b9c3cf83d108ae183c1b7873b06ae136c1e1830f22e20c04369824104723c3222bc2d302160b04346857b169e0b9c7ee83d1075e115c3ba830f125645c42d383010da6189c11a85c488af0ebc08582c105a60f4416583c309b624ac1cc86a11cfe3ab46d48eaf1c4a1afc75442d382160b041d783d105a6197415d42d382160b041e883af0bea0a7c16984e50ca6197432082ad08672e5c5ca86a917310b4e08582c107a20ebc2fa888505a61904157869917310b4e160865d07a1056e26184cd1fe9042e0ad868d05a60a2c2bd82eb0c0a0dbc31a81b10cf23e746798493094e0b3449581850216078c73f8d2308ae3a6a169c68d02b607d416985530bfa0b4e346815b03ea0ebc26c82c307a217d41698401109a10cc0058b7f04222ed2169c2c307a2141c00587110c1e0b4c09381068e2317d45bf8595022a1d5a26cc15b0e3a1c4433c8f9d1f761a4467984e90eb6002c26c869d17e62ed45bf895317ee08442228f188eb707d4346840108651c7630785b88e2306c4283800b09b2186c2d9876108d2254c2238bf68a0f29342838a3689b318642dc415b875e0a7c0ad82c30e2217f41e881f10d1a15ec200862f09b210a40058ab9062a045c26d471182b60b0c1e883af053e07c4346879f0af60b9c3178635169e08341ab87110e3a19e421486911f3a13a43418b248e3b12bc218825b00160b72388cf031e5208d46a3415b875e0a7c0ad85af83e21a342fe855388021f820adc553075e0a7c0f8868d0af60bac0ad8045194e18bc2d784291f3a3eec45e8c668b5f18d40d8c43100162fec5878bf682b70ebc14f868d0af6135c2a981f10b5e056c3078611102236f40d886a5917a39fa0adc15b1f7516be1d7829f0d1a135c2a985af0c1e184431a8431001606c46e68d3d1e32040c301c95912b61aa44ab41b18c0622f435282390361180e75582391a4516be1d7829f09ae19dc2a9c3af053e07c4346857b09ae0c5430786111ca61c742d7862f0c6a08dc33384290862154c005895889af1a340f886030802135c335c00b16fd180e3468635095d17f65ba86a28bf3079426d43af875e0a341b085f9024a048408e82cb0c360d1441280a50c361a34066804d0c6a05742fe866b0c4917f63ad86a28bf3180c1d7c3af193a1a322d7cf191ece08dc7bf43af8b5e1c441d787c90c1e18442fc85fd0fd6204459880210026031a3f5c8110d1a1fac02080c700423b3a3f5c2d30fc313643e5c00b15ad1f265ba83af0c1e16e435143af819e0eba388c2c101951ad65c2800b14310ebe5ba83af0b5f04841618848875f0b3413a85af0c361ad4675868d0a16326c1d7807f062a135c00585b915711ad625786b50d4516be166861915ea1f2438885af19d619e47ce84e90bb2420c5928021018d1c467ce87110b151f2634584ae8f1b163c63a878d044d1e8e3b7879b8ce6133404a47998a1e0e7c8db478d802e42f453647899a8e359c1408d028ef73d6c6f282871dbd1dde08e804119011dc61178f6a8ec344d47b343019a8e34f46af83011aa509ee7948f6b04f63b923adce7f1a4608c473747599e323ce41528f828eaf1d5c80e8f0c8eaf1d5c11891d51dc91d5e698822f1aad1a966a382a11abd16e62dc86a51ed208bc7794749922e2b8c03889928e83358c68180ff1a211b7e7c58f1d055e3dca2e9c6670ecd082e280820b11cd0eee2e98d688383018c0e043af85a60eec1d78f7b1efa269c6b043af85a607fc2b487170b921b7c3a08f8507f60eba3a0c5631f4a3cfa37cc6f91a611cee7c287359e760a046fd47238e463de41fe8d608e470fdc1fc8d648e3b2cbc78647158a1e183c35d4701805a1e8a37fc5570aba3bd223bc2c3024211da37cc27b1a8d1a9635285b88dd73cec1548f708dbf359c6b487c91ac90eee77a8ef71de634c41dd8eee8d771aec7798d3104823b9235dc6bb047608f46b246d195722b0c3568abe8d87223444386ad11011aee7b4823f1aad13d67c38f3b05563922277c4ef09ea1e948db91b900be024c0b1840d07d11ad6169807f06291a9611b82331dc91a8e5858ade8adb15b45e145738ae63732350cb1d18e2478234dc6b718e214f41064225844a088c29e800d04191a2e18a86778b4e056e45e815a8ceb3dec337cdf705023cda335c4932419189e7818f1d1b9a189c78b45c59e5237ac7b586271ec9099e35a8223044a099c8b7853d22d90b4e2e282d28cd33e1c1588e488cbb0f0c08346539c96362c1438e2e8c8f37dc1438eee8c833bb47b9863b850e37d2319c223044a005c89645958ae616541438f8b0562392a312c69f22de45a2310ca7322d21a8a30ec8bd020d17d62c28f1c8bdb3bcc13d8f3a8b8b171411982391a610ebe7c58f851dea3cf46b38f1d0aba0eba2edce2f04f638e22eac55d047e336c24f45d39a8e2c9c68845c79a8e35a41558d108b8b3bcc6b282311e35056e0ad8e7e8b4f17142d38f1f05423cfa2e2cf351eea0a9478a407f80fe113c8d345b99e363b2411e8f0c8b57460c58b8f568b4f0abc1548f028ac716fc2ef87c90ac63bca2cacef7056238ba2c2cdcd050e3b222b9cdff0562362a14fc29f16a115967c085599de2) (ReplayFast.packedGroup 6 0x136437542a3853e16bc26b84f5048202c206ec0cf00a201f414f82450c36037402f845f008a024c05c91b7099e058c2028591135e0a5427e40dd845201f414f82c10546037426b42a38b8e135a114c07d07a2014414f80cf09de0a8c39d8245045208941988457844e0034316820c86630be41db83d1053e3f7433a83fb0aae14f42bf820d009e2cfc22b86c702da0cc486f859a845301f40288229053d13be0f98b5d169e14f40dac53f0369033e028899d02a601f414f85710b1a07cc3468779011624bc767407d80fa18a406582bf00fa3cf406582971dea09d402880cf0c1e163c28786111e163e141138d671f02392c02a849f006208fc1fe81012399033e16082971dea09d46728ce700a23e2c0678f850c36160415e8d670f4a1ddc23bd1b9236e058c2068fee857b08fc2ea865f0d460f8c13dc6591f99033e30c85471f0101fe11e8f6a80fb033c028807f0b1e01f408785530d6d01f623b807f0c22014428782bd09de08b412282bf07a217b437c85db04f6147c1fe81010cce01f43138a0a89df01fc028858f0c86089a1a3c00b11e90b4e59b876f045503766a382d31ad101fe15e861b024a154c15e861b024a01441a380a100fe16ac06e83578d7617f2169c2a905a50d1e15e861b024a01441a3829706ae1e943bb91b9236e01042778163081a46bc27ec69109ce3fba1abc05106ae190c1ddc0510446089c32d8f9c86af190c13a8357044e15fc1c483bb1f0e3bdc2ea823f0cbe1a8a1ddc27507763924717823f134d0eee13a82ab1da63cec2ea86671bc10e2635d86d086af0eec6b4872f069717242b14347857a186c09282cc857b0af41e882c300a2092c32191b2866b048469142bd80a2092c13a8b072365042e42d8690818724e449b86a91275014608582c701863c7415e8f1b0aae042c11682c9057e0f441a385851b9a093c1408d3d1e1a3c0c3338051069638d42728f1f075a16743d88747066a0ef43528f14869703f43e98f1700a615f41c4807c80a305ac0284347821609a615f82c90195030e08582c90185074e79c888f1bf1061615088bd1ee5037614b826881870af408582bf058e17d406e80c31f0a37f40c284e50b6a0f4430e80b7142906166fe8ce519ce0afc2eb82c7045a392c0c2824f1ace3dac07e86670c3a1f4c15882ad1ef63e2c7b980530afa3b8c42d834a830b0afc11681d31ed505be3088f808187042c15f80dd0bea0af4116816f09ca2c742de8185049e0d5c06185830aae0d1c02c85a7117a3a6a061c0591f0e030c7b884d9917a3aaa1abcb1d0b7a35946ab85830aae0d1e333859d0f5a1ea42ee42d38ba6357a0c2c4e507a208b45a988850a0e1bfc2c183d109ca221458e85bd014e08b402e85c501e6199c211859d0f561e4c2fb82d309b105be06e85f502160b1c15f82bd045a13f4127816f0c223b8c0c280590bb218741a385830aae14dc333859d0f561ecc2aa86cb231a0bfc17e8595005a0d5c1fe807702d6079c75445959bca0d246fa45379bd61c047b343479c923da41568f711d560d240f28f590a6e268c17e8943127e1ab44a341859aca34446ab87410b06155c02d86670c3a167415687ab1abe15541a48b3b05fa354a0b7c10b057a17d406e84fd049e0b1c1168595030a19a42c1855702de199c2ce87ab0aaa463417e834705ce1a320c2c15303ea1874302868d03ce07942bd82eb02be06147e98427095d16566b28d111aae35a42ab805b0cce0ac475f44fd857e0f441168b530b8a074e1e8865300b61bfc2c186671d7e167416985950f561904771855506922cec17e877a81bb17d408582bf07a20b1c15e822d053e1cec12780dd1e7a359c6fe8f6b00b2199c0e98f8b0c223e041fe87b5112d074e15281d30c3a1a5c05b84fc81bb03742fa810b057e0f4415e873b0b060a7c127822d0aae1b1c2ce87ab0aaa0a8c8c6845705fe45c445e84da88af1a846f542a39a060a046a340dd82160afc1e882c70bea17e40d582bd0e76160c14f824f045a0a8c79e8e4b1ace37f407e80dc8547042c2fa829f049e0afc1e882bd0e760b1c116855708ae01643638ebf062a18442ec82a307fa0604313807c8d8f199c8b186a185023ca22fac10b0aa70afc06544579aca351c68884571aad0af608582510aa61a8415e83d10bea048473f46a18216154c12882bf07a2032c2fa45538216154c17645b58d8e1b7a06fc0fd0136079c0f2816b0356037c428455382160b2408586a10aa637f416382551ace18642da8f810206021c1fa46a182161a8417646d39ee61b1e45e8eac8d43154c32ec4750c53048475645538aa6042a06fc0df0dae1b1a313c16b03cd1876498800b11ed18166d480fd1c4917662ec8df901fa391a2ecc1030202362a2e9c8bd1a450a8e72382a31e71173e13a86288b8b3b941438dea8b4f3db40618f628aa70954128822d05920afc30c860f07a2032c2ac88850b7e0c6c32985078986016406184d98c3a1902261cd31050e340a22bc5570ba510be33385d487c73e7435143af8c5e10a2061c5bf0d320abc061435780b210ba180c2351ed50b4e15782ad110a1394329410b96ea1a3408582c105a60b9c2618457087e0c0449590bb0eea26a41b683c307320f8c5448e7f1d360bf474c430182160b0416984c308ae1864308868d0af62d3c1738fdd0f3e0f441d7873b06ae))) (q (q (ReplayFast.packedGroup 6 0x451a0adc01b002e0a642bb820d001a003c0bd815b036a03bc18186170c2a3f7420a83d103c6073c33b820b018612fc05b8d0283c7006c0bd81b50036005c14c8577041a003400780ef231e12e41e28677040906d600b8299059905ee00b801b02b6185c18181f1062a00ac1bd80c282c7180c005843082b70a74094c2c700a31a2c041401b80a20b2400d410b80021264628401b80a2005c16386150c2e2bd40ad81630036056c33b801700a20b1c08582bf07a2185c0ad816315ea04a20b1c6770105056e02882bf002e185c0858af50c2a0b1c18a808300360c541e88051002e04a636185e50bd2418487c812383ce02fa041c4af01060dea085c55300a1006e32682570c6e19cc00d842681d31d7c7ce40df9de637ec13c8f3a81bb3bb479a82791be90146028868b157902fe2608da8812f43b43474083910e2204357888a80d317ac06540678536043c1664051802e18542dc402b8bb21d0200bc02b00a201a43a682bf05920b1c1e8801706c21f0c2728ee31346019a00bc02b00a20924125822d00d21d3400b8ef51f0a3dac6b38f8b00621bfc0bd401780a200ac125861b057e0f4416382c900d21d3400b884d0106310c20990230746079c0918b37110a2d4c2e286410cce1a64494408380a201a401582bf002e213417c824b07a20b1c1648249045a1d3404b888516a6171426185570b02199c2ce87b10e8e02fc59b8082817f10c400589590666189c302409784d200aa033c1e5020d005e01582bf00d201441e882c9049608b43a680970456005c250826f110a2d4c2e285bd0aae1604033409780d2014401582bf07a2092c116874d0a8615fc1a2888516a617142df855700cf199c2ce87ad0f52019a041c1e7020d019e01582bf07a2014412580690e9a17745a9402b80560144034874d01060d8438a858f0a1e1e348bc8f0b0c2209b46fe82271ace108c1608e4b1d8a0b0c02a8067012e13ec06f81c281070144034874d00563bd405f80fb05960b0c40487370c6608a4725884d01063e1430d812908b2359c1ee823f02b63dea041c05100d202fc16186330bae202417a82cb0056339467380490c3246cc074801700ce2c1c135812d1346078c04185b30ca213441f8408380a201a48d98017161200642c682290e6e07cc2dd810b010502fe05f82c101b902fe0158f8b00a201a43a68ef519ca339c1668275051a02fc7c2861b0b020af46b381b500be46e42a685930b22025c0b4816303a2003c2068273012a137c811409783ca3ab2015c05100d21d3404b82c100561c542c7878d0d46089c00e84ca8057025c015806d040601a41338489002e0eea133c06d00d20a3416082c3017e01443a68356840701a414682c1058602fc028874d04ce0d5a015c069012e0a3416082c3017e01440da802b08261adc2a187d7233900ae04b82c1058601a414680bf04ea01443a6802b23720a8a015c09705820b0c034828d017e06d430d827500a21d342a185930b2208841598163001e00ac13989a303ca39bc75785bf0405058e049808f081a058c4d78691235e139c1f442b3812e0b041618069051a02fc13a80510e9a0a8e6818d311ad20a8c1a58716854701a404b828d05820b0c05f80510e9a1aec6dc41b580a201a43a69183236e088c1338c391ad230dc6888067197a0e241598d5f0766079c26886bb0d4502fe028806903e6267402486192366474c00680170032122420f80bf0bb202f447f40bf9ac635a46888741084a0b540058954812f0144034874d07a21cdc319884d045209b404b80dd0c3604941658459017e2d4c1ee81b50c8d09b62c7917b227d08a629e853f08de089a0dac3fb08d1056e351865f0fa503760288069059a18cc3cf80dd044e005c43a826a81bb1e7c2a1887504d902fe3a680bf024a04a426140bf8e9a3f1c61a84c300be46e4049808f099e058c1f48c99050e314204bc06900a2202439b83d10e9a18648d9801704de2c2429f8097160e194c442855909e2042c323409780a201a402483d10e9a130c19a84a080fb011402f845f1fda024a034c06900a201f414f824501ba0b0416180970a1e3c2c30880bf1acd025e06e82c3058201a4028807d053e3cf404b8f8519ca339c122861b02b6359c2d7818184823daa0adc05f08be011423b809281bb014403e829f048a03742c7845681bb0f4403e8051053e09147ee867500d23cf404b8f851f16186c06e82cb0252116408c8d671c960fec1558b7d0016284a06ec05100fa0a7c122822500d23cf404b861b1f160f447ee86751f0a37f416684ef073e359c1fd80dd1c96018c35b869b0a7a0e741069171001e0aa434c80f3089e2e3a06ec2ab01fa24d204bc2450c1e18647c58f8114b609d42a3406980d20374028807d053e091404b8f0b05820b0c30880bf8bb22dd41fa80bd8016254a034c0dd00a201f414f80970a1e351c2e0850f048a3c2c6888c371872340c13a858f044e019c0348c7505820b0c30786111aca1d042ab861d054e17846af87bf061a1b546ab84a9017a02fc3338039001625640ad8d6081bb014403e829f048a025c2c78227003a00340f981b5041902e65a7853d0171025e04b805100fa0a7c16183d114b6186c067c12b0301025e028822900fa0a7c12280cf01ba0b0415180d100da16bc26b833104823db479482a90ed2025c0f243319f0e) (ReplayFast.packedGroup 6 0x2062099c08d0a3a005c888800b011a388c5fc408582be07343818207042605fc63d8084814707340e2408d94c603c40e782c107a205340cb8bd5058a0b1c04686a906962eca046c0f1039e0b041e88bd50596449c09980b7078a0234163814d032e057c5d88ad1042206445eb8fbd014646dc6d141918a06111c0c887cc829b14740a641338a3a0b0400b83d1063e0d7c099434b86422b4a174c2771b49090e66285770ca9065e37780f0829b0c6426a40f18a3a03c40a6824303ce0ba49158e230cf22f2469286230166065c1a942e98a3a388c0d84243858605320cbc5fb0f161b1417441758a3a06c20a6c14d21c20d2a0a6c0f10a3a06c41a580f106a612dc3c88197001643f433f824319a205346018b8311622edc56d90d702ae05d42668bee829b1e4487e800b176a2fec0ab800b15ae05345bf86f50c110d4e00580f113a90d2e00580f1165a147400b835f17990ba60058bb5215a2fe20dac7c7212d03c616380f082671aa44a740f185820d2c0cb83992282438418e83d101e20b2c893867f1852032c3b6835306aa02cc1ab813d184204cc6cc832b06462b32099c2e9026606d4346435786ae271c4cd8f21137503c635482cb06960e648a0831d01e212dc893835915de15b45cb4359923a2514418893881e303c405b9127137226644e280cb07221e9a1a5c3d10a3a0d2c3548a6306322f821abd12713d10d2e1e883458a3a005c1af912717bd03c689388f0818703c4061920683e703ec0f9427ba33609ea088c325022109960058264866b09243bb433384722bda198c23908cd0976005825c863f25441af892c863b460c1118167203d0c661af8016862b002c5fb430d80161abc52542f58016293216ac95307262fb2169c679113e3eea15ec83d001622d2159cbb9001628920cacc43032a09aa14dca9f001627ba147c1f703ea0d6444d427b9dc6228c253862484d317ec059425d8aea0c6418e8a0082eb0c7c03a8609225205d20f9c16b00de0b3a0c9c00b149505f60449055151d03de28981590c8a03dc86640b99566198c05c414d976a0c7c56b4123915a002c41b411182d6097418f8bba8187139489040b982aa0634282813d209a4292058cfef0d6d02a612e8518811f0aac1588d3880cf019c037807313b5019e4af807511e101468af8998805700ac6ee81011b0d00ae07e81031c75006e48a909d1231005e00b801b0056019c08a824900a217ac16640518036019c124802b2372164c8db80170606143c08a8de9133a1e6402886170582020c1e8839d09c6037406f806b0d3204d43338c20810703d47ab80a90869019e04780830056005c6f485eb07a202e403380b1059902e600b801b03e60dec04781b10592006c00b860d0c2e2bd42f281f30bd6023c041802b1bd22654065812307a102c608b80be811f020c01580171bd2006c4ce82cb058e0b048c183d100d2099c04780df0d7604d43338aee811f40b459b86bb0e91020e00d802b002e020c12286b703e60dec43581b08107091414c82250d6e16442bb820d0e9e013c0078fdd133a018c15982cb0c2e1a6c079841518fa05a43778d3509a613cc0e8405f8e4609a2028d1b90b22017c8d982d30f3500ae00d802b00be020c00b82490a1e0c0c8dc854d236e46cc0a9827b0b2616442f5861707a20b3405c80cb01620a3c39b84731902023c0be84110222137c6718c5300a23362058c3d101be01ac16681350cce02fc1e180dd0d322eb40588afc8057020c00b85eb0196005c00d81f306f6185c04181930bd6183430a83d1029a00ac20380c30d761d340584193802e17ac04180cb029a020c00d81f3002e185c1bd82c70056058a0a6c083002e17ac06590fd002e17ac00d80830c2a185c159802b0d76245a05cc1f30c6e21c483087a28107006c0f980170592064c14e8125023a05348f486150c1a0b2c15e8083017213d42e3823f07c61d7c14d42bd802e1854874429b85961a8a0c9c01b03e6005c14d815301d20b2c0d880170bca0b2414d82cb05860af41e886170c2a054c00d81f30dca454c336867320561a24343910b091a123c0cd8b1f0326049c05f41938d761c8c0c942bd802e054c00d81f301d2005c00d874d07a21854893808301621a8a05cc2bd1ded02c627a80b1048208f42e380b900d60af671782ab1da50ace52d90e884f709ec7ce42799c7209e4717426784ce340a151c00b09b90a6e30680168313062441d4293821a469a139cf371cbe11b47a042699efe358c1fd8f7684cf351c13c8d308037005c306801a83272b5457486ad15c9062600588b282cb05940c9414d879a0f3c0c4401b802e006c0a681f501d217ac0118176845737a40a985cd03ea420c8b78c2e840717341b841b5801e05da0a6c01b002e080c14985770b9a05341648922829b005c30b8af5003637a410183030aee06d42e681f504560b1c1a2802b02c641841e0814c8457005c00d8203040b0a4c0f1c57703c5080e00b85e9036a006c2e681f50c2e2bd410183cb0cd9080e10182c70361080e6f485eb07a217340d882cb068a16e420391810ae602dc4fe41e38b9a248a0dac615002d05ee1cb89ac82b70b2c034401ba24e006a094cd9b1bee11b470040518cce16c200dc01700360b2c028401b802e04a400b801b0c2e2bd414c857703e20834006800f02f606d4077815b0742)) (q (ReplayFast.packedGroup 6 0x36d2119c23d0466372a187c30f047a2d02187cec9046e3b92182c2c107a209f41418ed91946080a0bac1750ac90b767bf82891c2105d60ba82850512370216cc285051236ea15fca9b001627b215ec2971fb909a676e82831bc5069e0838c2f017d05d677d82831c25041e06b810682a7327c65084fe81f3021441a40c982ea0f42062c617053d02d600a81f52291009e1418ed88047331432a91ff0419007600a868d0c6e14242649012802b02d4062854f08ca15442a0850b002a069c33c842906fa054c20c4015857e0b0416580c9018a142c00a80270046150400e90bb196a0b1c106829e818b02d40628b9b14c61062062c0b5018a069c13480f910821aa441e40f9816a069c165810501f219fc15e82c10a96008c13783990dc103e616082d907a102d605a8f270a1220a416e80f903ae22ba07cc0b508a203e43f842dd818a2e920d3c0c5034d0af605a83cf079a0b72062c0c5016a114c61582bd166a031215ec3b7060a1ab415e4305801603144068842818b0314182887f05790c1618280c5016a45fc45d800b10850c1606286ad115d0ba61fb8d6e85bb1fc4460861108790afe30b860d15e903161608023002a03142a082dd058e083430682c1057d0b761608015004603142a08af5058e083430b82be85b30c6445342bf8a96008c137829e84433fdc08241c5898a04120dac2371fd106565fb800b149105360058a4481e32ae400589f48197032c26281050e96065c07891c1057d04de09b8d83051238c209bc2850506364206bc0d7050a0a0c6d840d79b420a2473b40cba24e04dc21581970e960b041e8851d059618b406b839d02d248240ca82c70196053430a86170c1a2bd4188865b062e0c4c11082d9036a071412142d985ce03cc31e81ca836b147400b89fd036a07ac14185b106563b420f5cdb71bae08f46ef41b584fa09dc6dd8dc71b7e0cac34c8a5681e70b9c10685a9001e34d4079414d82d2146c3cf868d1636072c17381eb195202c418740d78a3a18b4165801705820f4414781e1058e053454283d10196035c0da847d05120a0c617892b1ced06d66ca8da702da33e45a78dc51b4209ac17440d781960f44434886714d609ac07784db08fa360430a86170c1a369c6d580d71b5e36b47d9866707ee290a0a6c2cb058218fc0da8655019631f423e82e522ad04de0cb874b05820f4428e8105010a140c18c916b029a0b2c1ff836d18fa456409b8a5905aa27420dad1690369001600287e48323029c2eb8b0909fd02fe2609157017d05c60c88171143d06b60d68a29070a27ca16ac18d218635da162c32314510b0e482810512d90afe0828a4a851f27cc41789ee84d3210c08288e084a7188c31f8268811b27944c4808d12fd090e4f3808d130104fe483810512dd04e609f81390d79084e10984a507de1f8a109ca71087a13ec238420796ee253406a8a94839b19142b341c58d5225fa0dfca35107228ca0d6c38d070e27aa0c8c171141a0e2c514417182e20e0c1c88a3482e3283c1c38a1c82c32be40828a00829b2a6454b41058a3a071400b839b066e06fc0c69127029a02cc281800b032e041413a8bc90bd642bc1b2851709d21d4c3aa81cd02c21aa425688d5178a0e3c8d190e7088e305420e8c0e82c31ac4240839521ce234c609841d181904160e28197073606fc0c6814d0166140c1e880b7039a06b42238445020a1aa45e28c15181e0e3c62781910e0e278c39f861309c22bc2082c14d0a060f4405b81bf031a07340d68445088e10fc06a80fb038a032c0cb839b224e02cc256808518422f0c6098c0d242205641f3870902e23ffc37389e1026e041430984cf02c201b4577822318c608446388d84839b07141cd91270a75071626a81c5037e06340a680b3010a140c28e80b70632296415d841906da439c4508b7317b206b46438fa1087e13a434e41c5868a13520dfc1c5073602140df86a915550716042851d05820f4418c8a92837f02148938aa8834300641e9419b950618d4877864b198a193c5958a7505e23f4c1718253004e179a0c8c18d095a0554182863902e304f438287070df6418c0b8414d829a0b2c0c886a9073625a20c8d1270321065e33f82d9072e30fc4d4904303d61dd416085e5033505360a682cb129506461658966830f188c5b240f18de218d45418b7521de388c87e81490c960b8c12140a386322c32042c085011a002c07880a3051e0682051c00b011a028c5fd40f1810a02340058bcc8147028c046800b0d522fe42d180f081471a5c042808d01e21474005889b113a419416e4085811a147405180850042004c0f881f502eb17ac1618fb682a702d440881bf02a5021607884c50109058e26881338802432a051d111002d0216046851d002e444409980850c5a2f24311862f0146058c675842909d23c4405984b50a3a005c046850300162dfc5f984450322065a0b1c65f011a05d2051c08d0a3a005c8888133010a2f2431786230c5a17ac07d84b50cbe140c00580a319d610a415f82d509d23e742c5879d0946186c2d2843f08ba10f4068886d033e26ac05940a3811a1474099865f0361021628e80f1011a005c8888133179218bc2f5879f0c5a002c04284291f3a124c4a9880d030d021632f833702be1474580816301460734381919f010a081c84a4197888a03644364191833e) (ReplayFast.packedGroup 6 0xe42ad8350872b39e47388e1d1a3a13c47394369806207ea1b2c36900160d921c9cbd1001628c21c8c55b07f60cca13ac27515c1064613a8190818709d4061427b84ea09ea136c27504d908a613a822886c709d4310420384ea080a0bdc27502f50d3e13a91c8867f09d4319433984ea0e92167c2750ee505de13a8176859b09d449142c384ea2c1a160c27515950a9e13a8ac4853309d456c429784ea138a146c27510110a2e13a898a84e709d4870427184ea3f8a137c2750a1909ae13a916884b709d4621422584ea175a106c2750f8d082e13a8a5a83e709d449541e384ea3b8a0e2c27509c906fe13a9098835309d43e0419f84ea2c720cec2751fb9066e13a8982831f09d439b412984ea2c22079c29907a103be14b83d0819b0a2c1e84097851a0f42046c275141101ce13a820c80df09d4166405184ea09aa01ec275019900ae13a826e8047480401440118582008c2bd91d923920bac008803d00560f0c6d38cf902da3652015c03d00e6025c00880670582008c31f80b30af647648e4863505ce0bac1e882bb069e0b2c037812900a200aa037ccff19fa33dc19e813d037d014616083d1025201bc082835f129900f603980970022019c16080230af647648e4863505ce0bac01e82bb078a0d3c165808d039e224c028839d044a37b468282351b9d023616083d107fe06ac121808d0d520e4a01ec0730022019c16080230af647648e482eb03e20f441e184db02fe369c67c8d9506f6185401e82411b5d01ce03382c1004615ec8ec83d101e6025c0088067078a075c4d282c1004618fc173834f0a1230b4059857b041a003c00691d923920bac1e8908101de01cc0c7820b0336375c0b68d968337096c0cd813d1afe0a9c6ce419b83e623e20c7ccfd19ee341467a813d054e2852039c07319fe33f419e89ca80e701cc1af897a80e723a44c780731391025e00880670582008c2bd91d923920b9c17580171b5237646f28deb1b36340c6168509078607740eb816d05760d3c6fa833f13a623a44c29081072a1402008c0670582008c2bd91d907a2004400b80f3134a0b04011863f05ce0d3c2848c2d016615ec8e4862307a242044908b2314ce11240f982cf00ea23f2008c09705820f4403380230af6476400880f38786136c30b8fe48023025c284806705820f4413e80010512008c14a857b041a004400782e7078a0d3c4d281d7033a2c8c6378687072e0d8c27f800f001a185c30680ef08420fb421d409785820f4413e8067004615ec8e4863505ce0bac04b8d1f1a3235141e1819f057635241a78339037d025e16083d104fa019c011863f0c6a0b9c175809701e60f0c15d834f025204141af80b705962532094c4b3059601bc16191bd027d03ce9188e54812f0b041e8827d00ce008c2bd91c90c6a0bac04b817f1caa3a240cf897f12fa25cc19080cb12ed025e03382c1004618fc17383d107860d3c1658097020a0d7c0d4409785960b04011863505ce0f0c1a782bb07a209f4144857b23920bac25981bf18de1854490839f039e224c1ce8f2280cf0b04011857b041a003c04b850900ce05dc85d40978e9a0b04011857b041a003c8e482e705d60f4400b8097073604a414481770eea0f0c0bf8ea11a52396c0798e8482530b04011809707361d3414a82e702520f0c82c908d0eea13dc10141298582008c2bd91d923920bac0bf8da719f236546d180f3846a00f204bc2c11255019e659827080a30b041e881c5159e12ca01ec0230c7e02cc31a82eb096604f41c8402b820a2b3a011c2c10d1a15dc106800f012e32cc7ee804f08fe195400691c9053a07c41e880b3031e0f0c893803d09d6022c01181db134a420430b86150c1a03cc094819b1a1e00ac033805080570b041e881e304fa2c8c490802b0ad60d7c19588f483c72bfc0f18d9908da37ca0f1c6630e15066e16083d1041628541af8b23156e2de44d9832b1a0104a616083d1025209cc59185b104b63e241058d5680470b043468577012e005c01e867b0046032c0f1403d8d1a15dc160809707a23f7414e820d009e003c659847f0166063c1e182bb2392411c00b860d0336078c08280cb0c2a05c47028d9d1c06341470483fb0079078e16083d1035b29241af8bdc83370f0c15d847f05820f4413e819b1cc239947318e5d0d32198c0d6810506322fa20d6d12714ad066e23f80b305820f4413e82bb033e066c7998d511e923d540b6869914aa28d44c080cb039e06b20cdc2bb08da3d0c6a58f2d1e9605b4331869914ae26040cd90e8812f0b047ee868d0aee0834027847f053a0f4433f80b303c6063c1e1809683c70b040f1868c87433dac3328f84838b07840e284b2831f26840c7827d1d1a39542368e94873f0ce47a282411e550e7657381c5035a06fa1cbc1f10aee0834045800f00221a3c0ce836307050e4e4be8319139d0e464cb81051ff645744f8438d8aaa0ec2109d1cd0401005600a821281d30054074438b802a27da1c4c01513290e1e00a8484870b00546ea4311802a0c421c1c0151d9d0df600a869486e300542c440e3802a038a1acc0150d01022e00a808a86af00548414353802a415a014c01500510d2e88b852c868b0a247748ecd046a34da18fc285063e35741178d42863f08ec1188f12862f0c5c1428d0d047637c218bccfb1b6a08d46dd4313846e)))) (q (q (q (ReplayFast.packedGroup 6 0x34a2177cf1d1e7a392c3b38f8485b30d4c34183570d3d0a9e20982a705120a146df42a78c763bb214ac1e5020d056e190839c826b056c09a4277874a2b72120c1cf12b508de11b82411a5509be137827705020a2479442779bae09fc206426f9e6237c413e8f6a84a71eb43b190a0846748cc23a81211fc908862848067191507ae00581cf120d07760ee81cf11e619e40f588ef0a12019c34841eb839e23cc8ae810511c90776475800b11c9075e02e8028839f075c1f281ce83af00740e7c953038f019c0e384d516ea1a34311863f12c6073c0eb8509217609ac4788a05129d075e31f810512c61354477896d0632094c4a6878b032e1b148568942839f24148de826b1209071e2628c2d02ae1a5c0e3415780ce2dd207bc7ed02ae073c40380f710261b9408287f481ef03dc40a86a902ad03de0eb815708c20f243fa800b100e088406588130ffe12d407b839b1005075e3fb8157010a1fd20abc157100e073e00587f482af1fd40ab87ff101e073c1358812839f073c61687ef229a47dc8b586230fee2acc4b141cf89aa0d7c0cb880282af203c3fa81cf102a14443248c2d0fde055c25584bb204e1154405415782ae0f1c23083c90d8216942588a06839f073c61687ee839f1fd40eb8813097a073a0ebc7ed06e1073e29487f7031a05642898461079219143c78707216e1ff201ac0350d9e02ec005813b1042207c35c41cb8be60d920bdc57104dd056e1e6827d07d1044613b8c48812b025476a828302f502b61e982831c59025606e827d02f5019e08880ad00ce077426a8617012a30ac2d8406789aa044416581bd02b6019c056801704fa0a0c1e182bb0c1a0b1c30a8011004e01ac76a8699039506f60de8a4883230e0c0c8411187960b1c05683c30c1a3eec26a815b00ce02b4306806b078605ec34c83cd076e185401383cf0b021ac43f487af0396073c17c81110a62170c0f5859c839f135401381cf061e46dc20e41cf8286075c57d41cb89aa147406580170396280c042814283970c3c8db841882f703746ed82771b7d044634c86b30fd21f9c3a287930fb20aa40f5832e80cf02b4119863d022205ec0e7851b09aa37a40e5849b00ce142c101406789aa0b1c033817710d20bda119c11102f6146c26a86891bd208341f5820283c3295c0428c2482230a9c08882c700cd071e8df810512c9044626a85cd059602b41638de90c2a18341e183630c2e089421c817704ea07840fa8389015608340ad80170222071c344823305060a543338ca506090a5664b8c9509fd08ce26a8275044a0b641198dbb0cce370a119c4d504ea089414a819709fe0cfc1198c5c85b30a540cb84ff02863152088c5b10222363c6c98d831b12363434c823d15f9071e1a282d90506071c33186671dfd05ee26a8399041902b61f785cd062202ac05682cb064e056c26a82c7078a019c30a82a702f630bc1a4834d067e1e8414a912705de30a42598689020a06f462284fe87df0b1c0ad83ef09a901ae035826984d209f413b8dc6883b009c35d8419883208f413b83e88833106413e83cd048233ea20cc3e9048234b21f1c3e31d550f361e68dea88273be470382831ee510461fe83f91c1910367b582811bd5101e7478ea904ee39ca189cec70506372a187c30f06260a0c13e83e9046e3b0a189c3cd04660c4a202cf6b046e3c721ffcea11d360a246d343f59cda3a841428e9a83033e140c08d6687e3384c13e8f4e866b0cd46408045053d0fbe00880be84f309e41e943ed8aee013c03943e39d463a446d78277053a39d20edc1db1bbe0a247a841db84fe09f470a40e789aa269423a40df83b6039a013c0df004e09f41f143e99da2375c1418f2887cf386c7c582831e010f4e6c38d8304ee362a1e7c4d5079e199c06f43cf89aa0f4c1e743e384ee370a1e9c4d5050609f458c43c18a120f02166c2cd09b50b6616c8e190cc637ba16cc6610e7909ae1638011012a09aa048c2d901210f4626a829f059611d2135c4d50fbe3f9423a82a701890256135809487970b1c00842d996a6199c0edc2d91be20a0c774409196a6458c3338090812b0b1c0ee84d508ea076c28a850916660044153829f012a0f2c1e683cf8cce370c13b8dde879b375c13b8dba87971354182828304fa199c7684095812a11d435d874904cd0a9e28484d50a2a0a9c85d81f9040509ae16381dd09aa11d430a850900221a4485d826b053d0d167c48f690cc23dba013c0271bbd0c7e09b8652862f0c5c18f8344878309d43484395872a39da1ddcd1f04ee34721d9c451204d064634781910d190e461df801686733f2c014432d80660e4215bc237056d05ee0bd84d4864f173c26a43118056135210fc0a7067101f610f807c84df29d4137408b8d56002c2d68a4a803b002c18884c9064e1fcc284801d0c5618c43ed808a864f30f4188c6ab0325064633d831081170c44045869082230cb44b5890f01b624e2054c51904ba02a408889d6828306440a0429989d243620a0c4510282135411282990922409a0d0cfb30342107a192c327064a25fa160c4630582131a0c8c451204e20a424684912066064421b84f9044a2d5a0c8c5090a2a06dc0c884c723390ec621d8439092244e21d2c08513f10e8e51e808518090e7e0058a1481870e9c061439d97720214510439792ae021447d435187ee) (ReplayFast.packedGroup 6 0x1a9c05a846b02d604bc0a240079dea010c733803b18f6006c0188d671f0200cc14f804103ae04bc0038f850aba16048e287130e2e0bdc37687950b3e0fcc1fb906f1ef605ac2bc83df08d60512003c0bd0066001c12a870d00de0122021c01b0062359c02e8ef50066010c03c8f8501c21c3405e8255012601bc205837481c301e47c280311ace010c00d805d000e02d4021801b0066052412a8ca6800f1c942aa801b00663cf405e899d04aa3c74037800680f3006c0188d671f023bd42cb855d0b02038438b87950b3a167c1d080791f19038677a81fd040200dc14b8dfc80f30fcc1fb83431ef501260fd8ef48063006c77a806d0062012403c899d1e3a3dac3ab81fb1dea006c386855500f7353436940799f023e142ae88c280b70d1c48940499f02006c03c80491bfa040c02d4077817a01ba02dc99d1e3a00cc75688bd1ee602f4157861c80933e0403c805b003600cc053899d1e3a016477a8231006245147bd856907f23dac02491dd00f5016e77a801b133a3c7411880311e7a0a7c050805b054a45f438f86cb0b86016403d807708860dda03ccef500623e047c2855d0b0208fc1fe83810b3d016e7b58049806605b41678e66807f127c0ff8f8508f63dea00dc01b1c963bd4019805b1ace010403c80971e7a2c9c3948d33077201247c080e11e3a0d046428f8508123dac2ae8f7b047a00fc7cc40e18ee24612024c0791c96006c04b8f3d164e1cbc3cb82ab0b86016c6b3842506f23e142fb80490b0e3c7203cc65d0035016e00d8e4b1dea00cc23a80971e7a027c1558b270e521cb469986dd093e3e140d181ff1ef611ec7c0842506b9006e7258ef5053e006c30c8ef51f0a01fc02d8f7b1f0a3bd42ae8dfd006e01e46b380fd00ae0fec10940799f0a160477a8dfd006e01e412480bd1ed61574019806f0e863f5203ccef51f0a37f401b8f1d230a1c6c390870f0f2a3f547b58ef51f0a157404881b480b73bd47c2855d1bfa00dc7b5823d00b6359c07e805701ee399c09d807907e603841a18f8c82773bd47b5823d1bfa00dc1bf86c881ef08f401b816d034a4712070cf851ed608f42c0855d0742336c0cc405b9dea00cc0238409190a345c78e401b83ea392c6fe809b0bde00cc7c080ff084a006c6b3805b1f0a0d447bd80471ed608f40aa8f1d049202ee0d0891880b7006c6b380331c9637f47c080ff01ee10940fa8037013607a42f7825500923c7402d82b101c21b6c36c87650d7a1b3c0b98f7b12c20f5c05d81a10276010c733417382e621f200dce4b1f0210946fe80ff013617bc0ef8f8503ce006c1f981aa83cf392c6fe8f8101fe00cc7bd875d1f66258200dcf810346392c21285ef0066055478e824b0035077e2ae8581047e0ff418341a384763daa0c1c05b056223620aac05b0562238a0a7c1a31ef504f61808f1c82730bfc7b5403585d63e32019c033027a359c0aa8f7b006a053c7c083f9059647f420a8bed0167002c5204035829e0dac165813d1ace05547bd8f8107f200cc0318e4b00aa0f1c07d801702e61e1c28e88670586399c6fe809b0166112c59e87810efe14cc09c803482ab04f46b38033059203ec0aa81831f0a0dac15e810f024a3bd47258f81006208fc2ae805707fa01e436687950b3e15fc161822683473fe47f8834d0fa1060e0a78155009a15bc0c141558066053c0aa8f850ade47f4006818382e60f820aac03305920554725836b033a0a3414f4155827a359c7c083fd1bfa00b401982c901f6015c1b5819d1dea0a7c11f855d04da01e41858f8a80673c74019813d1acd00ce18082c90066060c1f981a31ef6077c7c283fd02a9077e0a781ab82e62d2a0d1c3f902a900ce0198031005a3dec77a82bd1bf9060e07d805900f21b343c1814f1f02005c28e844a82e73eb400b41559f02053e22d801682970fcc1fd83dd1ef504f60938eac818729544c08a5701960b1205ec4d5002e269413584751bfa16b42d84081817a0204139847503ca052c316813d085205cc061413d83e207d405f40c38c5a079423a842901d23e7414a868d094e0bac0c140bd968a020605e80810356053a040c0bd1882002c34290bd208e09cc31181df130e2a845438ff30646020205ec00b03ce030c54d800b13aa0c540aa818d017a02dc28184b7027a068c7ff87dd0dfa0404439413d827a1a1469280b2817b02f41cd88fb06c7002c47f435785920474412819d082908de1a485490905036e06d8faa831708dc42f818b08f234ba0c5c23f0315075e02080a103ad0d4e08e806e869b124c882427f8c2e3eb20e9c1d307e20a2413f8ddc868b0dec346432f89da2ca2174c2e91ada3e3c1fd8f9285d30ba46b583fd1f210ba61fc82e8864f0a1475b8e851c522ad4760420f80a2083c24142d59a960a0468340dd8ab6037211bc85f047a08da15ac0590e321b8a099c8330265094e13b82b5010a28841088a1083bb0074483418783262fe206ec3fb0b06094c2d04095812a0372084c241030e0e5c47d8c4112b242a40844187839e256c1cb863f209104260ee8963027a1414402838506fa0db41cb80b91216072404382d4817307744a488fb100a255c1cb890b0d52256c193896301720d7c0c38323127e10ac0844187827a061c588432792ae1aa48ae895a810f021c51b4311809606fa187c44117b10c1668e8d23050a)) (q (ReplayFast.packedGroup 6 0xf4423a805104b60a9c007801f07860ed430f8a790069011626a8017058e004403382cb06be1a3431f816114a6286c0658a2704220f4423a85b1041e010e6da82851ba5010616380110576135403382cb08ea0f0c083403f801602145fe403b87a609e413e80ac80030004085827d022100e60058324806f1ef41b240358c7e0542019c8b7001620fa018c031006a086c47f800b021200cc305842c806309ac01840358482002c0ee4033806609ac120880501d2086a019c031048231044ac4031844216b40e38970805b09741d1815b04ed006e6b48d030b7e178a004c29300ba14bc14f40079b9a0a047814003802e000c01980bd0012090479380068013005c00180330016007410d8906800f000c019810901ea08247254003817a000c7c580351ace183c7c280031f16184401c8e4b00ba001c78e85830036000c7c5803b006237f47c08ead117a3dcc01f8ef5053e00dc7ea91770e1a1c5c19b85550dee1e547b582ff056e00b40048f7b05a2011c7ad82df016900fe066824f1e7a0a84078401b80063e2c003860f003500e60188dfd000600e47c5403b806237f40018f8b006601bc01a8d67049e0a7c0e28e4b007303fc0b74035806237f40018f8b020605ba018c0331d5a00c46b38475000e3c747b5823500b2000c7c583611e7a03bc77a80351f0a00e472588bd1ee60a8417f82150e361c3c1b4403985b604047bd847b1f0100d611c849f0e1a155429a87b9030a392a018cead000e000c7c5860f006a3e147b58667006100d6127803880633e142028f6b1e3a160c02080031f160d8479e80331dea157417788bd037e3dcc7b58ef505420bfc8c48216805b15741fb859e800f000c7c58611000e000c7c5850f1ace163c7c081011c960bb435b400780063e2c2878d67006618447c0810308ea37f2001c003007e001c019824500ed000e78e803f006601dc02280431ace00d47c08031000e09447c283fd005a392c18d81550a62000c199402d806a3e040218d67000e09447c283fd1ed6011401f8031009237f40168331092e0ad41578f3d05fa00ea024c03f000e01140218d6704a23e141968f7b00a609c2022c0431ace00fc01a8f81000e040c0808dfd1c96012c1384043807e001c0198042807f00d47c08031000e00cc6728ce7009237f402b803f0206359c75680cd00f6093c022805d117a3cf465380931ed63dcc2e1809d099e05e4154826101621ca478e83b9232500fe003803f1ace13540188033049e016a01fc06d00f23c7400380cd007e3cf203cc057009237f401a8031000e17bc01980cd048a267435b8f3d1222460c2c982a901063dcc0b48079075217c448f4079806a3e047c2800719ce0d440a74057809237f401a8f810062001c2f780331c96026c21280ff03063c7403e8d6700ae217403c407d83e2011412380ba809303bc003403b9ee63d6c1a4825a806b001c0198035019a00ec6b38043849e01da01dc06d000e00d40668033017a01bc01d8f7b1ff2100c84880168077001c01a80cd006602f403782511f0a3dac3a68f1d0062199c06e40358062001c79e803b049e09441228f6b1ace3e1478e83ad00b20a948be871f0e421b2c3ca80431ef6156c1fd85a10e4e0e8401a8e66808700c400380530afa052c3938e6705d617447c6403b9d5a00c401980170a4614840218d670076073c645891e8087001c75680bd006601bc0778dfd013a170c01880431e3a161c15287cf093a392c39488bd07723dcc09c82168087001c022801700661154642403b800e3ab405e803300de03bc6fe8ce519ce00fc07e8f1d1c9602c401d81b901e900fe018800701de051c04e8dfc8063001c1168033007e02f403780cd007237f40188e4b008603fc7c0822d0066186400b8f8508aa0cd42024043845a00cc05e806f0062392c00380cd00923cf201fc007008600fc03cc0cd1e7900fe003822d0062392c01f804309aa359c6fe80fd00660126155861c808708b40198076807f00cc03b80ee806300c46b3803f133a04f201fc181006308b40038031007302f41a980ee806308b4003803319ca339c0188dfd000e08b401980bd00de033479e809d008a01740498f1d054a127439686d5080a3e142058f7b007219ac06040318d6e01f48c1401b880a3e12003c0331dea006c003803f0062359c02e804900860a7a024c22d023e01fc7c24031847e08c4018403f9d5a01246b3801b000e00fc14f807b00f2025c78e8059033e16f445e8f73055e086439087970c321f647c24097844a096c053803319ca339c7ab81a9043e408c290801680f7161c2c0803080f300fc6fe801b1dea01e47c2899d1e3a01ec38d870f1e0d01ee7b5801b00f63bd203cc0491ace038477a403f8092359c003801b1dea01e401f80970e1a3cf41c68f1d133a3e142c080e1885e3daa03cc0bd006601bc30c801704ae11440e0404980920a7c00d805d000e00cc01d91328093006c02e80070066010e297803b88a2005a003c01b1dea3dac003823d045e00c67c2899d1e39001e00d80311ace3dac02e8ef50066010c733803b000e012403c82010ad23dec205804704aa024a03cc0311ace006c1268f1d1dea1c342aa8d4d022501260038ef50086399c01d801b0062359c02e8f8100663e142ae8581238a1c4c38b82f70dda1e542cf83f307ee3dec023857907be) (ReplayFast.packedGroup 6 0x15419e8de705ce38642af80291b1e3f443e2402981de00a408a80971a15015606680ef1bbe03cc70a85c1011a1f146e4807d1b1d00a605780cd01de377c0798e150b8207c404d8d0b00aa02343e28dc904c6363c7028099117a01746538061005205241ea405581de03346ef80f31c2a17046fd833d1bce0b9c70c855f1f4a1edc39287c50102363a01bce0506760282017c06f01de019c6ef80f31c2a17046fd81f1006202746f3833d006e00bc70c872905d60d9c131809901a6363c0318f57015e0ce2017c73903da17046fd80371c320bac6cf813103de0b5c17c8539236e460c1118d0b1b1e0154017809f0d7902860e5825f2322385c7858d8e813b01bc0778dfb00ce377c0798e1505ce38642af809d1c0a0cec1b287530b923e9204ec06f1ab20c242c791831c2e2a446c7409b80de025e07780939bde08d4021408d8e561d441b28dfa810337ec19d807d9c0a22f46d7407b87f60112018c03100f607ac078407b86c6024c03e808100f6072203ec09300fa02d405c80a300b101f603e80b2810b02040e4407d80161fcc4818163061901ee07a800b12061fcc0198387061900de2af80370bbd01c60598071014901de02480950cb2035c85e8f9d006a0c64035c62d00d9011e019878500d60e9c0238077013a021404d4077808e1e1403b8097002e0d7c1b54077808e021404a404780d60dac1d3800b00ee011c3578059099a04ca023c785008d01de3c2808d002d01ae035878501ce0e12035c06b0d5e410402c406b8a3a01dc1c2406983f201ea02bca51001602c2025c1270fbd00e602c80390656029201ec04b0bfe00f4793845107661244160404b807a0504228804b09d210e408b804b09d211441a5404b88a200f4025822506d5012e21a84390922045c293403d807a01a414f84510096103c284902710521a4469a8491024219f421b80a1018e004c1c1404b80d21a3201ec509007a07c403484510d1a2d5c2bd838a807b01f402b80e500d6012c01e406b80ae01f4035806908a20b2408a8117033a11342938045092203e4819819e80af01ac037824f089a1144034806b00fa0c44037824f200201147fc805f00ae186a07cc05f03a6076c1fb83fd05aa35d202bc2fb04de076c1df866700ad0046008835281030044040402d802200b207bc01104a5021e008808681eb004408440f18022090205cc011017102a600880a881db004415f40e980220a6a073c0110311038600886b481bf004415940dd80220b4a06bc0110245035600881b081a3004473d40cb80222d82062c01103c901be008806e818700445fd40c180222fca05ec011153502ee0088bb4816b00444a440b38022254a058c011180102b60088b80814f00445fe40a58022275204ec0111455026e0088bd0812f004451d4095802228da049c01111f502460088b7e810700441d5407f80222e2203ec45100d21494248840f086d01ae840857108a2400403482510b76103c69a40698c2a0044793845100d211340228fad07b2017c30683b11bd201ac08b88bd05d21424292841b092206dc21a84f906aa07641328bcd06be2e9a035c52d0a56124445f406980d22e9c181860d002211444148f27076237a445e806b012a04d434c83bd17f501ee28a8ba70a12080a034c45100d2043408d852d053214aa03cc0c5163d01de00880f9031101b61d78b6480cf004403780cc80b70044517800b179d0166008818680af00445fc405196660112019c03300930044091837c8067004402480330746005600a84010689012602486af004901260088194807f004401f8a38806b00445e64033801600d4525801118823d840198392806b002c01a8a4b001601147b0883302c601247fb917f21fa25e450f9175061e206c0214035806a064a024c3a906b101160598044808f0d6c00b404580222fb2021c0110f9627f2020c75106c900d628e8033802e0d6c5864025802228dc0428194803f1a3400f811d024a043c0908017141602941b081290c361a4428582c3193647f418283f5072a08ec193401f824204947f24015802219e40fb8013004a07c401990f10c6a3494179401185960f2c26a8067002211d414f4011806a449c0088067079613541cd847501be005c00f839917aa0a9c020831f038a065c00a82c700861a646e3828507cd010e0088bd501860784121808506562bea020c03500222f541e584d500ce11d406f912701a2268c00a801101a2268c26a8399054e005c85d850b058e0c7402082ad0085007e1e584d500ce00d4008847501be42ec2859127003e0c7c02382c70089007e033803500220f2c26a8475002e0e6c0538cdf032e0b1c00f4047806a019c00890bb0a160f2c26a8475008e037c89380d5058e0102023c0110736071c09f404580220e6c147810514c22abc0cb832115150106008839b097e00440828ba9157e065c1908b6a806b019c26a85090d2209d403383cb01ce0a7a00fc29f09aa0cfc18b814301ae0f0c15340158b6206f449080850646288a008c3cb002e004451684d500ce1a3431f8105114a0b2c4a68b7707a211d40cd81e300a2096c0078137040e03645f1843d002a12941e180ec8023055c02082c70022005c26a835f00ce0b2c346879f008a0f4423a819b03c6096c09b801f0196024450c89030c32036421c8a4e803f05c4165806709aa))) (q (q (ReplayFast.packedGroup 6 0x112006c08b001300040048b0d21fa01ba004c0d5001201640008731018a00341c886af039206f423a8da6801b1cc404280948013002400b8059035a1abc006835f0069003600b81ad0d5e0252004cba7081e016406a915d0cf2003c009801500160e443578a190c5a01b40338f9d19e6037424984a30cae2894019804705b200c406c80cd00120bb40218fcd171900262978009001a318c84f8619082d005606a8015004a037200ac06b0027008400981f103ea0322007cba7081e3e8430087bb0cb23eec0198082800f21dc7ca400598b20a0c0a94001800a006c005800f002a0004357883a8003003c00d800b000a005416480430c5a001c000837b068a0e14207862f06da020c2148f9d0946445435780e901c2037c57980190365001600d800f0016001200dc001017a0b240038043012a006c05d801d002b005402c401d831a073401b401b800e006c00380ba8037006c1c780cb00fd006e0ac82c9001e02540c68043035e1c1c39f912700b213842194019871e1c1c384873f0e66138415c80590bde416a007c03d08b61e1c00080d10592010c07d9027166630ac255804514ee0064005801d06fa2932003c2c90086000407d80070f0e116c01e800f229e409c59980590956011400c801d06e5006604a80ed00720294060818d006e01d406d400f800e000485e80dd0c1a086a003c00106d6001c85e801701ba10ac31680770852002c1ad8832800f449c06a4005a24e470a000c001000a0754023800700160092003cb752385000616480050086049c08b836b0c2a0004106820513460cfc0c540018c2a18341b58005024e000c164804303aa04ac08b800103e2067420a8045001e001c2cc8011a24e0162003c01904fa001c71e8f4d084a3d4a007cb4712ea13a42e5819080031854306836b000a049c00181d50242045c28d82c9007609a4000802700f21094003821d213a1f540dd80450922128c01b83fd03a2023a003c067007e0d6c356805b240e015a002c36b05920014007860d0c2a185c243801b003e0044087800300860eec2038007047e0f8a003ce1d1cf239ac21282ab000d007e00d8005017e0daa00dc00f0c2e00141b5828b23d204b4025801a801f0dac0028107003e0daa002c2c906d606740078125053a20941488357000a0112007d12700460dac014827b001d00a626d836a801f00a4007836b0592067c0ae90c501a900a60078115004603ac08c836b0592067401484150a86011401980f90c0e186a011c36b001e045408c82c9033a18546f48415008a449c02180590b320f8a007c00f0c2e0c0c096400f805a0b241b5800f0a7e0d3c096817f0c32136c0f989a317421254253867301520ffa007c36b0592003c2bd82cc801f00b40f8836b05920bc400780730ae20104011400f86d6003c01584da804705940718023005e125425381690ce208dc054826e805b0dac164819d07da0b9402782eb00e605ec29f8029005a01060b3832f038500b60b282eb009e06740f88023005e12545aa81508053046408a819f082a03e4022401b822a047430a836b0592006c0b491b7008e05a400b8029005a0a8c07b8312805318d4170401b9742069a003ca17001602b2001c0030466005a001c003000e0a7c1e08016800f01340034003809a000c003c61700f9000e00b83c100360134001866f000e094403780fb0006158430c81d3002e147459e4007800600a4003801b0e6a08e402a826e805309143a6806f0082033c026820b00510106026820b00c1006e031801b0f120134020807d8c2a00a2031c01b04ce1e24026806f04a2018200dc01b187230dc031820280c3185c01440418256348a00dcd0300060a1c698874d1a7a005c02082510ae201bc1b78d691aae116c00d87871ac600e435f8fdb022e3442020c017009a00a4020845b00dd010600180171a060a1c698874d045a01046ab404d802e01f4026806f045a0184040801700c20f02040c29f048a0104137407d88ea013600b845b1f5a0b24030804d0086067414f8757031e08a41f0404d88b6013409090c51f9e0f6a030c07d00c20f6203ec27f002d019e053800b149d018e284801680c32ccc00b4055802e0106020805480bf09fc1ec40558062006c02182ed04ae11d402a805f016e040c50a805d0436185c306857704561d6202fcdfb22c601643b580451ff20fec6fb405d806202dc043808b1499015623a80311aca340c33380b7010e01640458c411499006e30a86190c1e005c001803d0082015469e8d691ac616fc18d8d110086122c128801b1a61015630a8041006218647d6804305da09442db868d008a442c23a817502060fe46fb40418592010a01bc39f012100be0af80228053105402f8044804705940114019803201bc0ce8029024a04740908415008a00bc01b83f91d6900de00c806f005204940908eb8805f00640378029023a04846934029803201bc0148d0b024e36ba014c0291bbe1d340498dd0805337ec00c819d04b2076c1818d0b005e384420a8028805f0064037812b1b5d00a62088044803303bc0148dd1005e00646c781171b5d006607780cd1bbe03cc70a8dfb013e00646f3833d0396098a00cc0ef005237440798e151bf603346ef80371bf6356418485450b1e088c70b8019164e0b8c3958337008100a606680ef1bbe03cc70a85c11bf6) (ReplayFast.packedGroup 3 0xc0e9837b00120174599805f0025000e003800100de0014127800304a2185c13781db0cce0042003c01504ea1bcc13a80050002006c00a80170d2615ec0038053238d001e0378251003a093c0018019002601141448006802f006c000806f000a093c032827504a237a4194801e800b000400d8015004209d401186910c2e01a400280168047000423a402188ea01e200fc0310032004c02280fd1a29007616e8f96800b05dc0558275044a00540a980050506316c101401b8012006c02280010062110c01e814d0181006e004843f1f710066037824f04a2105200ac5090011004e7058d091c22105403d400f8112)) (q (ReplayFast.packedGroup 2 0x86c00240018122000404a400380062e9a002c2f5018500060058001000a0302000c009000e00040184007801603ec02480c3001e2ccc00390a9008a1df403884430dd22d7a007c00b0092030c076818d02fa0142003d0771666003c0184005807a0022001c00108ea00040378005049e09440f8801b000e) (ReplayFast.packedGroup 0 0x4004800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27206 : (runProg 6 (evenMask 217) (s27206,get4 s27206 0) p27206).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z907 u26 26),(R Z5085 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1862,Z5773,Z1862,Z1862⟩,⟨(R u120 Z2821 120),(R Z7007 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z172,(R Z4382 u87 87),Z172,Z172⟩,⟨Z1105,(R Z5232 u87 87),Z1105,Z1105⟩,⟨(R u43 Z2212 43),(R Z6244 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),(R Z7312 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z360,(R Z4761 u78 78),Z360,Z360⟩,⟨Z1371,(R Z5420 u87 87),Z1371,Z1371⟩,⟨(R u45 Z2330 45),(R Z6721 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,Z7483,Z3458,Z3458⟩⟩,⟨⟨Z613,(R Z4920 u78 78),Z613,Z613⟩,⟨Z1582,(R Z5544 u87 87),Z1582,Z1582⟩,⟨(R u49 Z2576 49),(R Z6885 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3691,(R Z7783 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z5128 u78 78),Z982,Z982⟩,⟨(R Z1939 u102 102),(R (R Z5836 u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2942,(R Z7055 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4522 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1159,Z5274,Z1159,Z1159⟩,⟨(R u107 Z2237 107),Z6328,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3260 u128 128),(R (R Z7358 u16 16) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4799 u87 87),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1422,Z5455,Z1422,Z1422⟩,⟨Z2476,(R (R Z6769 u16 16) u92 92),Z2476,Z2476⟩,⟨Z3506,(R Z7579 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z692 u16 16),Z4956,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1608,(R Z5571 u87 87),Z1608,Z1608⟩,⟨Z2652,(R Z6917 u16 16),Z2652,Z2652⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4180 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1009,Z1009⟩,⟨Z2054,Z6020,Z2054,Z2054⟩,⟨Z2999,Z7120,Z2999,Z2999⟩⟩,⟨⟨(R Z272 u38 38),Z4620,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5337 u87 87),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u107 Z2270 107),(R Z6416 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3327,(R Z7392 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z477,(R (R Z4841 u38 38) u102 102),Z477,Z477⟩,⟨Z1487,(R (R Z5481 u38 38) u102 102),Z1487,Z1487⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3578,(R Z7603 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z767,(R (R Z4994 u38 38) u102 102),Z767,Z767⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5682 u38 38) u102 102),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2688 49),Z6940,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4296,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1065,Z5203,Z1065,Z1065⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6088,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u64 Z3063 64),Z7219,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z323,Z4708,Z323,Z323⟩,⟨(R u90 Z1287 90),Z5381,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2311 45),(R Z6580 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3392,Z7436,Z3392,Z3392⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4876 u38 38) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1533,(R Z5522 u87 87),Z1533,Z1533⟩,⟨(R u49 Z2528 49),(R Z6849 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,Z7708,Z3620,Z3620⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z5033 u38 38) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1782 u102 102),(R (R Z5731 u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6967,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z926 90),(R Z5097 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1876,(R (R Z5790 u38 38) u102 102),Z1876,Z1876⟩,⟨(R u120 Z2867 120),Z7014,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z184,(R Z4404 u87 87),Z184,Z184⟩,⟨Z1115,(R (R Z5250 u38 38) u102 102),Z1115,Z1115⟩,⟨(R u43 Z2224 43),(R Z6264 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3201 126),(R (R Z7322 u16 16) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4773,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1397,(R Z5425 u87 87),Z1397,Z1397⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6725,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3464,(R Z7513 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R Z617 u92 92),Z4934,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1586,(R Z5550 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2602 113),(R Z6891 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3710,(R Z7789 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z5137 u78 78),Z986,Z986⟩,⟨Z2020,Z5960,Z2020,Z2020⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7064 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4550,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1163,(R (R Z5289 u38 38) u102 102),Z1163,Z1163⟩,⟨(R u107 Z2241 107),Z6340,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3270 64),(R (R Z7364 u16 16) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4805 u38 38) u102 102),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1432,Z5463,Z1432,Z1432⟩,⟨(R Z2484 u128 128),(R Z6775 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3521,(R (R Z7588 u92 92) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z697 u16 16),Z4960,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1617,(R Z5578 u87 87),Z1617,Z1617⟩,⟨(R u120 Z2661 120),(R (R Z6923 u16 16) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4200 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1021 88),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z2072 u38 38) u56 56),Z6042,(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨(R u43 Z3018 43),(R Z7140 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4629 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5358,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R u107 Z2274 107),Z6426,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3352,(R Z7402 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z488 90),Z4849,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1503,(R (R Z5487 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2515 113),Z6810,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7610,Z3589,Z3589⟩⟩,⟨⟨Z775,Z5003,Z775,Z775⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5697,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2712 113),Z6946,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1088,Z5211,Z1088,Z1088⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6116,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,(R Z7293 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z333,Z4740,Z333,Z333⟩,⟨(R u90 Z1343 90),Z5389,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z2315 109),(R Z6592 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,(R Z7449 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4882 u38 38) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1544 u26 26) u62 62),(R Z5526 u87 87),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u49 Z2532 49),(R Z6853 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R (R Z7736 u92 92) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5055,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),Z5746,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6988,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R Z5105 u78 78) u87 87),Z941,Z941⟩,⟨Z1884,(R (R Z5817 u38 38) u102 102),Z1884,Z1884⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7022,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z189,Z4472,Z189,Z189⟩,⟨Z1127,Z5258,Z1127,Z1127⟩,⟨(R u107 Z2228 107),Z6298,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z7327 u16 16),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z383,(R Z4785 u87 87),Z383,Z383⟩,⟨(R Z1408 u92 92),Z5443,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6739 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3491,(R Z7526 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u45 Z634 45),Z4942,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1590,(R (R (R Z5559 u38 38) u87 87) u102 102),Z1590,Z1590⟩,⟨(R u113 Z2616 113),Z6897,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3719,Z7798,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4144 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R Z5143 u78 78),Z992,Z992⟩,⟨Z2032,Z5978,Z2032,Z2032⟩,⟨(R u126 Z2983 126),Z7078,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z247,Z4568,Z247,Z247⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨(R u43 Z2246 43),(R Z6368 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (R Z7368 u16 16) u94 94),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4816 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1436 u26 26),Z5468,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u49 Z2491 49),(R Z6784 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3536,(R Z7593 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z748 u16 16),(R Z4967 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1622 u87 87),Z5660,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2669,(R Z6928 u16 16),Z2669,Z2669⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4224 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1028 88),(R Z5177 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u120 Z2083 120),(R Z6066 u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3035 107),Z7152,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z300,(R (R Z4639 u38 38) u102 102),Z300,Z300⟩,⟨(R Z1275 u26 26),Z5370,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2278 107),Z6436,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3375,(R Z7413 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z507 u78 78),Z4858,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1514 u94 94),Z5493,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2520 113),Z6816,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3602,Z7623,Z3602,Z3602⟩⟩,⟨⟨Z810,Z5009,Z810,Z810⟩,⟨Z1731,Z5712,Z1731,Z1731⟩,⟨(R u113 Z2719 113),Z6954,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3847⟩⟩,⟨⟨⟨Z159,Z4346,Z159,Z159⟩,⟨Z1093,Z5216,Z1093,Z1093⟩,⟨Z2177,(R Z6136 u94 94),Z2177,Z2177⟩,⟨(R Z3102 u92 92),(R Z7300 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z348,Z4748,Z348,Z348⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z5396 u38 38) u102 102),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,(R Z7455 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R Z587 u16 16),Z4902,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1574,(R Z5532 u87 87),Z1574,Z1574⟩,⟨(R u113 Z2552 113),Z6860,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3654,(R Z7771 u94 94),Z3654,Z3654⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5070 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z5758,Z1833,Z1833⟩,⟨Z2807,(R Z6997 u92 92),Z2807,Z2807⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,(R (R Z5110 u78 78) u87 87),Z959,Z959⟩,⟨Z1888,(R (R Z5825 u38 38) u102 102),Z1888,Z1888⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7029,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z194,Z4510,Z194,Z194⟩,⟨(R u88 Z1134 88),Z5267,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u107 Z2233 107),(R Z6314 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3220 64),(R (R Z7344 u16 16) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u88 Z389 88),Z4792,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1418,Z5447,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6751,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3498,(R Z7533 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u109 Z663 109),Z4949,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,(R (R (R Z5565 u38 38) u87 87) u102 102),Z1601,Z1601⟩,⟨Z2648,(R Z6907 u92 92),Z2648,Z2648⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R Z5150 u78 78),Z999,Z999⟩,⟨Z2046,(R Z5996 u94 94),Z2046,Z2046⟩,⟨(R u90 Z2988 90),(R Z7098 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z268,Z4580,Z268,Z268⟩,⟨(R Z1173 u24 24),(R Z5330 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u43 Z2250 43),Z6406,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3319,(R Z7383 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z463,(R Z4823 u87 87),Z463,Z463⟩,⟨Z1467,Z5475,Z1467,Z1467⟩,⟨(R u49 Z2502 49),Z6793,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3557,(R Z7599 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z755,(R Z4976 u87 87),Z755,Z755⟩,⟨Z1626,Z5667,Z1626,Z1626⟩,⟨Z2674,Z6935,Z2674,Z2674⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4250,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R Z5194 u87 87),Z1042,Z1042⟩,⟨(R u120 Z2094 120),Z6078,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3044 107),(R (R Z7179 u16 16) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z310,Z4676,Z310,Z310⟩,⟨(R u90 Z1281 90),Z5375,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 Z2300 45),(R (R Z6536 u92 92) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3384,Z7418,Z3384,Z3384⟩⟩,⟨⟨(R u43 Z531 43),Z4865,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1518,Z5500,Z1518,Z1518⟩,⟨(R u49 Z2524 49),(R Z6842 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,(R Z7700 u94 94),Z3615,Z3615⟩⟩,⟨⟨Z821,(R (R Z5021 u38 38) u102 102),Z821,Z821⟩,⟨(R Z1778 u102 102),(R (R Z5725 u38 38) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2731,(R Z6962 u94 94),Z2731,Z2731⟩,Z3861⟩⟩,⟨⟨⟨Z164,Z4366,Z164,Z164⟩,⟨Z1101,(R Z5223 u87 87),Z1101,Z1101⟩,⟨Z2203,Z6182,Z2203,Z2203⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7304 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4757 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,Z5409,Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z6715 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,Z7464,Z3451,Z3451⟩⟩,⟨⟨Z596,(R Z4910 u78 78),Z596,Z596⟩,⟨Z1578,(R Z5539 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2556 113),Z6870,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3683,(R Z7777 u94 94),Z3683,Z3683⟩⟩,⟨⟨Z883,(R Z5078 u78 78),Z883,Z883⟩,⟨Z1850,(R (R Z5765 u38 38) u102 102),Z1850,Z1850⟩,⟨(R u120 Z2815 120),(R Z7003 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4007,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z908 u26 26),(R Z5087 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1864,Z5778,Z1864,Z1864⟩,⟨Z2827,Z7009,Z2827,Z2827⟩⟩,⟨⟨Z176,(R Z4388 u87 87),Z176,Z176⟩,⟨Z1112,(R Z5234 u87 87),Z1112,Z1112⟩,⟨(R u43 Z2213 43),(R (R Z6253 u16 16) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3145 109),(R Z7315 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z366,(R Z4763 u78 78),Z366,Z366⟩,⟨Z1383,(R Z5421 u87 87),Z1383,Z1383⟩,⟨(R u45 Z2333 45),(R Z6722 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,(R Z7492 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z614 u92 92),Z4922,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1583,(R Z5545 u87 87),Z1583,Z1583⟩,⟨(R u49 Z2579 49),Z6886,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3696,(R Z7784 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4090 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z983 u87 87),(R (R (R Z5130 u38 38) u78 78) u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨Z2946,(R (R Z7058 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4524 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1160,Z5276,Z1160,Z1160⟩,⟨(R u107 Z2238 107),Z6330,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3261 u128 128),(R (R Z7360 u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z394,Z4801,Z394,Z394⟩,⟨Z1423,(R (R Z5456 u38 38) u102 102),Z1423,Z1423⟩,⟨Z2479,(R (R Z6770 u16 16) u94 94),Z2479,Z2479⟩,⟨Z3510,Z7580,Z3510,Z3510⟩⟩,⟨⟨(R Z693 u16 16),Z4957,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,(R Z5572 u87 87),Z1610,Z1610⟩,⟨(R Z2653 u56 56),(R Z6918 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4188 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),(R Z5162 u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2056,Z6032,Z2056,Z2056⟩,⟨(R u43 Z3005 43),(R (R Z7128 u92 92) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4624 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z5339 u87 87),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u107 Z2271 107),Z6418,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩,⟨⟨(R Z480 u26 26),Z4844,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1488,(R (R Z5482 u38 38) u102 102),Z1488,Z1488⟩,⟨(R u113 Z2511 113),Z6802,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3581,Z7605,Z3581,Z3581⟩⟩,⟨⟨Z772,Z4997,Z772,Z772⟩,⟨(R u88 Z1659 88),(R (R Z5684 u38 38) u102 102),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2694 49),Z6941,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4302,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1067,Z5207,Z1067,Z1067⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6092,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3065 64),Z7224,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z328,Z4728,Z328,Z328⟩,⟨Z1306,(R (R Z5382 u38 38) u102 102),Z1306,Z1306⟩,⟨(R u45 Z2312 45),(R Z6584 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3393,Z7440,Z3393,Z3393⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4877 u38 38) u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1540 u26 26),(R Z5523 u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2529 49),(R Z6850 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R (R Z7733 u92 92) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z5035 u38 38) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,Z5733,Z1784,Z1784⟩,⟨(R (R Z2759 u38 38) u62 62),Z6968,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4015,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z927 90),(R Z5101 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1879,(R (R Z5791 u38 38) u102 102),Z1879,Z1879⟩,⟨(R u120 Z2869 120),Z7016,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z185,(R Z4410 u87 87),Z185,Z185⟩,⟨(R u88 Z1122 88),Z5253,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u43 Z2225 43),(R Z6276 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7323 u16 16) u94 94),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4774,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1403,(R Z5426 u87 87),Z1403,Z1403⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6726,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3465,Z7517,Z3465,Z3465⟩⟩,⟨⟨Z618,(R Z4938 u87 87),Z618,Z618⟩,⟨Z1587,(R (R (R Z5551 u38 38) u87 87) u102 102),Z1587,Z1587⟩,⟨(R u113 Z2603 113),(R Z6892 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3715,(R Z7791 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,Z4110,Z35,Z35⟩,⟨(R Z988 u87 87),(R Z5138 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2021,(R Z5968 u16 16),Z2021,Z2021⟩,⟨(R u126 Z2973 126),(R Z7065 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4552,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1164,(R (R Z5291 u38 38) u102 102),Z1164,Z1164⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨(R u64 Z3271 64),(R (R Z7365 u16 16) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u88 Z399 88),Z4810,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1433,Z5464,Z1433,Z1433⟩,⟨(R Z2485 u128 128),Z6779,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3522,(R Z7589 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z724,Z4961,Z724,Z724⟩,⟨(R Z1619 u87 87),(R Z5580 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2662,(R Z6925 u16 16),Z2662,Z2662⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4210,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1022 88),(R (R (R Z5169 u38 38) u78 78) u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2075 u38 38) u56 56),Z6044,(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨(R u107 Z3028 107),(R Z7141 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4632 u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5360,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u107 Z2275 107),Z6430,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3357,Z7406,Z3357,Z3357⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4851 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1506,Z5488,Z1506,Z1506⟩,⟨(R u113 Z2516 113),Z6811,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,Z7615,Z3591,Z3591⟩⟩,⟨⟨Z776,(R (R Z5004 u38 38) u102 102),Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5701,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2713 113),(R Z6949 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3842⟩⟩,⟨⟨⟨Z139,Z4336,Z139,Z139⟩,⟨(R Z1089 u87 87),Z5212,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2155,Z6118,Z2155,Z2155⟩,⟨(R Z3099 u128 128),(R Z7294 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z335,Z4741,Z335,Z335⟩,⟨(R u90 Z1353 90),(R (R Z5391 u38 38) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2316 109),Z6608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,(R Z7451 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z565,Z4886,Z565,Z565⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5527 u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u113 Z2549 113),Z6856,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R (R Z7737 u92 92) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),Z5751,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z6992 u92 92) u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,(R (R Z5106 u78 78) u87 87),Z953,Z953⟩,⟨Z1885,(R (R Z5820 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u120 Z2878 120),Z7023,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z190,(R (R Z4484 u38 38) u102 102),Z190,Z190⟩,⟨Z1128,(R (R Z5260 u38 38) u102 102),Z1128,Z1128⟩,⟨(R u107 Z2229 107),Z6300,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7328 u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z384,Z4789,Z384,Z384⟩,⟨(R Z1409 u92 92),Z5444,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6740,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3493,(R Z7527 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4944 u38 38) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1591,(R (R (R Z5560 u38 38) u87 87) u102 102),Z1591,Z1591⟩,⟨(R u113 Z2617 113),Z6898,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3721,Z7803,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4146 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,(R Z5145 u78 78),Z993,Z993⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,⟨(R u126 Z2984 126),(R Z7085 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z249,Z4570,Z249,Z249⟩,⟨Z1168,(R (R Z5319 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u43 Z2247 43),Z6372,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R Z3289 u56 56) 64),(R Z7374 u16 16),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4817 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1438,Z5470,Z1438,Z1438⟩,⟨(R u49 Z2494 49),Z6787,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3540,(R Z7595 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R Z749 u16 16),(R Z4968 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1623 u87 87),Z5662,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u120 Z2671 120),(R Z6930 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4234,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z5184 u78 78),Z1031,Z1031⟩,⟨(R u120 Z2085 120),(R Z6068 u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3037 107),Z7158,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z303,(R (R Z4640 u38 38) u102 102),Z303,Z303⟩,⟨(R Z1276 u26 26),Z5372,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2294,Z6438,Z2294,Z2294⟩,⟨Z3376,(R Z7414 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4860 u38 38) u102 102),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1515 u94 94),Z5494,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2521 113),(R Z6830 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3604,Z7624,Z3604,Z3604⟩⟩,⟨⟨Z811,Z5011,Z811,Z811⟩,⟨(R Z1754 u38 38),Z5714,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2720 113),Z6955,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3848⟩⟩,⟨⟨⟨Z160,Z4348,Z160,Z160⟩,⟨(R Z1094 u87 87),Z5217,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2178,Z6140,Z2178,Z2178⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7301 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),Z4750,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5398,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z7456 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z588 u16 16),(R Z4905 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1575,(R (R (R Z5534 u38 38) u87 87) u102 102),Z1575,Z1575⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3656,(R Z7772 u94 94),Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R Z5761 u38 38) u102 102),Z1837,Z1837⟩,⟨(R Z2808 u56 56),(R Z6999 u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5112 u78 78) u87 87),Z960,Z960⟩,⟨Z1889,(R (R Z5827 u38 38) u102 102),Z1889,Z1889⟩,⟨(R (R u120 Z2887 120) u128 128),Z7031,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z4514,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1137 88),(R (R Z5269 u38 38) u102 102),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u107 Z2234 107),(R Z6316 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,(R (R (R Z7353 u16 16) u92 92) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z390,Z4794,Z390,Z390⟩,⟨Z1419,Z5449,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6758,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3500,(R Z7534 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u109 Z664 109),Z4951,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1602,(R Z5566 u87 87),Z1602,Z1602⟩,⟨(R Z2649 u56 56),(R Z6908 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,(R Z5152 u78 78),Z1003,Z1003⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨(R u126 Z2989 126),Z7101,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4588,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1238 88),(R Z5331 u87 87),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u43 Z2251 43),(R Z6410 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3320,(R Z7384 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z466,(R Z4825 u87 87),Z466,Z466⟩,⟨Z1468,Z5476,Z1468,Z1468⟩,⟨(R u49 Z2505 49),(R Z6796 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R Z7600 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z756,(R Z4978 u87 87),Z756,Z756⟩,⟨(R u64 Z1629 64),Z5669,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2678,(R Z6936 u92 92),Z2678,Z2678⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4258 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1044,Z5196,Z1044,Z1044⟩,⟨(R u120 Z2095 120),Z6080,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u107 Z3045 107),(R Z7184 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z320,Z4692,Z320,Z320⟩,⟨(R u90 Z1283 90),Z5376,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 Z2301 45),(R Z6552 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,Z7419,Z3385,Z3385⟩⟩,⟨⟨(R u43 Z532 43),Z4867,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1521,Z5502,Z1521,Z1521⟩,⟨(R u49 Z2525 49),(R Z6843 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3616,(R Z7701 u94 94),Z3616,Z3616⟩⟩,⟨⟨Z822,Z5026,Z822,Z822⟩,⟨(R Z1779 u102 102),(R (R Z5726 u38 38) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2734,Z6963,Z2734,Z2734⟩,Z3866⟩⟩,⟨⟨⟨Z165,Z4368,Z165,Z165⟩,⟨Z1102,(R Z5224 u87 87),Z1102,Z1102⟩,⟨Z2204,(R Z6236 u16 16),Z2204,Z2204⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7307 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨Z1361,Z5411,Z1361,Z1361⟩,⟨(R u109 Z2326 109),Z6716,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,Z7475,Z3452,Z3452⟩⟩,⟨⟨Z602,(R (R (R Z4913 u38 38) u78 78) u102 102),Z602,Z602⟩,⟨Z1579,(R Z5541 u87 87),Z1579,Z1579⟩,⟨(R u113 Z2557 113),Z6871,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,(R Z7778 u94 94),Z3684,Z3684⟩⟩,⟨⟨(R Z904 u26 26),(R Z5079 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1853,(R (R Z5767 u38 38) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2816 120),(R Z7004 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z920 90),(R (R Z5088 u78 78) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1870,Z5780,Z1870,Z1870⟩,⟨Z2830,Z7011,Z2830,Z2830⟩⟩,⟨⟨Z178,(R (R (R Z4392 u38 38) u87 87) u102 102),Z178,Z178⟩,⟨Z1113,Z5247,Z1113,Z1113⟩,⟨(R u43 Z2214 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3147 109),(R Z7316 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4765 u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1384,(R (R (R Z5423 u38 38) u87 87) u102 102),Z1384,Z1384⟩,⟨(R u45 Z2336 45),Z6723,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,Z7493,Z3462,Z3462⟩⟩,⟨⟨(R Z615 u92 92),Z4926,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1584,(R Z5546 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2587 49),Z6887,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3707,(R Z7787 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4092 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z984 u87 87),(R Z5133 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2006,Z5867,Z2006,Z2006⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7059 u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R (R Z5286 u38 38) u102 102),Z1161,Z1161⟩,⟨(R u107 Z2239 107),Z6332,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3262 u128 128),(R (R Z7362 u16 16) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u88 Z395 88),Z4802,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1430,Z5459,Z1430,Z1430⟩,⟨(R Z2482 u128 128),(R Z6773 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3517,Z7583,Z3517,Z3517⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4958 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1611,(R Z5574 u87 87),Z1611,Z1611⟩,⟨(R Z2654 u56 56),(R Z6919 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4194,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1016 88),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2058,(R Z6038 u16 16),Z2058,Z2058⟩,⟨(R u43 Z3009 43),(R Z7129 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4626 u38 38) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1244 88),Z5352,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u107 Z2272 107),Z6420,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3339,Z7400,Z3339,Z3339⟩⟩,⟨⟨(R Z483 u26 26),Z4846,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1489,(R (R Z5483 u38 38) u102 102),Z1489,Z1489⟩,⟨(R u113 Z2512 113),Z6807,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3583,Z7607,Z3583,Z3583⟩⟩,⟨⟨Z773,Z4999,Z773,Z773⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5686 u38 38) u102 102),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2700 49),Z6942,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4310,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R Z5208 u87 87),Z1076,Z1076⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3067,Z7225,Z3067,Z3067⟩⟩,⟨⟨Z330,(R Z4733 u78 78),Z330,Z330⟩,⟨(R u90 Z1341 90),Z5385,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2313 109),(R Z6586 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3394,(R (R Z7444 u92 92) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4878 u38 38) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R (R Z5524 u38 38) u87 87) u102 102),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2530 49),(R Z6851 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R (R Z7734 u92 92) u94 94),Z3635,Z3635⟩⟩,⟨⟨(R Z827 u78 78),Z5048,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),Z5738,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6983 u94 94),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4020 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R (R Z5103 u78 78) u87 87),Z932,Z932⟩,⟨Z1881,(R (R Z5793 u38 38) u102 102),Z1881,Z1881⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7017,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z187,(R Z4418 u87 87),Z187,Z187⟩,⟨(R u88 Z1124 88),Z5255,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u107 Z2226 107),(R Z6284 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R Z7325 u16 16),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z380,Z4779,Z380,Z380⟩,⟨Z1404,(R Z5428 u87 87),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6727,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3488,(R (R Z7522 u92 92) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u45 Z622 45),Z4940,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1588,(R Z5553 u87 87),Z1588,Z1588⟩,⟨(R u113 Z2605 113),Z6893,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3716,(R Z7792 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R (R Z5140 u38 38) u78 78) u102 102),Z989,Z989⟩,⟨Z2022,Z5972,Z2022,Z2022⟩,⟨(R u90 Z2976 90),Z7069,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4558 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1165,Z5295,Z1165,Z1165⟩,⟨(R u43 Z2243 43),Z6352,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3274 64),(R (R Z7366 u16 16) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z401,Z4812,Z401,Z401⟩,⟨(R Z1434 u26 26),(R (R Z5465 u38 38) u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R Z2486 u128 128),Z6780,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3524,(R Z7590 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R Z746 u16 16),Z4963,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1620 u87 87),(R Z5585 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u120 Z2665 120),(R Z6926 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1025,Z1025⟩,⟨Z2080,Z6050,Z2080,Z2080⟩,⟨(R u107 Z3031 107),(R Z7142 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4637 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5362,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u107 Z2276 107),Z6432,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3359,Z7407,Z3359,Z3359⟩⟩,⟨⟨(R u90 Z501 90),Z4854,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1507,Z5489,Z1507,Z1507⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3598,Z7618,Z3598,Z3598⟩⟩,⟨⟨Z808,Z5005,Z808,Z808⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5709 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2714 113),(R Z6950 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3843⟩⟩,⟨⟨⟨Z141,(R (R Z4338 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1090 u87 87),Z5213,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2175,Z6120,Z2175,Z2175⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7297 u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z341,(R (R Z4743 u38 38) u102 102),Z341,Z341⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z5392 u38 38) u102 102),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u109 Z2317 109),Z6616,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7453 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z579,Z4895,Z579,Z579⟩,⟨Z1572,(R Z5529 u87 87),Z1572,Z1572⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3652,(R (R Z7738 u92 92) u94 94),Z3652,Z3652⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5753 u38 38) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 Z2778 126),(R Z6993 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,(R (R (R (R Z5107 u38 38) u78 78) u87 87) u102 102),Z957,Z957⟩,⟨Z1886,(R (R Z5822 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7027,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z192,Z4494,Z192,Z192⟩,⟨Z1131,Z5263,Z1131,Z1131⟩,⟨(R u107 Z2230 107),(R Z6310 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7330 u16 16),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u88 Z385 88),Z4790,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1410 u92 92),Z5445,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6742,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3495,(R Z7531 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u109 Z659 109),Z4946,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1592,(R (R (R Z5561 u38 38) u87 87) u102 102),Z1592,Z1592⟩,⟨Z2626,(R Z6901 u16 16),Z2626,Z2626⟩,⟨Z3724,Z7819,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4150 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R Z5147 u78 78),Z997,Z997⟩,⟨Z2043,(R Z5992 u92 92),Z2043,Z2043⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7086 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z258,Z4572,Z258,Z258⟩,⟨(R Z1169 u24 24),(R Z5328 u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u43 Z2248 43),Z6384,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3317,(R Z7378 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z455,(R (R (R Z4818 u38 38) u87 87) u102 102),Z455,Z455⟩,⟨(R Z1439 u26 26),(R (R Z5473 u38 38) u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3553,(R Z7597 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z750,(R Z4970 u87 87),Z750,Z750⟩,⟨(R Z1624 u87 87),(R (R Z5664 u38 38) u102 102),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u120 Z2672 120),Z6932,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨(R u88 Z1034 88),(R Z5186 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u120 Z2092 120),Z6070,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3041 107),(R Z7175 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z308,(R (R Z4648 u38 38) u102 102),Z308,Z308⟩,⟨(R Z1278 u26 26),Z5373,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2298 45),Z6440,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3378,Z7415,Z3378,Z3378⟩⟩,⟨⟨(R u43 Z519 43),Z4861,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1516 u94 94),Z5496,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2522,Z6833,Z2522,Z2522⟩,⟨Z3613,Z7630,Z3613,Z3613⟩⟩,⟨⟨Z812,(R (R Z5013 u38 38) u102 102),Z812,Z812⟩,⟨Z1755,Z5716,Z1755,Z1755⟩,⟨(R u113 Z2725 113),Z6960,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩⟩,⟨⟨⟨Z161,Z4350,Z161,Z161⟩,⟨Z1095,Z5219,Z1095,Z1095⟩,⟨Z2201,Z6152,Z2201,Z2201⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7302 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4752 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5402,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2323 109),Z6713,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,(R Z7457 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R Z590 u16 16),(R Z4906 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1576,(R Z5535 u87 87),Z1576,Z1576⟩,⟨(R u113 Z2554 113),Z6865,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3660,(R Z7773 u94 94),Z3660,Z3660⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5074 u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1840,(R (R Z5762 u38 38) u102 102),Z1840,Z1840⟩,⟨(R Z2809 u56 56),(R Z7001 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R Z5114 u78 78) u87 87),Z970,Z970⟩,⟨(R u109 Z1930 109),(R (R Z5829 u38 38) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2902 49),(R Z7053 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4516,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,Z5270,Z1140,Z1140⟩,⟨(R u107 Z2235 107),Z6320,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3255,(R (R Z7354 u16 16) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u88 Z391 88),Z4796,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1420,Z5451,Z1420,Z1420⟩,⟨Z2435,(R Z6764 u16 16),Z2435,Z2435⟩,⟨Z3501,(R Z7535 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z665 u78 78),(R Z4952 u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1604,(R Z5567 u87 87),Z1604,Z1604⟩,⟨(R Z2650 u56 56),Z6909,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4172 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,(R Z5154 u78 78),Z1004,Z1004⟩,⟨Z2048,Z6008,Z2048,Z2048⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7102,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4592 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1239 88),(R (R (R Z5332 u38 38) u87 87) u102 102),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u43 Z2252 43),(R Z6412 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3321,(R Z7388 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z472,Z4838,Z472,Z472⟩,⟨Z1471,Z5478,Z1471,Z1471⟩,⟨(R u113 Z2506 113),(R Z6797 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,(R Z7601 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z758,Z4991,Z758,Z758⟩,⟨(R u64 Z1632 64),(R (R Z5680 u38 38) u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2681,(R Z6937 u94 94),Z2681,Z2681⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4266,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,Z5197,Z1063,Z1063⟩,⟨(R Z2097 u102 102),Z6082,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3047,(R Z7217 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z321,Z4700,Z321,Z321⟩,⟨(R u90 Z1284 90),Z5377,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 Z2308 45),(R Z6560 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3388,Z7420,Z3388,Z3388⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4868 u38 38) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1522,Z5507,Z1522,Z1522⟩,⟨(R u49 Z2526 49),(R Z6844 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3617,(R Z7702 u94 94),Z3617,Z3617⟩⟩,⟨⟨Z823,(R (R Z5030 u38 38) u102 102),Z823,Z823⟩,⟨(R Z1780 u102 102),(R (R Z5727 u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z6965,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩,Z3868⟩⟩,⟨⟨⟨Z166,(R Z4378 u87 87),Z166,Z166⟩,⟨Z1103,(R Z5225 u87 87),Z1103,Z1103⟩,⟨Z2205,(R Z6240 u16 16),Z2205,Z2205⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7310 u16 16) u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z354,(R Z4759 u78 78),Z354,Z354⟩,⟨Z1362,Z5416,Z1362,Z1362⟩,⟨(R u109 Z2327 109),Z6718,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3454,Z7479,Z3454,Z3454⟩⟩,⟨⟨Z609,(R Z4916 u78 78),Z609,Z609⟩,⟨Z1580,(R Z5542 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2558 113),Z6872,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3688,(R Z7779 u94 94),Z3688,Z3688⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z5080 u38 38) u78 78) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1856,Z5769,Z1856,Z1856⟩,⟨(R u120 Z2818 120),(R Z7005 u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z3995 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4011,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z924 90),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1875,Z5787,Z1875,Z1875⟩,⟨(R Z2839 u87 87),Z7012,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z181,(R Z4402 u87 87),Z181,Z181⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R u43 Z2223 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3189 126),(R Z7321 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4767 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1385,(R Z5424 u87 87),Z1385,Z1385⟩,⟨(R u109 Z2356 109),Z6724,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3463,(R Z7512 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R Z616 u92 92),Z4927,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1585,(R Z5548 u87 87),Z1585,Z1585⟩,⟨(R u49 Z2588 49),Z6888,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,(R Z7788 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z985 u87 87),(R Z5135 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2018,Z5956,Z2018,Z2018⟩,⟨(R Z2970 u26 26),(R Z7062 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1162,(R (R Z5287 u38 38) u102 102),Z1162,Z1162⟩,⟨(R u107 Z2240 107),Z6336,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3263,(R (R Z7363 u16 16) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z396 88),Z4804,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1431,Z5461,Z1431,Z1431⟩,⟨Z2483,(R Z6774 u16 16),Z2483,Z2483⟩,⟨Z3519,Z7584,Z3519,Z3519⟩⟩,⟨⟨(R Z695 u16 16),Z4959,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1614,(R Z5576 u87 87),Z1614,Z1614⟩,⟨(R u120 Z2659 120),(R (R Z6922 u16 16) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1018,Z1018⟩,⟨Z2067,(R Z6040 u16 16),Z2067,Z2067⟩,⟨(R u43 Z3016 43),(R Z7139 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4628 u38 38) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5353,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u107 Z2273 107),Z6422,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3351,(R Z7401 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z484 u26 26),Z4848,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1490,(R (R Z5485 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2513 113),(R Z6809 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3585,Z7608,Z3585,Z3585⟩⟩,⟨⟨Z774,Z5001,Z774,Z774⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5693,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2708 113),Z6943,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1077,Z5210,Z1077,Z1077⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6112,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3070 64),(R Z7261 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z331,(R Z4737 u87 87),Z331,Z331⟩,⟨(R u90 Z1342 90),Z5387,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2314 109),(R Z6588 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R Z7448 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4880 u38 38) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1542 u26 26) u62 62),(R Z5525 u87 87),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u49 Z2531 49),(R Z6852 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,(R (R Z7735 u92 92) u94 94),Z3637,Z3637⟩⟩,⟨⟨(R Z829 u78 78),Z5050,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1815 107),Z5740,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 Z2769 126),Z6987,(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4031,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R Z5104 u78 78) u87 87),Z936,Z936⟩,⟨Z1882,(R (R Z5795 u38 38) u102 102),Z1882,Z1882⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7020,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z188,Z4470,Z188,Z188⟩,⟨(R u88 Z1125 88),Z5257,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z2227 107),Z6296,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z7326 u16 16),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u88 Z382 88),Z4781,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1407 u92 92),(R Z5430 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6735,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3489,(R Z7523 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u45 Z628 45),Z4941,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1589,(R Z5558 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2614 113),Z6896,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3718,Z7797,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4143 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,(R Z5141 u78 78),Z991,Z991⟩,⟨Z2026,Z5976,Z2026,Z2026⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7073 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z244,(R (R Z4560 u38 38) u102 102),Z244,Z244⟩,⟨Z1166,Z5304,Z1166,Z1166⟩,⟨(R u43 Z2245 43),(R Z6364 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3283 64),(R (R Z7367 u16 16) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z406,(R Z4815 u87 87),Z406,Z406⟩,⟨(R Z1435 u26 26),Z5467,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u49 Z2490 49),(R Z6783 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3525,(R Z7592 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R Z747 u16 16),Z4965,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1621,Z5658,Z1621,Z1621⟩,⟨(R u120 Z2666 120),(R Z6927 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4222 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1027 88),(R Z5173 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u120 Z2081 120),(R Z6064 u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3033 107),Z7149,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4638 u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1254,Z5368,Z1254,Z1254⟩,⟨(R u107 Z2277 107),Z6434,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z505 90),Z4856,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1513 u94 94),Z5491,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2518 113),Z6815,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3601,Z7619,Z3601,Z3601⟩⟩,⟨⟨Z809,Z5007,Z809,Z809⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5710,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2718 113),Z6951,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3845⟩⟩,⟨⟨⟨Z158,(R (R Z4340 u38 38) u102 102),Z158,Z158⟩,⟨(R Z1091 u87 87),(R (R Z5214 u38 38) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2176,(R Z6132 u92 92),Z2176,Z2176⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7298 u16 16) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z347 u87 87),Z4746,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z5394 u38 38) u102 102),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u109 Z2320 109),Z6620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,(R Z7454 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z586 u16 16),Z4897,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1573,(R Z5531 u87 87),Z1573,Z1573⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3653,(R (R Z7739 u92 92) u94 94),Z3653,Z3653⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),Z5755,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2787,(R Z6996 u92 92),Z2787,Z2787⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5108 u78 78) u87 87),Z958,Z958⟩,⟨Z1887,(R (R Z5823 u38 38) u102 102),Z1887,Z1887⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7028,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z193,Z4496,Z193,Z193⟩,⟨(R u88 Z1133 88),Z5265,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u107 Z2232 107),(R Z6312 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,(R (R Z7343 u16 16) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z387 88),(R (R Z4791 u38 38) u102 102),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R Z1411 u92 92),(R (R Z5446 u38 38) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6745,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3496,(R Z7532 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u109 Z660 109),Z4947,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1599,(R (R (R Z5563 u38 38) u87 87) u102 102),Z1599,Z1599⟩,⟨Z2628,Z6904,Z2628,Z2628⟩,⟨Z3733,Z7833,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z998,(R (R (R Z5149 u38 38) u78 78) u102 102),Z998,Z998⟩,⟨Z2044,(R Z5994 u94 94),Z2044,Z2044⟩,⟨(R u90 Z2987 90),Z7087,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z261,Z4578,Z261,Z261⟩,⟨(R Z1172 u24 24),(R Z5329 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u43 Z2249 43),Z6392,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R Z7379 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z4821 u87 87),Z459,Z459⟩,⟨Z1466,Z5474,Z1466,Z1466⟩,⟨(R u49 Z2496 49),Z6789,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3555,(R Z7598 u94 94),Z3555,Z3555⟩⟩,⟨⟨Z752,(R (R (R Z4971 u38 38) u87 87) u102 102),Z752,Z752⟩,⟨Z1625,Z5666,Z1625,Z1625⟩,⟨(R u120 Z2673 120),Z6933,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4242,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),(R Z5191 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2093,Z6072,Z2093,Z2093⟩,⟨(R u107 Z3042 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z309,Z4674,Z309,Z309⟩,⟨(R Z1279 u26 26),(R (R Z5374 u38 38) u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,Z7417,Z3382,Z3382⟩⟩,⟨⟨(R u43 Z522 43),Z4863,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1517 u94 94),Z5498,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2523 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,(R Z7689 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z813,Z5018,Z813,Z813⟩,⟨(R Z1756 u38 38),Z5722,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2726 113),(R Z6961 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3860⟩⟩,⟨⟨⟨Z162,Z4352,Z162,Z162⟩,⟨Z1100,Z5221,Z1100,Z1100⟩,⟨Z2202,Z6160,Z2202,Z2202⟩,⟨(R u45 Z3121 45),(R Z7303 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4754 u78 78) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5405,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u109 Z2324 109),Z6714,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R Z7458 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z591 u16 16),(R Z4909 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1577,(R Z5537 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,(R Z7776 u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5076 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,(R (R Z5763 u38 38) u102 102),Z1849,Z1849⟩,⟨(R Z2810 u56 56),(R Z7002 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4081,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5127 u78 78),Z971,Z971⟩,⟨(R u109 Z1931 109),(R (R Z5831 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2928 113),(R Z7054 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4520,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1146 u94 94),Z5272,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2236 107),Z6326,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3258 u128 128),(R (R Z7357 u16 16) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z392,Z4798,Z392,Z392⟩,⟨Z1421,Z5453,Z1421,Z1421⟩,⟨(R Z2457 u16 16),(R Z6766 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3505,(R Z7536 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z688,Z4954,Z688,Z688⟩,⟨Z1605,(R Z5569 u87 87),Z1605,Z1605⟩,⟨(R Z2651 u56 56),Z6912,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4178 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R Z5156 u78 78),Z1005,Z1005⟩,⟨Z2049,Z6012,Z2049,Z2049⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7119 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z271 u38 38),Z4604,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5335 u87 87),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u107 Z2269 107),(R Z6414 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z7390 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z474,Z4839,Z474,Z474⟩,⟨Z1477,Z5480,Z1477,Z1477⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R Z7602 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z764,Z4992,Z764,Z764⟩,⟨(R u64 Z1638 64),(R (R Z5681 u38 38) u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2682 49),Z6938,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4270,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,Z5198,Z1064,Z1064⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6084,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3052,(R Z7218 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z322,Z4706,Z322,Z322⟩,⟨(R u90 Z1286 90),Z5379,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2310 45),(R Z6572 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3390,(R Z7435 u94 94),Z3390,Z3390⟩⟩,⟨⟨(R u107 Z545 107),Z4873,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1527,(R Z5521 u87 87),Z1527,Z1527⟩,⟨(R u49 Z2527 49),(R Z6848 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3618,Z7707,Z3618,Z3618⟩⟩,⟨⟨(R Z824 u78 78),(R (R Z5031 u38 38) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R (R Z5729 u38 38) u102 102),Z1781,Z1781⟩,⟨(R (R Z2756 u56 56) u62 62),Z6966,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3875⟩⟩,⟨⟨⟨Z167,(R Z4380 u87 87),Z167,Z167⟩,⟨Z1104,(R Z5230 u87 87),Z1104,Z1104⟩,⟨Z2206,(R Z6242 u16 16),Z2206,Z2206⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7311 u16 16) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z357,(R (R (R Z4760 u38 38) u78 78) u102 102),Z357,Z357⟩,⟨Z1365,(R Z5419 u87 87),Z1365,Z1365⟩,⟨(R u109 Z2328 109),Z6720,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,Z7481,Z3455,Z3455⟩⟩,⟨⟨(R Z612 u92 92),(R Z4918 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1581,(R (R (R Z5543 u38 38) u87 87) u102 102),Z1581,Z1581⟩,⟨Z2575,Z6884,Z2575,Z2575⟩,⟨Z3690,(R Z7782 u94 94),Z3690,Z3690⟩⟩,⟨⟨Z906,(R Z5083 u78 78),Z906,Z906⟩,⟨Z1859,Z5771,Z1859,Z1859⟩,⟨(R u120 Z2819 120),(R Z7006 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z4003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27206 ok27206)
