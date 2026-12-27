import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s21653 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1008919577168183374) (lf 90119) (lf 90119)) (node (lf 131403384938639) (lf 7527172407557188288576) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 855758700152324104) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 1071964470836232252) (lf 2040053) (lf 2040053))) (node (node (lf 11476787339) (lf 105561572507672) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 950352988990685192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 7010528441314304147476) (lf 2056415) (lf 2056415)) (lf 70927023808609)) (node (node (lf 1269899) (lf 8265096195010743402526) (lf 1269899) (lf 1269899)) (node (lf 69823216705591) (lf 1044957720237375526) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443547813) (lf 8781695104366632828964) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 31339370061861) (lf 7822257252446690033710) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 127558314950736) (lf 1630279) (lf 1630279)) (node (lf 62129856700463) (lf 1153014971685634090) (lf 62129856700463) (lf 62129856700463)) (lf 109962102112280))) (node (node (node (lf 1597587) (lf 864777994168942616) (lf 1597587) (lf 1597587)) (node (lf 401449) (lf 9150539929242110165056) (lf 401449) (lf 401449)) (node (lf 64327135043605) (lf 1071931485487497224) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122617) (lf 1044939574134571070) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 113810124955783) (lf 1080987063388209176) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558553) (lf 1004392886386851854) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 6567806592340562624548) (lf 1843423) (lf 1843423)) (lf 141303956250817)) (node (node (lf 999903581552427150) (lf 837769590141796392) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911309471) (lf 1044951123436044330) (lf 105015911309471) (lf 105015911309471)) (node (lf 66528037642281) (lf 828753594928267302) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 837765199679471754) (lf 927837189206294574) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99135754527527676485861384) (lf 6493992579054663139336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080995317913600174) (lf 828759093828583472) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 878307491057238046))) (node (node (node (lf 13221666949) (lf 131948911853592) (lf 13221666949) (lf 13221666949)) (node (lf 11289920813158002606098) (lf 8855446071655795523656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023641) (lf 8707601871202370748430) (lf 2023641) (lf 2023641)) (lf 141303956054201)) (node (node (lf 5436219401) (lf 86869874638878) (lf 5436219401) (lf 5436219401)) (node (lf 16711688377) (lf 950352989795991572) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 9445525689442251440164) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 1351843) (lf 1080969471201902632) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 122607358312496) (lf 4362543153) (lf 4362543153)) (node (lf 9150666052579048063176) (lf 8707908129171172032550) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211631)) (node (node (lf 26941189349415) (lf 9150449851752004452406) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 747672310303211528) (lf 13758980235) (lf 13758980235)) (node (lf 70926084153393) (lf 8707908134668730171440) (lf 70926084153393) (lf 70926084153393)) (lf 1008913531129298998))) (node (node (node (lf 2751668233) (lf 1116992771199516696) (lf 2751668233) (lf 2751668233)) (node (lf 16443187365) (lf 1008919574685155406) (lf 16443187365) (lf 16443187365)) (node (lf 6510288969) (lf 855761998687207438) (lf 6510288969) (lf 6510288969)) (lf 17249034477)) (node (node (lf 3691241495) (lf 8264979101420431556638) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998013082) (lf 1044957720103157796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 1071946878650122276) (lf 7852597349) (lf 7852597349)) (lf 3260715)) (node (node (lf 127005875298439) (lf 1117009263874179112) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 122608700391484) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 8707664936990316838954) (lf 16846250155) (lf 16846250155)) (lf 3449251)) (node (node (lf 105015240155307) (lf 9150449853951027707962) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929432590) (lf 6789194527430081380360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255348851) (lf 1098979471933276216) (lf 8255348851) (lf 8255348851)) (lf 918839888039215168)))) (node (node (node (node (lf 1106053) (lf 1080987066810892384) (lf 1106053) (lf 1106053)) (node (lf 8781442908838841073806) (lf 9150485886046581620800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 1062924286098374664) (lf 6510223437) (lf 6510223437)) (node (lf 2007253) (lf 130849266335804) (lf 2007253) (lf 2007253))) (node (node (lf 1679499) (lf 1008916274136809496) (lf 1679499) (lf 1679499)) (node (lf 101717107859607) (lf 1004403881100640264) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 1153002877057728532) (lf 1728667) (lf 1728667)) (lf 70927023611969)) (node (node (lf 12550660251) (lf 9150666011339979096094) (lf 12550660251) (lf 12550660251)) (node (lf 34638307647519) (lf 950356289807319082) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047274535) (lf 6494019617145101828134) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 57728185999397) (lf 837765196658720814) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 1071984269629177960) (lf 15503843527) (lf 15503843527)) (node (lf 110620845065368920025317422) (lf 8781505956480817807402) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123156241842200))) (node (node (node (lf 4630585349) (lf 1008893184392282136) (lf 4630585349) (lf 4630585349)) (node (lf 925745) (lf 1008911878103760960) (lf 925745) (lf 925745)) (node (lf 134704470204565) (lf 8781695088973470040072) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950812216) (lf 9445777908613570691140) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927828394254614662) (lf 131949851967512) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136281) (lf 950356287928270862) (lf 66524279136281) (lf 66524279136281)) (node (lf 8657838161) (lf 8560054952304818077732) (lf 8657838161) (lf 8657838161)) (lf 3162371)) (node (node (lf 6509813785) (lf 1116992771199516712) (lf 6509813785) (lf 6509813785)) (node (lf 864796144299327646) (lf 1071972721200316458) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 108807751488355205487820840) (lf 9002839861568947552294) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3514795)) (node (node (lf 8633913991695749628042) (lf 9150593962542034059310) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595131529) (lf 7231862342004387381256) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 882802288551755824) (lf 62129856946281) (lf 62129856946281)) (lf 1008913529518686238))) (node (node (node (lf 2617368583) (lf 900815587817930776) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 8855365009061525962828) (lf 16308953267) (lf 16308953267)) (node (lf 1728663) (lf 8707610878401625505806) (lf 1728663) (lf 1728663)) (lf 9445854497302812229816)) (node (node (lf 3422724115) (lf 7600842271570151194654) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 1004396186398179364) (lf 34638710399019) (lf 34638710399019)) (node (lf 1925351) (lf 7010591500505180471332) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 1351717) (lf 927851479636181032) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 1071972721602969648) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117024664621465800) (lf 6789194546121779052586) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375473)) (node (node (lf 61026184060943) (lf 7822338321638029361206) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052440094493458500) (lf 9445480638052814864392) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 111225898279994892218925104) (lf 8560118010396182773810) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 900822190994817082))) (node (node (node (lf 9195012228) (lf 918836583665713176) (lf 9195012228) (lf 9195012228)) (node (lf 134152768077988) (lf 9150593983432754987092) (lf 134152768077988) (lf 134152768077988)) (node (lf 8120901657) (lf 1062927584633257998) (lf 8120901657) (lf 8120901657)) (lf 17181917428)) (node (node (lf 12282224791) (lf 7600923336363444011038) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1071979317867429924) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 8560145024297365651492) (lf 7315693605) (lf 7315693605)) (lf 3227955)) (node (node (lf 1035927981061849222) (lf 1117024657037197352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 127558314950716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194637) (lf 7010591503803715354666) (lf 7584194637) (lf 7584194637)) (lf 3416479)) (node (node (lf 97318524477583) (lf 8855337977568157040698) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998018190) (lf 8560081958509419560968) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1062950674377605176) (lf 16846315699) (lf 16846315699)) (lf 1008911880586788928)))) (node (node (node (node (lf 1597573) (lf 1117024662070427760) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 8855355995265201438784) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 855758701360300040) (lf 7583965257) (lf 7583965257)) (node (lf 16712130803) (lf 1153049056546455612) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154370575) (lf 954875276826345496) (lf 3154370575) (lf 3154370575)) (node (lf 7010591510958326464662) (lf 74772361379848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021966727823514) (lf 747687702123823140) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 70926084087873)) (node (node (lf 1261716) (lf 864786790262095912) (lf 1261716) (lf 1261716)) (node (lf 96111964126363120197550110) (lf 1004403883382341674) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638257863) (lf 8560054953404329705510) (lf 15638257863) (lf 15638257863)) (lf 3440975)) (node (node (lf 57727649128457) (lf 864786794422992942) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 1153052361456877678) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 1153014971685797930) (lf 132507192090799) (lf 132507192090799)) (lf 131948912074776))) (node (node (node (lf 1122437) (lf 95660598951960) (lf 1122437) (lf 1122437)) (node (lf 131954281685166) (lf 7600977402648716738632) (lf 131954281685166) (lf 131954281685166)) (node (lf 1098995421161226388) (lf 6125057700878335901710) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905775554793)) (node (node (lf 122889) (lf 837756396002148382) (lf 122889) (lf 122889)) (node (lf 66524279021593) (lf 116008006680590) (lf 66524279021593) (lf 66524279021593)) (node (lf 140752589668568) (lf 6789194542823244169252) (lf 140752589668568) (lf 140752589668568)) (lf 3285391)) (node (node (lf 532505) (lf 954865381221548072) (lf 532505) (lf 532505)) (node (lf 1581121) (lf 1153044111562899498) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205353373736) (lf 1044926379994873894) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178857)) (node (node (lf 4093992997) (lf 1116988373556199470) (lf 4093992997) (lf 4093992997)) (node (lf 1044945627757707400) (lf 8781388844198808289288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856913489) (lf 1071953475719888944) (lf 62129856913489) (lf 62129856913489)) (lf 107215269134376))) (node (node (node (lf 13355786375) (lf 1008901980485435416) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 954875279644983372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023623) (lf 765690007347609614) (lf 2023623) (lf 2023623)) (lf 2056315)) (node (node (lf 1220629) (lf 783713205037154334) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 1004403882979688484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 8781478931584518651940) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 88858040197222780681601030) (lf 109959619084328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624272048) (lf 122607492366386) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315742763) (lf 792726998274670634) (lf 7315742763) (lf 7315742763)) (lf 3178869)) (node (node (lf 34637770743823) (lf 8855392018564662329398) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980293) (lf 765686707470549000) (lf 13758980293) (lf 13758980293)) (node (lf 141303419363505) (lf 8560145031993947045938) (lf 141303419363505) (lf 141303419363505)) (lf 927848738104918074))) (node (node (node (lf 13422895238) (lf 1116994970222805016) (lf 13422895238) (lf 13422895238)) (node (lf 1499191) (lf 9150666047623862812768) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 9002866869972572291086) (lf 15101272265) (lf 15101272265)) (lf 70927023726655)) (node (node (lf 3825410069) (lf 864777998329970718) (lf 3825410069) (lf 3825410069)) (node (lf 69823350956091) (lf 1004396186532397094) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 8560172045895129923620) (lf 15906709733) (lf 15906709733)) (lf 3211577)) (node (node (lf 22542605918217) (lf 7084369475098456277038) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 140751649374268) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726093) (lf 9445561721537805353002) (lf 15906726093) (lf 15906726093)) (lf 3441023)) (node (node (lf 131403519221903) (lf 8265060181606887161914) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 8560090965708674318344) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724918087124272316500) (lf 9445795916415010439224) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1116999922857476160)))) (node (node (node (node (lf 1597575) (lf 86864103194648) (lf 1597575) (lf 1597575)) (node (lf 7583703087) (lf 8855365002464456196160) (lf 7583703087) (lf 7583703087)) (node (lf 1728707) (lf 882780299124572168) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 1153052355081388092) (lf 16577781943) (lf 16577781943))) (node (node (lf 96217938911371) (lf 1008919572671741976) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 1044957718224109576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 8707610890496253411364) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 105014031999119) (lf 1008901980485435432) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372719) (lf 1004407181917274154) (lf 106115691372719) (lf 106115691372719)) (node (lf 15503777959) (lf 792724797909237798) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 3959775243) (lf 8265060175009817395246) (lf 3959775243) (lf 3959775243)) (node (lf 57729259970569) (lf 6272559592575707807752) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143362735) (lf 9445795908718429044778) (lf 131407143362735) (lf 131407143362735)) (lf 107212987236382))) (node (node (node (lf 1220741) (lf 109955994943512) (lf 1220741) (lf 1220741)) (node (lf 16107700401) (lf 918844283602698312) (lf 16107700401) (lf 16107700401)) (node (lf 103367511432038938879508502) (lf 738668408241160206) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956283577)) (node (node (lf 663567) (lf 927828389891735582) (lf 663567) (lf 663567)) (node (lf 11511308769138242289688) (lf 1044957718626762766) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 942183) (lf 792723699739787300) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 303139) (lf 918839882200645672) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 1004407182319927344) (lf 4362575929) (lf 4362575929)) (node (lf 136905372803301) (lf 8560145025396877279270) (lf 136905372803301) (lf 136905372803301)) (lf 3309929)) (node (node (lf 7315267621) (lf 837769594705231926) (lf 7315267621) (lf 7315267621)) (node (lf 1663051) (lf 6567788562548890320904) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 8560172052492199690288) (lf 62129722695761) (lf 62129722695761)) (lf 10939777064))) (node (node (node (lf 7305658333200028598407) (lf 864791188308672536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12013838485) (lf 1080976069211586636) (lf 12013838485) (lf 12013838485)) (node (lf 6510288981) (lf 8781451897892126474254) (lf 6510288981) (lf 6510288981)) (lf 2056379)) (node (node (lf 14295408773) (lf 8855256897381701435422) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 950367284521107492) (lf 138001260109995) (lf 138001260109995)) (node (lf 1597603) (lf 882795691481989156) (lf 1597603) (lf 1597603)) (lf 3309863)) (node (node (lf 88859811120685952352403462) (lf 112158642372648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441873584) (lf 1044957721445335096) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906726091) (lf 9002803834970951778346) (lf 15906726091) (lf 15906726091)) (lf 3252619)) (node (node (lf 61026049777679) (lf 9150666024534118629430) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 8560054936911655288840) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419314353) (lf 101160438956088) (lf 141303419314353) (lf 141303419314353)) (lf 1116999922454822970))) (node (node (node (lf 1269899) (lf 954868679756480536) (lf 1269899) (lf 1269899)) (node (lf 31339772698647) (lf 1004380791356112904) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 738671706776043540) (lf 1007709) (lf 1007709)) (lf 115457138711701987074490430)) (node (node (lf 1269787) (lf 7822338308443889827870) (lf 1269787) (lf 1269787)) (node (lf 69823350956079) (lf 116009617293350) (lf 69823350956079) (lf 69823350956079)) (node (lf 16443613413) (lf 1071946878650286116) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 57727649128487) (lf 9150404811357684154414) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 1062972120357503038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080994218402152652) (lf 1044928579018129450) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 13086556184)) (node (node (lf 131404458746027) (lf 9150593969139103825978) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436465225) (lf 8560117987306438590472) (lf 5436465225) (lf 5436465225)) (node (lf 16443662549) (lf 1071961172301299772) (lf 16443662549) (lf 16443662549)) (lf 954875282128011340))))) (node (node (node (node (node (lf 155655) (lf 1008919579315667022) (lf 155655) (lf 155655)) (node (lf 131404458745999) (lf 7600959383852160712768) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418185) (lf 882780298319200264) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712114405) (lf 1153029265336860732) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624270987) (lf 918844280247222296) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091763) (lf 1004396184519131144) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826971) (lf 8707628896098669903892) (lf 1826971) (lf 1826971)) (lf 70927023808577)) (node (node (lf 1532059) (lf 8855446048566051340318) (lf 1532059) (lf 1532059)) (node (lf 34638576082975) (lf 1062965521677123622) (lf 34638576082975) (lf 34638576082975)) (node (lf 15369543845) (lf 9445777891021384646692) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 26940786647049) (lf 8264979110216524578862) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 129757338239056) (lf 5302198343) (lf 5302198343)) (node (lf 61029808201775) (lf 855777393057972266) (lf 61029808201775) (lf 61029808201775)) (lf 109964249595928))) (node (node (node (lf 7158066364012550996100) (lf 900806791724777496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703081) (lf 954868682575216704) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632900) (lf 1098953083654373384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077753) (lf 8707908142365311565886) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 113811198697607) (lf 1117015860944044056) (lf 113811198697607) (lf 113811198697607)) (node (lf 66524816023607) (lf 1004393985898496014) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 6789167521225479897124) (lf 1827023) (lf 1827023)) (lf 141303956119745)) (node (node (lf 8191210140077751713934) (lf 864791188308672552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911243935) (lf 1044957720505810986) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129453998121) (lf 828753596270444582) (lf 62129453998121) (lf 62129453998121)) (lf 3440993)) (node (node (lf 1053944579064422562) (lf 8265096203806836424750) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 110514274869385) (lf 6789140484234552836104) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317645164718) (lf 8560118009296671146032) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 900827138461597726))) (node (node (node (lf 13221798021) (lf 136347495235608) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357025861650) (lf 9150593976835685220424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777815) (lf 8781388847497343172622) (lf 1777815) (lf 1777815)) (lf 136904835801273)) (node (node (lf 663601) (lf 6715398556030482104350) (lf 663601) (lf 663601)) (node (lf 136352328261814) (lf 950356288330924052) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990885) (lf 801730897652367396) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 1368227) (lf 1116998268757737512) (lf 1368227) (lf 1368227)) (node (lf 8657575993) (lf 1044957720908464176) (lf 8657575993) (lf 8657575993)) (node (lf 1117024664621465828) (lf 8781695105466144456742) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244399)) (node (node (lf 26941189349391) (lf 864791192469504054) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 8560036922513145774088) (lf 13893197963) (lf 13893197963)) (node (lf 70926083956785) (lf 9445777897618454413360) (lf 70926083956785) (lf 70926083956785)) (lf 1080963977066709046))) (node (node (node (lf 4899151881) (lf 100064014286872) (lf 4899151881) (lf 4899151881)) (node (lf 16443187349) (lf 9150666037728258162766) (lf 16443187349) (lf 16443187349)) (node (lf 8120967257) (lf 882783596854083598) (lf 8120967257) (lf 8120967257)) (lf 16846332141)) (node (node (lf 10671546515) (lf 9150422816960100646942) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 1062965521542905892) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258181) (lf 1098968476816998436) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 819750800901554310) (lf 1080987063388209192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 14160625724) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 8781451913285289263146) (lf 15772246187) (lf 15772246187)) (lf 3506553)) (node (node (lf 97318524510351) (lf 864793391492759610) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978770998051014) (lf 792708305234821128) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 1153022668267028536) (lf 7852679219) (lf 7852679219)) (lf 918841539252813888)))) (node (node (node (node (lf 1138821) (lf 1080987068958376032) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 900825487046672448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965261) (lf 1071931485487333384) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 140746078945340) (lf 8523817079) (lf 8523817079))) (node (node (lf 1679493) (lf 1080973869248479256) (lf 1679493) (lf 1679493)) (node (lf 105015642841255) (lf 116007604027400) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 6272640672762163413028) (lf 2056395) (lf 2056395)) (lf 70926621089889)) (node (node (lf 12550627475) (lf 1080950780444147742) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 1004399485335765034) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449927719) (lf 6567806593440074252326) (lf 7449927719) (lf 7449927719)) (lf 3457357)) (node (node (lf 57727112224777) (lf 7379562416274619760686) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 1153049062921994344) (lf 13893165191) (lf 13893165191)) (node (lf 110621361578709332567638062) (lf 9445588743135569625130) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 123158389325848))) (node (node (node (lf 2483200005) (lf 1080950779503951896) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 9150666030031676768320) (lf 7583834161) (lf 7583834161)) (node (lf 1098997070630109380) (lf 9445777875628221857800) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643491687329514818043960) (lf 1153049056546455632) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 927837190347636870) (lf 136347898544152) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737953443865) (lf 1004399483456716814) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095537232) (lf 8707628904894762926116) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3187075)) (node (node (lf 532511) (lf 100064014286888) (lf 532511) (lf 532511)) (node (lf 864796144299262110) (lf 1071979318270083114) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 108807456308923179341512744) (lf 9445561719338782097446) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162467)) (node (node (lf 3288686629) (lf 1008901982499110958) (lf 3288686629) (lf 3288686629)) (node (lf 128107668906121) (lf 738665111048454152) (lf 128107668906121) (lf 128107668906121)) (node (lf 70926084202605) (lf 96762392444976) (lf 70926084202605) (lf 70926084202605)) (lf 1080971123556745246))) (node (node (node (lf 9597689991) (lf 918829986595848216) (lf 9597689991) (lf 9597689991)) (node (lf 12550824083) (lf 8265096220299510841420) (lf 12550824083) (lf 12550824083)) (node (lf 1827015) (lf 8781397854696597929998) (lf 1827015) (lf 1827015)) (lf 9187586568371679461560)) (node (node (lf 10134659219) (lf 8264925058224903012382) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 950356289404665892) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 828752496758816804) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 10773348921001831055364) (lf 1008916274136809512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197744825) (lf 1098994319367241776) (lf 141300197744825) (lf 141300197744825)) (node (lf 1117024664621449416) (lf 792726996932493354) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3441009)) (node (node (lf 34637770743847) (lf 8855355989767643299894) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249124504285802504266) (lf 6494019600652427411464) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507192107241) (lf 1044932977064640562) (lf 132507192107241) (lf 132507192107241)) (lf 900827140340645946))) (node (node (node (lf 109960357789828) (lf 954865381221548056) (lf 109960357789828) (lf 109960357789828)) (node (lf 134152768077972) (lf 1008922873220038740) (lf 134152768077972) (lf 134152768077972)) (node (lf 15101272277) (lf 1071934784022216718) (lf 15101272277) (lf 15101272277)) (lf 17181917420)) (node (node (lf 12282159239) (lf 8265006123018195828766) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 1153037514090479652) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564549) (lf 8707718976887310499876) (lf 7852564549) (lf 7852564549)) (lf 3277107)) (node (node (lf 8486322024707295297670) (lf 131949851967528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 129756532932668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429734148749317144652) (lf 8560118005998136262698) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359103)) (node (node (lf 131403519221927) (lf 9150485882748046737466) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 8707655911099364409352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 8707908139066776682552) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008913531800387648)))) (node (node (node (node (lf 1138823) (lf 131952335110256) (lf 1138823) (lf 1138823)) (node (lf 3288719401) (lf 9150503900445091135552) (lf 3288719401) (lf 3288719401)) (node (lf 7584096337) (lf 8560145008904202862600) (lf 7584096337) (lf 7584096337)) (node (lf 16712130791) (lf 1071986461069115452) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301854223) (lf 1008918473160097816) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925158) (lf 116007604191240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 7010510435711887654948) (lf 6510321749) (lf 6510321749)) (lf 17249018097)) (node (node (lf 1302559) (lf 900815587817930792) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 116009885728810) (lf 106115691405495) (lf 106115691405495)) (node (lf 15638257831) (lf 8707628905994274553894) (lf 15638257831) (lf 15638257831)) (lf 3457359)) (node (node (lf 57728185999369) (lf 7600959373956556062766) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 6051171642093026263048) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058063) (lf 8707908131370195288106) (lf 132507192058063) (lf 132507192058063)) (lf 131954482479128))) (node (node (node (lf 10000343173) (lf 100059182333976) (lf 10000343173) (lf 10000343173)) (node (lf 16107577518) (lf 8265060189303468556360) (lf 16107577518) (lf 16107577518)) (node (lf 729159) (lf 6272631653468280750094) (lf 729159) (lf 729159)) (lf 141303956299961)) (node (node (lf 3288457225) (lf 864777994169024542) (lf 3288457225) (lf 3288457225)) (node (lf 11511056563710617518104) (lf 122605076447246) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 17181712606) (lf 792723698397610020) (lf 17181712606) (lf 17181712606)) (lf 3293443)) (node (node (lf 794649) (lf 1008908577555300392) (lf 794649) (lf 794649)) (node (lf 35738356260921) (lf 1004403883784994864) (lf 35738356260921) (lf 35738356260921)) (node (lf 136905372803303) (lf 1062940778772791334) (lf 136905372803303) (lf 136905372803303)) (lf 3211625)) (node (node (lf 7315218469) (lf 7084387493895012302902) (lf 7315218469) (lf 7315218469)) (node (lf 8560262138234951729288) (lf 9445471630853560107016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 70926084202577) (lf 1098975073886765104) (lf 70926084202577) (lf 70926084202577)) (lf 109962102112296))) (node (node (node (lf 11208351879) (lf 1080959575597105176) (lf 11208351879) (lf 11208351879)) (node (lf 12416606373) (lf 8855446073854818779212) (lf 12416606373) (lf 12416606373)) (node (lf 1630359) (lf 8707628892800135020558) (lf 1630359) (lf 1630359)) (lf 8523833403)) (node (node (lf 1243039678052057092) (lf 6863008537417445982238) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015911276715) (lf 116009483075620) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 9002839860469435924516) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 88859811120685952419553314) (lf 954875276826345512) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231119024) (lf 1071979318806954034) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449960491) (lf 8560081977201117233194) (lf 7449960491) (lf 7449960491)) (lf 3195253)) (node (node (lf 61027123585067) (lf 8855446061760190873654) (lf 61027123585067) (lf 61027123585067)) (node (lf 15906480331) (lf 7010528434717234380808) (lf 15906480331) (lf 15906480331)) (node (lf 141303419347177) (lf 8707718984583891894322) (lf 141303419347177) (lf 141303419347177)) (lf 1008908582051905594))) (node (node (node (lf 13422895236) (lf 900825483422728216) (lf 13422895236) (lf 13422895236)) (node (lf 34638441930803) (lf 1080987064327864416) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711950553) (lf 1071934784022380558) (lf 16711950553) (lf 16711950553)) (lf 115457138711704186634747998)) (node (node (lf 31337759285257) (lf 8855337962174994251806) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356211743) (lf 950356289538883622) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443580645) (lf 8707745998485074772004) (lf 16443580645) (lf 16443580645)) (lf 3277113)) (node (node (lf 57727112241189) (lf 7822239238048180518958) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 140752454680636) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177957) (lf 855777391849996330) (lf 16175177957) (lf 16175177957)) (lf 3473791)) (node (node (lf 105015105904807) (lf 8265069188806141919290) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465229) (lf 828737102253850632) (lf 5436465229) (lf 5436465229)) (node (lf 1675403390463279188) (lf 104458973855804) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 107215269642304)))) (node (node (node (node (lf 1204363) (lf 783713199668314136) (lf 1204363) (lf 1204363)) (node (lf 4362477615) (lf 9150512907644345892928) (lf 4362477615) (lf 4362477615)) (node (lf 1990867) (lf 8781532959386884407304) (lf 1990867) (lf 1990867)) (node (lf 1117028513516142774) (lf 1153055653616320572) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 113810124955787) (lf 1080977167783411736) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653868811560468630) (lf 1071979315988381704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 8781397866791225835556) (lf 778319) (lf 778319)) (lf 17248952513)) (node (node (lf 999886538786652302) (lf 1080959575597105192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691372703) (lf 950367284923760682) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266164902) (lf 792724799251415078) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 90068884532267569981440010) (lf 8265069182209072152622) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 666607517010395144) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317913796814) (lf 801737494722134064) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 819744752982736926))) (node (node (node (lf 1351813) (lf 112155286634520) (lf 1351813) (lf 1351813)) (node (lf 1466419) (lf 8265069196502723313736) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 7010501416418004992014) (lf 1777875) (lf 1777875)) (lf 136905641238745)) (node (node (lf 5436219407) (lf 1008893184392364062) (lf 5436219407) (lf 5436219407)) (node (lf 12953526455) (lf 1062972117136277518) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 8560081973902582349860) (lf 942187) (lf 942187)) (lf 3178773)) (node (node (lf 319523) (lf 927847081589604392) (lf 319523) (lf 319523)) (node (lf 70922862567481) (lf 950367285326413872) (lf 70922862567481) (lf 70922862567481)) (node (lf 132506789388489) (lf 8707718977986822127654) (lf 132506789388489) (lf 132506789388489)) (lf 3342697)) (node (node (lf 7315365937) (lf 7600923349557583544374) (lf 7315365937) (lf 7315365937)) (node (lf 5302231115) (lf 6789149491433807593480) (lf 5302231115) (lf 5302231115)) (node (lf 62129722695729) (lf 8707746005082144538672) (lf 62129722695729) (lf 62129722695729)) (lf 1008913530592428078))) (node (node (node (lf 1122313) (lf 900819985864507416) (lf 1122313) (lf 1122313)) (node (lf 16443138213) (lf 8855392031758801862734) (lf 16443138213) (lf 16443138213)) (node (lf 5973385289) (lf 828740400788733966) (lf 5973385289) (lf 5973385289)) (lf 16846315707)) (node (node (lf 1745045) (lf 819742002056183838) (lf 1745045) (lf 1745045)) (node (lf 855786745484361882) (lf 116009483239460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 90165322678308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 100617059360903) (lf 1008919572671741992) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 1071979319209607224) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 9445525692740786323498) (lf 15906726059) (lf 15906726059)) (lf 3375481)) (node (node (lf 61027123585039) (lf 1080963974583681078) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465414) (lf 8707628889501600137224) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011731837160) (lf 1044936275599523896) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 107214866989114))) (node (node (node (lf 1400971) (lf 1008911876090232856) (lf 1400971) (lf 1400971)) (node (lf 65424767508519) (lf 950349690455752712) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007691) (lf 6494019607249497178132) (lf 1007691) (lf 1007691)) (lf 115457101795695841518534718)) (node (node (lf 3959676955) (lf 8855355976573503766558) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956063) (lf 122606687060006) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676933) (lf 1098968476817162276) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 31338833174537) (lf 819750798149206062) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 1071979319612260414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 1062942977796046890) (lf 1957999) (lf 1957999)) (lf 107214061027352)) (node (node (lf 131403384971407) (lf 1008908579568877626) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192783) (lf 8707691939896383438856) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007283) (lf 1153025966801928252) (lf 2007283) (lf 2007283)) (lf 954875284275494988))))) (node (node (node (node (node (lf 548883) (lf 1117005970372755534) (lf 548883) (lf 548883)) (node (lf 7010555477762724118670) (lf 8265042170506912530496) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 74772159889416) (lf 5436448841) (lf 5436448841)) (node (lf 16712114389) (lf 127550328799292) (lf 16712114389) (lf 16712114389))) (node (node (lf 11476885643) (lf 927851479636181016) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 950356287525617672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 792714902304587796) (lf 1728715) (lf 1728715)) (lf 70927023743073)) (node (node (lf 10671579283) (lf 9150593953745941037086) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705583) (lf 1071979318001647654) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 8781713118765142343716) (lf 1892455) (lf 1892455)) (lf 3408201)) (node (node (lf 57727649128485) (lf 8855274920576303972398) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 140752454680656) (lf 13893181639) (lf 13893181639)) (node (lf 69826438094895) (lf 8560145027595900534826) (lf 69826438094895) (lf 69826438094895)) (lf 113262784528408))) (node (node (node (lf 1089541) (lf 918821190502694936) (lf 1089541) (lf 1089541)) (node (lf 532529) (lf 8855446067257749012544) (lf 532529) (lf 532529)) (node (lf 102762089264516544363790356) (lf 1152996279988125704) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926621024313) (lf 9445777905315035807806) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 113811198828687) (lf 123153758814232) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772715033) (lf 950352989393338382) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826975) (lf 765702100633337892) (lf 1826975) (lf 1826975)) (lf 141303419248833)) (node (node (lf 253977) (lf 927841584031383592) (lf 253977) (lf 253977)) (node (lf 105015642808479) (lf 1062965521945559082) (lf 105015642808479) (lf 105015642808479)) (node (lf 66527500509225) (lf 8560118003799113007142) (lf 66527500509225) (lf 66527500509225)) (lf 3473761)) (node (node (lf 1053937981793255562) (lf 9150539919346505515054) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128106595147913) (lf 738665109706276872) (lf 128106595147913) (lf 128106595147913)) (node (lf 1076488969238724782) (lf 8707691961886615994416) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 918841536971112478))) (node (node (node (lf 1105927) (lf 819750793317302296) (lf 1105927) (lf 1105927)) (node (lf 12550856883) (lf 1008916276150272072) (lf 12550856883) (lf 12550856883)) (node (lf 1728711) (lf 9445471634152094990350) (lf 1728711) (lf 1728711)) (lf 9445854497302812360920)) (node (node (lf 1225023082331226120) (lf 6862972508620426952734) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1531963) (lf 1004393987374891044) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 7010564478907416199204) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 1400995) (lf 105561572507688) (lf 1400995) (lf 1400995)) (node (lf 8657575985) (lf 1062965522348212272) (lf 8657575985) (lf 8657575985)) (node (lf 1080992019110461640) (lf 9445795906519405789222) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3285391)) (node (node (lf 61026184060971) (lf 8855337975369133785142) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 8707610875103090622472) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991998988336) (lf 9003074054247129382960) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1080971125167358006))) (node (node (node (lf 4899282953) (lf 864793387331960856) (lf 4899282953) (lf 4899282953)) (node (lf 16443023509) (lf 1080977168723214414) (lf 16443023509) (lf 16443023509)) (node (lf 6510288921) (lf 78070694772750) (lf 6510288921) (lf 6510288921)) (lf 17248985325)) (node (node (lf 12282159251) (lf 837756400565698590) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1062972118612672548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 1153011673150750756) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 1035927981531652258) (lf 1117015860944044072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412161093) (lf 14965932092) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234301610) (lf 9445534699940041080874) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075)) (node (node (lf 131403519221931) (lf 7600959380553625829434) (lf 131403519221931) (lf 131403519221931)) (node (lf 999912930287337614) (lf 7231916385199915925512) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 8707718987882426777656) (lf 16846332147) (lf 16846332147)) (lf 927848738507571264)))) (node (node (node (node (lf 1204357) (lf 1117015865977405536) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715618958) (lf 7822338327135587500096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 1152996279987961864) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 1062977062656868412) (lf 8121147447) (lf 8121147447))) (node (node (lf 13691338884) (lf 1117002666804314136) (lf 13691338884) (lf 13691338884)) (node (lf 105015642742935) (lf 122604673794056) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 6494001601647080685604) (lf 1663131) (lf 1663131)) (lf 70926621089857)) (node (node (lf 12550627467) (lf 1116979577463177246) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 950357389318963242) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040927463) (lf 765703200144965670) (lf 16040927463) (lf 16040927463)) (lf 3359055)) (node (node (lf 31339370061833) (lf 8265006131814288850990) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 1071986468652433516) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332299202606) (lf 1062942977796210730) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 131948911812632))) (node (node (node (lf 4630683653) (lf 1116979577059786776) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607919) (lf 1080969472141819968) (lf 132504104607919) (lf 132504104607919)) (node (lf 972894631594852500) (lf 9003074032256896827400) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643749955258445145505848) (lf 1153052355081388112) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 927837191354310794) (lf 783713199668396062) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 66524816023593) (lf 950360685974847502) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589668568) (lf 8781415881189735350308) (lf 140752589668568) (lf 140752589668568)) (lf 3219847)) (node (node (lf 794655) (lf 864793387331960872) (lf 794655) (lf 794655)) (node (lf 864796144030826654) (lf 1098994318964588586) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108807751456828358694338600) (lf 855775192826740774) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3228003)) (node (node (lf 4094042155) (lf 9150666020136072118318) (lf 4094042155) (lf 4094042155)) (node (lf 1044953874296258756) (lf 8560027915313891016712) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856946257) (lf 1044931877553012784) (lf 62129856946257) (lf 62129856946257)) (lf 1116999920575774750))) (node (node (node (lf 10134560903) (lf 927837185984806936) (lf 10134560903) (lf 10134560903)) (node (lf 16308986035) (lf 8855392030659290234956) (lf 16308986035) (lf 16308986035)) (node (lf 2023647) (lf 6494019603950962294798) (lf 2023647) (lf 2023647)) (lf 9445854497302006923448)) (node (node (lf 12013707411) (lf 8855220868584682405918) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 1004399484933111844) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892547) (lf 8560118002699601379364) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 125355399856260) (lf 1080973869248479272) (lf 125355399856260) (lf 125355399856260)) (node (lf 141300197744817) (lf 1153037514895786032) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 7010555475006696325162) (lf 1925227) (lf 1925227)) (lf 3457393)) (node (node (lf 25841409253391) (lf 8265069186607118663734) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802504260) (lf 6567806576947399835656) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507192107185) (lf 1062947375842558002) (lf 132507192107185) (lf 132507192107185)) (lf 918836589504331834))) (node (node (node (lf 109960357789828) (lf 1008908577555300376) (lf 109960357789828) (lf 109960357789828)) (node (lf 134152365310100) (lf 9150666041026793046100) (lf 134152365310100) (lf 134152365310100)) (node (lf 14564368585) (lf 1098956382189092878) (lf 14564368585) (lf 14564368585)) (lf 16779215084)) (node (node (lf 819742003734659206) (lf 8855301933377975222302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244527) (lf 1153044111160246308) (lf 35738356244527) (lf 35738356244527)) (node (lf 7852564517) (lf 9445588739837034741796) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 26940786663461) (lf 136347898544168) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 129757338239036) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177963) (lf 8707691958588081111082) (lf 16175177963) (lf 16175177963)) (lf 3383707)) (node (node (lf 105015240155279) (lf 900822188511789114) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 801715504489578504) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 9445777902016500924472) (lf 2007157) (lf 2007157)) (lf 1080969474624847936)))) (node (node (node (node (lf 1204359) (lf 131954482593904) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 918839885556187200) (lf 4362477615) (lf 4362477615)) (node (lf 696403) (lf 8707718961494147710984) (lf 696403) (lf 696403)) (node (lf 16712130743) (lf 1099008059235991612) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 1080976068271767576) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 74773166686216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 747687703466000420) (lf 6510321741) (lf 6510321741)) (lf 17249018081)) (node (node (lf 4228112399) (lf 918829986595848232) (lf 4228112399) (lf 4228112399)) (node (lf 106115691405487) (lf 122606955495466) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040911047) (lf 6567833615037838524454) (lf 16040911047) (lf 16040911047)) (lf 3391829)) (node (node (lf 1400875) (lf 8265042160611307880494) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 639585917903945736) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 9445777894319919530026) (lf 132507192058031) (lf 132507192058031)) (lf 136352529055768))) (node (node (node (lf 11074084997) (lf 102258474024984) (lf 11074084997) (lf 11074084997)) (node (lf 131954281685166) (lf 8855355999663247949896) (lf 131954281685166) (lf 131954281685166)) (node (lf 974919) (lf 6493992582353198022670) (lf 974919) (lf 974919)) (lf 136905775456441)) (node (node (lf 5435940873) (lf 900806791724859422) (lf 5435940873) (lf 5435940873)) (node (lf 11511308769138242404392) (lf 1004407180038225934) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 843877) (lf 7010555471708161441828) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 6510092313) (lf 102263037575208) (lf 6510092313) (lf 6510092313)) (node (lf 4362592317) (lf 116010288382000) (lf 4362592317) (lf 4362592317)) (node (lf 132506789404873) (lf 1071947978161750054) (lf 132506789404873) (lf 132506789404873)) (lf 3228009)) (node (node (lf 7315365931) (lf 8264979114614571089974) (lf 7315365931) (lf 7315365931)) (node (lf 1044953874296258696) (lf 6272640657369000624136) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 70926084202545) (lf 1153018270220517424) (lf 70926084202545) (lf 70926084202545)) (lf 123156241842216))) (node (node (node (lf 11208417415) (lf 1116988373152940056) (lf 11208417415) (lf 11208417415)) (node (lf 12416606357) (lf 9150593979034708475980) (lf 12416606357) (lf 12416606357)) (node (lf 2023575) (lf 792711603769704462) (lf 2023575) (lf 2023575)) (lf 2056435)) (node (node (lf 1220755) (lf 7084369466302363254814) (lf 1220755) (lf 1220755)) (node (lf 105015911211163) (lf 122606552842276) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925283) (lf 9445561718239270469668) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 88859811084653856798556166) (lf 1008918473160097832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922744) (lf 122607895019576) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040960235) (lf 8707655929791062081578) (lf 16040960235) (lf 16040960235)) (lf 3277173)) (node (node (lf 61026049810447) (lf 9150593966940080570422) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906480325) (lf 7231889363602151653384) (lf 15906480325) (lf 15906480325)) (node (lf 132507057856689) (lf 1153019369732309042) (lf 132507057856689) (lf 132507057856689)) (lf 1008913531397734458))) (node (node (node (lf 2885804043) (lf 918839882200645656) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 1117015861346893920) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 6272631656766815633428) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634616894)) (node (node (lf 3825410057) (lf 9150485867354883948574) (lf 3825410057) (lf 3825410057)) (node (lf 69823350956087) (lf 1004399485067329574) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241477) (lf 1044925280483409956) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 31339370061863) (lf 8264961095818015064110) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 122608297836606) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 882798990016872490) (lf 16175177933) (lf 16175177933)) (lf 3506559)) (node (node (lf 96218744414351) (lf 8855364999165921312826) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 7010591485112017682440) (lf 53331750412361) (lf 53331750412361)) (node (lf 1675405039932047444) (lf 1044939574134423612) (lf 1675405039932047444) (lf 1675405039932047444)) (lf 927851487487967304)))) (node (node (node (node (lf 1335435) (lf 819741997224149016) (lf 1335435) (lf 1335435)) (node (lf 7583703087) (lf 927847084810944576) (lf 7583703087) (lf 7583703087)) (node (lf 1728659) (lf 1044909887320621064) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 882809985938522174) (lf 2039929) (lf 2039929))) (node (node (lf 113811198697611) (lf 1008922871206674456) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515577) (lf 1153044109281198088) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 9445480653445977653284) (lf 1040479) (lf 1040479)) (lf 17248821441)) (node (node (lf 999903581552459926) (lf 1116988373152940072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691307167) (lf 116009885892650) (lf 106115691307167) (lf 106115691307167)) (node (lf 1908841) (lf 8560081975002093977638) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 102816082649227) (lf 8855364992568851546158) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485877828) (lf 6125057697579801018376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080995317913796782) (lf 8707664940288851722288) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 878301993499017246))) (node (node (node (lf 1613957) (lf 113254932480024) (lf 1613957) (lf 1613957)) (node (lf 11289668611578869858322) (lf 8855365006862502707272) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827033) (lf 738668409583337486) (lf 1827033) (lf 1827033)) (lf 136905641238713)) (node (node (lf 401417) (lf 1080950779504033822) (lf 401417) (lf 401417)) (node (lf 16711622839) (lf 1071979316391034894) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 8707655926492527198244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 352291) (lf 954868679756480552) (lf 352291) (lf 352291)) (node (lf 4362575921) (lf 1004410480854859824) (lf 4362575921) (lf 4362575921)) (node (lf 136904835899593) (lf 1044926379995037734) (lf 136904835899593) (lf 136904835899593)) (lf 3195245)) (node (node (lf 7315365925) (lf 8265006136212335362102) (lf 7315365925) (lf 7315365925)) (node (lf 13893214411) (lf 747672308961034248) (lf 13893214411) (lf 13893214411)) (node (lf 70926084186193) (lf 1044931877553176624) (lf 70926084186193) (lf 70926084186193)) (lf 878304194132918326))) (node (node (node (lf 4899020807) (lf 1008906378532012056) (lf 4899020807) (lf 4899020807)) (node (lf 16443138197) (lf 8855446074954330406990) (lf 16443138197) (lf 16443138197)) (node (lf 8120901717) (lf 8707691943194918322190) (lf 8120901717) (lf 8120901717)) (lf 16846250171)) (node (node (lf 1237015) (lf 7084387480700872769566) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 122606553006116) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 1044925280483246116) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 127005875364007) (lf 1080977167783411752) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 1153044112502423608) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 6789203553321033809962) (lf 16846282987) (lf 16846282987)) (lf 3408249)) (node (node (lf 91277957943850287122169870) (lf 1116992771602710582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 9445498652451324379144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1085498367919587504) (lf 1062950674377441336) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 900825489529700416))) (node (node (node (lf 1663115) (lf 1080969471201902616) (lf 1663115) (lf 1663115)) (node (lf 34638307680295) (lf 1004392885984198664) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 6789167512429386874900) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2105473)) (node (node (lf 1302683) (lf 8265069173412979130398) (lf 1302683) (lf 1302683)) (node (lf 34638576148527) (lf 1004407181648838694) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676901) (lf 1153011673150914596) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 57728185999399) (lf 7084387489496965791790) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 1153044112905076798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574799) (lf 1071950177185005610) (lf 69826572574799) (lf 69826572574799)) (lf 107214866432024)) (node (node (lf 105015105872015) (lf 9150666026733141884986) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223439) (lf 9002839845076273135624) (lf 6510223439) (lf 6510223439)) (node (lf 16712114405) (lf 107757508788284) (lf 16712114405) (lf 16712114405)) (lf 1008918479804039244))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262784921678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 8855337980866691924032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 1044909887320457224) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 129749620490300) (lf 2007269) (lf 2007269))) (node (node (lf 13624500363) (lf 954873077803057176) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091751) (lf 1004399483054063624) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 8707655917696434176020) (lf 2056403) (lf 2056403)) (lf 70927023743041)) (node (node (lf 10671579275) (lf 1008893186406088734) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 1153044111294464038) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449944167) (lf 9445795905419894161444) (lf 7449944167) (lf 7449944167)) (lf 3424585)) (node (node (lf 31338833158153) (lf 9150422825756193669166) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 1062977069569114216) (lf 15503794375) (lf 15503794375)) (node (lf 110621361578709332567834670) (lf 8707718980185845383210) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 116561319460888))) (node (node (node (lf 2483101701) (lf 927828389891653656) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 9150593972437638709312) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632852) (lf 8707908112678497615880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943320) (lf 1153029265336959044) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 783713206178758790) (lf 1117024657037197336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524279136297) (lf 1004396184921784334) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 765702101975515172) (lf 1843297) (lf 1843297)) (lf 1157561459784024256)) (node (node (lf 4362330137) (lf 1080963973643681832) (lf 4362330137) (lf 4362330137)) (node (lf 864796144299327662) (lf 1062972119015325738) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 108807751488355205487820872) (lf 8707691956389057855526) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490145)) (node (node (lf 1053944578863022218) (lf 8855446057362144362542) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119310502109321) (lf 7010501413119470108680) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 855780690384879664) (lf 1974385) (lf 1974385)) (lf 927848736225869854))) (node (node (node (lf 2617319431) (lf 837765192095219736) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 8265069198701746569292) (lf 12282388627) (lf 12282388627)) (node (lf 2023635) (lf 747675607495917582) (lf 2023635) (lf 2023635)) (lf 9445854497302812360888)) (node (node (lf 1204243) (lf 7084333437505344225310) (lf 1204243) (lf 1204243)) (node (lf 34638710399027) (lf 950352990869733412) (lf 34638710399027) (lf 34638710399027)) (node (lf 1876131) (lf 828752495416639524) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 1466531) (lf 918844280247222312) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288241712) (lf 1062972119417978928) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117020816129425608) (lf 6567833617236861780010) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342703)) (node (node (lf 26941189316623) (lf 900819989488533558) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 8781397851398063046664) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991730552880) (lf 9445795912016963928112) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 878307492936286266))) (node (node (node (lf 40134926082057) (lf 900822184887795736) (lf 40134926082057) (lf 40134926082057)) (node (lf 101167016476820) (lf 8855446078252865290324) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120901705) (lf 1044913185855340558) (lf 8120901705) (lf 8120901705)) (lf 140754267570412)) (node (node (lf 10671546503) (lf 7379562407478526738462) (lf 10671546503) (lf 10671546503)) (node (lf 4362575931) (lf 1071972720797663268) (lf 4362575931) (lf 4362575931)) (node (lf 7852630117) (lf 855774094523088932) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 1035923583015338118) (lf 123153758814248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 127557509644348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 828755793951522858) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 105015240155303) (lf 8265042167208377647162) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770998050958) (lf 792708306576998408) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 9445588750832151019576) (lf 16443662515) (lf 16443662515)) (lf 954870336271843392)))) (node (node (node (node (lf 1335429) (lf 123158389571680) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 8265060184905422045248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 7231979435594699227144) (lf 6510223433) (lf 6510223433)) (node (lf 8523800631) (lf 1071984262045827132) (lf 8523800631) (lf 8523800631))) (node (node (lf 1171471) (lf 109959619084312) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 1004407179635572744) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056347) (lf 6789149506826970382372) (lf 2056347) (lf 2056347)) (lf 70926620958785)) (node (node (lf 1269909) (lf 837765192095219752) (lf 1269909) (lf 1269909)) (node (lf 69823216607263) (lf 950360687853895722) (lf 69823216607263) (lf 69823216607263)) (node (lf 16577798375) (lf 7010528451209908797478) (lf 16577798375) (lf 16577798375)) (lf 3408207)) (node (node (lf 57728186064937) (lf 9150449847353957941294) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 1153051261945249900) (lf 57729259987013) (lf 57729259987013)) (node (lf 110621361574202983892762670) (lf 1071950177185169450) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 131952334995480))) (node (node (node (lf 4630814725) (lf 86869874556952) (lf 4630814725) (lf 4630814725)) (node (lf 12886352046) (lf 1116998269160849472) (lf 12886352046) (lf 12886352046)) (node (lf 1098997070630109332) (lf 9445795890026731372552) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956300021) (lf 1153055653616320592) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 927837191354310790) (lf 819741997224230942) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 66524816023577) (lf 1004403881503293454) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101313240) (lf 9445498667844487168036) (lf 15101313240) (lf 15101313240)) (lf 3252619)) (node (node (lf 6510092319) (lf 900822184887795752) (lf 6510092319) (lf 6510092319)) (node (lf 860289795624386718) (lf 1153037514493132842) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108807751488355205487591464) (lf 91264834306086) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309923)) (node (node (lf 7315267627) (lf 1080959576537169966) (lf 7315267627) (lf 7315267627)) (node (lf 972888033719779464) (lf 8707601867903835865096) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 70926084202601) (lf 1062946276330930224) (lf 70926084202601) (lf 70926084202601)) (lf 107212987940894))) (node (node (node (lf 11208302727) (lf 954858784151683096) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 9150539935839179931724) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826967) (lf 765690006005432334) (lf 1826967) (lf 1826967)) (lf 9445854496202495295672)) (node (node (lf 7748434236364146507923) (lf 9150368773764572102686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 950360687451242532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 8707691955289546227748) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 30239724216359) (lf 1117002666804314152) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 1153044111965552688) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976939) (lf 7231916403891613597738) (lf 7449976939) (lf 7449976939)) (lf 3482023)) (node (node (lf 61026049810471) (lf 8855364996966898057270) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 6789167505832317108232) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192074417) (lf 1153019369732145202) (lf 132507192074417) (lf 132507192074417)) (lf 927843788759089210))) (node (node (node (lf 109960357789828) (lf 1080966172666970136) (lf 109960357789828) (lf 109960357789828)) (node (lf 134152767963284) (lf 1117009264277127252) (lf 134152767963284) (lf 134152767963284)) (node (lf 16711885013) (lf 1152999578522845198) (lf 16711885013) (lf 16711885013)) (lf 17181868268)) (node (node (lf 1677893641) (lf 9150449838557864919070) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244511) (lf 950352991003951142) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 882795692287361060) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 31338833174565) (lf 6863008546213539004462) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 130856849883196) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507057873101) (lf 9002839863767970807850) (lf 132507057873101) (lf 132507057873101)) (lf 3408255)) (node (node (lf 131404458762415) (lf 7822338323837052616762) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 801715505831755784) (lf 53331750412365) (lf 53331750412365)) (node (lf 1675405039932162148) (lf 9003074058645175894072) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 1080971125838446656)))) (node (node (node (node (lf 1335431) (lf 136352529105016) (lf 1335431) (lf 1335431)) (node (lf 401455) (lf 8265069192104676802624) (lf 401455) (lf 401455)) (node (lf 1745107) (lf 9445588724443871952904) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 1153051255569743932) (lf 16577880247) (lf 16577880247))) (node (node (lf 43433863667727) (lf 112158642372632) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 122604673957896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 8560036937906308562980) (lf 6241820749) (lf 6241820749)) (lf 17249018049)) (node (node (lf 86441664369572064459407374) (lf 927837185984806952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691405471) (lf 950363986388828202) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911015) (lf 6789194543922755797030) (lf 16040911015) (lf 16040911015)) (lf 3473749)) (node (node (lf 3959808043) (lf 7600977388355065577518) (lf 3959808043) (lf 3959808043)) (node (lf 57730333745221) (lf 639585919246123016) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507191861423) (lf 9003074050948594499626) (lf 132507191861423) (lf 132507191861423)) (lf 13087260696))) (node (node (node (lf 13221568645) (lf 105557411561496) (lf 13221568645) (lf 13221568645)) (node (lf 131954281685166) (lf 9150503904843137646664) (lf 131954281685166) (lf 131954281685166)) (node (lf 581655) (lf 6789140487533087719438) (lf 581655) (lf 581655)) (lf 141303956283625)) (node (node (lf 401423) (lf 918821190502776862) (lf 401423) (lf 401423)) (node (lf 11511308769138242404376) (lf 122605076611086) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 876647) (lf 7231916400593078714404) (lf 876647) (lf 876647)) (lf 3449251)) (node (node (lf 794689) (lf 900825483422728232) (lf 794689) (lf 794689)) (node (lf 70922862583869) (lf 122607358148656) (lf 70922862583869) (lf 70922862583869)) (node (lf 136904835915977) (lf 1153012772662378534) (lf 136904835915977) (lf 136904835915977)) (lf 3260777)) (node (node (lf 4094042149) (lf 8855274924974350483510) (lf 4094042149) (lf 4094042149)) (node (lf 1044953874296242312) (lf 6494001586253917896712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 70926084186217) (lf 882802289357127728) (lf 70926084186217) (lf 70926084186217)) (lf 123158389325864))) (node (node (node (lf 13356032135) (lf 95665967710232) (lf 13356032135) (lf 13356032135)) (node (lf 16443187379) (lf 9150666036628746534988) (lf 16443187379) (lf 16443187379)) (node (lf 9076798002143725928598) (lf 8707655914397899292686) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056427)) (node (node (lf 1220741) (lf 8264961087021922041886) (lf 1220741) (lf 1220741)) (node (lf 138001528610987) (lf 1004407181514620964) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990851) (lf 855774093315112996) (lf 1990851) (lf 1990851)) (lf 3260711)) (node (node (lf 88859811120682653817520134) (lf 1080976068271767592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922736) (lf 1004407182856798264) (lf 140750441922736) (lf 140750441922736)) (node (lf 16846266603) (lf 8781442906086034505770) (lf 16846266603) (lf 16846266603)) (lf 3309941)) (node (node (lf 61027123585063) (lf 1008906380545622070) (lf 61027123585063) (lf 61027123585063)) (node (lf 129756131049668) (lf 765686708812726280) (lf 129756131049668) (lf 129756131049668)) (node (lf 141303419347121) (lf 855785088431390776) (lf 141303419347121) (lf 141303419347121)) (lf 1080971125435793466))) (node (node (node (lf 1171595) (lf 927847081589604376) (lf 1171595) (lf 1171595)) (node (lf 34638441930791) (lf 1117024657439916144) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 6493992585651732906004) (lf 761931) (lf 761931)) (lf 115457138711704186097745982)) (node (node (lf 84628054252196339615170568) (lf 900806795349000222) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356146207) (lf 1004403883113906214) (lf 35738356146207) (lf 35738356146207)) (node (lf 15638241445) (lf 1062939679261327396) (lf 15638241445) (lf 15638241445)) (lf 3244351)) (node (node (lf 26940786663433) (lf 8855256906177794457646) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 1044957721847988286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676941) (lf 93463857561642) (lf 15906676941) (lf 15906676941)) (lf 107212987154456)) (node (node (lf 105015105904783) (lf 8855446063959214129210) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434569) (lf 828737103596027912) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114419) (lf 1062953972912341052) (lf 16712114419) (lf 16712114419)) (lf 1008916280780783688)))) (node (node (node (node (lf 1597579) (lf 837756396002066456) (lf 1597579) (lf 1597579)) (node (lf 4362477609) (lf 8265096213702441074752) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 1062924286098538504) (lf 1744981) (lf 1744981)) (node (lf 70926621122665) (lf 8560172060188781084734) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 96217938911367) (lf 1117009263874179096) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953558569) (lf 950349690858405902) (lf 35737953558569) (lf 35737953558569)) (node (lf 778271) (lf 6494019616045590200356) (lf 778271) (lf 778271)) (lf 141303956250849)) (node (node (lf 999903581552459918) (lf 95665967710248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911309487) (lf 122606955659306) (lf 105015911309487) (lf 105015911309487)) (node (lf 66528037642313) (lf 8560090982201348735014) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 129205167055019) (lf 9150512897748741242926) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754527527676485877768) (lf 6272631650169745866760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855513644349823500462) (lf 828759092486406192) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878304192522305566))) (node (node (node (lf 11074183301) (lf 123151745089560) (lf 11074183301) (lf 11074183301)) (node (lf 11289920815357227327522) (lf 8855392028460266979400) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777863) (lf 8560027918612425900046) (lf 1777863) (lf 1777863)) (lf 141303956185273)) (node (node (lf 663561) (lf 1116979577059868702) (lf 663561) (lf 663561)) (node (lf 136902151184567) (lf 1153044109683851278) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 8781442902787499622436) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 417827) (lf 1008911876090232872) (lf 417827) (lf 417827)) (node (lf 8657575997) (lf 116010288545840) (lf 8657575997) (lf 8657575997)) (node (lf 136905372803273) (lf 1062940778772955174) (lf 136905372803273) (lf 136905372803273)) (lf 3162479)) (node (node (lf 1433647) (lf 8855301946572114755638) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 7010510420318724866056) (lf 15772262603) (lf 15772262603)) (node (lf 70926084153425) (lf 1062946276331094064) (lf 70926084153425) (lf 70926084153425)) (lf 927848737836482614))) (node (node (node (lf 4899020805) (lf 1080963973643681816) (lf 4899020805) (lf 4899020805)) (node (lf 12416491669) (lf 9150593980134220103758) (lf 12416491669) (lf 12416491669)) (node (lf 5973385241) (lf 8781478919489890746382) (lf 5973385241) (lf 5973385241)) (lf 17249034485)) (node (node (lf 3691192343) (lf 7600896314765679738910) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078618) (lf 1044951123033391140) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 1062939679261163556) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 127005338427527) (lf 113258154016808) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 122608297689148) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 8560090984400371990570) (lf 16040943787) (lf 16040943787)) (lf 3424633)) (node (node (lf 97318524510375) (lf 8265006138411358617658) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 6567833598545164107784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804336) (lf 1071957873766400056) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 900827140743299136))) (node (node (node (lf 10403045515) (lf 1116998268757737496) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855638) (lf 1004393985495842824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 765693304540315668) (lf 1827019) (lf 1827019)) (lf 70927023808625)) (node (node (lf 1269907) (lf 927828393113272350) (lf 1269907) (lf 1269907)) (node (lf 34638576148511) (lf 116009617457190) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547845) (lf 8707908128071660404772) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 57727112241161) (lf 7600896323561772761134) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 127557509644368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574767) (lf 1098971775351881770) (lf 69826572574767) (lf 69826572574767)) (lf 107215269134360)) (node (node (lf 131404458746023) (lf 1116994970625966138) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965263) (lf 9445561702846107680776) (lf 7583965263) (lf 7583965263)) (node (lf 16712114389) (lf 1044942872669356092) (lf 16712114389) (lf 16712114389)) (lf 954876383787122766))))))
set_option maxRecDepth 524288 in
private def p21653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eaa388c4b702b11b9608a83108d57000c5d586ab183e1ad60de8c048d571ad437281030d551b9635a800317560b6437246ab95262a5c36886aa8e071c74381470183c60692355c1470de2156c355807b03491aae35a8c050ab60b4c3558003175604e40df81df03ca078c5e08c21172e142c02487010af2137427d84f118323074017817302960554364c41f0d911c066108c1100062eac2ea85d7045a30746128173066e19c44a246f180062eac372cbd70362301236ec25502211b461e984908d7b0e1c1da46bb82e62f0235bc3d109211ad60a38003175630140d881bd17ae307c358c07b0d691abe1a482788d5b051c26484d102d60054128437f8026006c0b584cb04a1009627c800317560094017802b18322e6c1ae842906fd1aae5f3800317561aa60db8c048c9f18f45fb46478b961512310c05702d101060208e4e8beb191c220864e821b1d6439a410b821a042c01145f38aa630822f8c10b05bd0f3e1ae837f87aa0dfa1b5c35b09d610841b54369879e1242001c14106d2000c5f384fd183e06ec60242b58eca1b92069c5f301a60ad43ab458f86ba0dfa2a6c50d0a85152e0298166883f1d9436842b78d5e1b5211ec5570ab212420b0c4db0046058426d80230c3203ac14c42318ece1b72001c231056e30440f3814106d2000c5cd8501184608c45ea84f70762107c35d8bf7183a188c26e84bf0bc22f5c2a58c19005a0d6c0a0816502ce01140298b9700ea08f42c78c1105162fbc06485e3000e17c42a686a8847b09c40018b9b0a02308c1188bd509ee0ec420f86bb17ee307431184dd0a960adc608828b047917860a081df0bc2053425f84c11cb1152e0a0813d027e2f5c5f781df0bc2053425f84c102ca09142a545e18012002c0b384c90349163e1648c048a97077c0d142b780062f5460c827b18461aec5fb81410076053427b8c1d0c46152c15b8c04847b2fbc2f1823d0be21b942a6c7650ea10ade5cd842109d62fdc19985f50ea61ab43788e31056d152e27e8c1f097e08c40a0827102ca077c5eb81b5180908f6064823c8a5b040c16f438f82820532118c231184609ee280824182820da2118cbc1028208c41208621183909e60f6823484831aec5fb817d0a12188c270800317360904296838d083e17d43a886ab0da21aec5fb862309c2000c5cd817d0a120904296838d083e17d43aa86b10e0214a413d827904ee17b435e8397071e30621cbc35d0086140c1bd438f80062e6c1c6841f0d762fdc0be84e1152a2a441ad8363005a0e5c1c7836b08721c6435b87110ee2152c2b48c1e8a971cfc39585a70a12138409d8a9509fa15e42a685550ab612f46108bd70a9617842d780af0cea163c1dd83dc8d7b000c5cd83c50d7a30641ad802d06d51af635d8bf704ee30440018a9306ba010c281837d085e11bc23586bd07aa307a35ec5a70b6e30941a686a6883f107c2108c190bdf0d74021850306f9090635d8bf70c46138413b8c1104822fbc0018b9b02821ccc356873d0ea617d42f7841f084212ec60c835d0086140c1bf83c5180a0f5460f856b036a16a45eb8c2100f60b4c0f085a28d6b156c0d342319782000c5cd86bb17ee2f5460c84eb0842396c60e8623046217d215ac6b50d7908c60be850902761d443a986ab0d5a1b44378873302a60ad429481bf0662169c1184e5b8282188627b836980760532120c13b00062e6c35d8bf70192178c13a82410dca1aac37e875117aa30641ad84eb005a10842f883690c3a188c310838d183a30942ec822a8007050401f8003183e13f40a644e78da61d9c3734003807e1aec5fb814104b209946028bef184604fc2f184e7029a12fc26084f7183a188c2f787510d561b4437280031782396c11f82c505962f5c72ec07b034d396e138827302ca079c6084003827e05f413a81570006090272cc1670026069272bc4430531306e236842e8d7705045ea8c191836002c012803f1736094c1308bef1846301409f80c90bc6108406986bb0d561b9412182c505960b1c5eb8c111cab07840d04c1b97aa30640a0814d04be094c13084c109ba2e6c5f78c23180a0324210813f0bc617cc3a886ab0dca090c16282cb058e2f5c60881e103452f560a080430a060532043c563010e069a51ec46b095d02be09e8049039a0552056c0ad002602ba518ce211c560cdc70248f591ea28c451a83f3147928c620583ff146120ce15682a3055e20ca42cc2a70562216247ac411080a0fe452448f3808e14240aa48bf810e124245ac4db0b2615e22a4c549116a23d429088f28a97152c0e78c210726306a2a5cbd707262f522a4c549117e147c45e45498a461494484422b8a9612fc2a4421b8456086c4294e5382f205b45d6469f894211cc34f84b09c9312847244e5181fa046a723c4a31c8d19762b081a48cb7197432d84da876f041c01141578a12055a1d8c3b7087e0ec2727c35d085213fc1bf453181fe0404011452f8ed21c5225ac531096a14ba726c3c307d5392e25183851c930ef41f24e47870a0fa2722c4a10959390e32c866c9c830ef41eb4e3f976e2f840be8be88b47157c0d445a18b4613242d04e3d8342069416ec1030ac2158c24842db85ba123c16d4e3b8a0e154c2c44e398ae215dc26d4e378212047271ac469055218a2719c0fd023938c65cd80f117ed01e603c807d0921) (q (ReplayFast.packedGroup 6 0xf8624d83e087b7126c1ed43df89360f7a37fc7670dfd1b2e3b386ca8e771d9c39e470b8e9e1c2a35cc74f0d7110e63b084388e5f1d843af447d8ed211f2384c7690e111be637c87468e571be439d46f38e8a1bca25ec76509791c6e3b2873e897b1cac25e47198e5e12f223ec71b08f910e638c84388cf3127433c4e358c1a38d2138c41704e11ca6250872886d700b41b54701828a1c022a5c1430a9538ce2528e508cbb051432e4bab894639322d1c1450b450dde1ae837686fb0d741be45eb883617aa067c41d019d05a60a1816882d7050c0b541a1828a0682259c4a10965059e0a1816682cb050c0b241638286058a218c417086110b620b842c86f30d741bc437b86ba0dea1f2c4a307c906a60a281a8834705140d141a7828a069a0d2c14503490f9e25183e687c7128c1f143e989460fa21f5c4a307d5000e0018baa84a3051c1284121894a048208dc4a502350476252811c8d630514358475382861d4a043c145010d12be2508471095d1c160258069001602a2091c4a50245184e30087050be918162528e32885f11bc217453d88ea180432485f50cd2184c29e8e54885f105c06d8605085d047e252811e9cd71a4c3008c210cd2399472a4e69806201a2733c4cb0a852f5e20b80db17ad39962b986070cdd398e0bf8c909cc30e9422b4b4b88422d2a72fc4a1095d3976153860d0c51396630086489cab195c32a84da9c9f123c33647078ec21c1a71fc5730ada136a258c4a10d3212c23b6c62d0eb61dae3b6849d0ed619d23a5c653093a0c04307867488570a9c212c60d0c590dc620a842486db10ac1b683710af10e7e1c1839e8e3b17243af87610e951ace0a08268829b09a40a6826a800f001c38e86b29c6f064c5d9414d807e05325e3cc29176205cc5e3470d8eda1c32718c6590c0219a2611c49d0c16308a361c1450d85309634c84ac98330c2c60c4c238afe171c33c86b50e910db620b836c8e9b1d3c3a64455888611543244c218c2614cc3224c1f8c0e19b260dcd1d032638fa60cc14f05012fde3b986e38e9e1b8a5e0cbc10c512a5606a8a9497df114c228829497cf1a6c116835285270ef42484291852211541494bd78c1210ba190c4a506412f06297875c9737105c60d46f58ed21bd25cbc03101191bb63b686ec952f040c3758a9384c6044251ec10302211d6635a875a895b128423884ac8e6b1dcc389c74f0e251cb630486688e531a74258472788ce147c316424f8cb6093a38ac0fd0d8d188620d8490849f0c7c16f82e1049e1882388c5130a891c1629985390df7195433445398a72136c333c56d0cae199a378c48f0cd11bbe3b086ee8d831d8436046118c26184426d46eb8cb219a213ec27d0ed51ba627885448dcf07546d8436d86da10aa372c41708551b86394872680e715542e5802480e301c400480728c8f143427886468dbf15ec2e346d7848a0b6a36ac24505bd1b1e252831b01d20472282c4750a7e1932239c4a108e61412361c55b03491ad63b6876a8d571964354c5750cd5193e24e860f05ea19d2310c19f09b512e625084b88be70e141da45058d4612c2276c3a10e2a1da43824321864203a471b44b988e612e2273c5f70bfa136a25dc7290d8d12e634a84b084fb1db437d4273894228f2138c46d085908fe0a185190c41055e26a84c9009e059a000c0031756000435441518e521b0a09cc4f10a85015e2798542804b13c42bc4005828a3972000c73518221aac5f786b50d562fbc0128c230bc6000c5d584ed0e6a30440df813915262a5c0ab8bd700022f040a181eb03d205446108b9700ea066c36f87590dd21cb411f824304e209cc0028bf7097a06cc2828507183e05a460e875500ae015431a864308ad00060ab8bd70d562fbc0128c230bc6000c5d58735182206fc09c827d047e1bac3a286d70dc212e45cb81f11842154c2858000897301d402487110335055e3558bef004a308c2f1800317561cd460881bf0272078c0ef81e5172e2f04610827d0092142c11f84e702b100960018bab02ae009426e84ef09d2139460c8c1f183a1754378855b07aa15e20abc1571842079437841578d562fbc39a8c110d6a06fc0018bab027205445e084b70d562fbc39a8c1104fa154c5eb81e3172e01240ac86d30ece1b9c25d823e82a3077c0f585f317ad009639a8c110d562fbc0018bab004a054413e827317822fdc0ef81eb17ae30842838c1d0c7a1d545cd41518a0a1cd460881bf0d562fbc0018bab0272055c61081e503d607c45eb8bc1172e0b34284804900ea30740cd84f30b9e1b7c3ac86d502a205bc327854282af12e439a8c11037e1aac5f78003175604e42858bc103be07a45eb8b97059a01d40cd86df0eb21ba411f4025804a055c60f46b5858e30120abc0030d6a2eaa012c0250dca30740ab8c04829704e40a541578e6a30443558bef00062eac09c81b117ae078c0ef8b971782012413e817302ae1b240a546e58e6a30440df86ab17de000c5d581390baa301416381b117ae078c0ef8b971782012413e81590daa1d6437b86e5047100060ac800103352e6e0d98c1e8e6b30145cd873517ad2e6e0018bab03c21aa63548be6952b00e40114a9180f639521bfc14706fd1b9619886e48eaf07c411a47558baa13c428985428ea707a4289854a8ea314342ce470181021c0239ac0030362) (ReplayFast.packedGroup 6 0xc3418088dc92fb12944be88c7060e26427bbc2ff13c53dd6181830511e13dce28b8166852f0cac19481e7052d0bde25282f905ee0bb44724f718902128435386010cd91c1625184a50e093dbe25184a501593db6283852a9ed701240ec8f5c9e9712947a5832c9ed30ce45994f6785fe26227b2c4a506020bfc4604f63860e22ba7a8c4a511623d4449a490f894a243c48f8307115924b649688b105f624d27b0c50d094615542e5859a9ebf1a9c5764f5d8a1605527a5cf4b06553d5625184a51ea93d6e252896e9eb3128c25288c5012625fa4a4c94b12920fbc4a34f5780ee02a27aac8d11343024c4d04f5385760a627a8c30d12413d3e1fe841312b93d2e24184811e953d3629984e69e9709141714f49927e24ec1f789389e8f05542958f458e561b6a7a1c04b01513d0679f88bb0266206279fc12d024a20fa79ec25902213cee25084a5126622c409488349e7309940884f378a2e152a79acf3516b22ccc0c28ad09e6b3cd45a1818915993cd60c0818f15c13cce23a806e9e63156c3804f2f83f60692796c6971cb13cae305867f0ce53ca623785ff0dc93c9e2c9838907c50ea61d484f5006e0df2726c45b1c99118623083f5095539d63298e74886703a418d812087b71dcc3ba87130dc20f6c21984aa9e4b148428f894a9217242c5394f23825a2072785c7b7199a325c0bd8bac8f6f1edc0b7818717851ede5fc81711a491de63db81330ef113fe27d84ff0cdd2ede5db818502f206445ce4bb79e16062c0b98bb69e173c2c5d04f219e4235e466e81ab1b593c8679081ad036e32a2790ccbb0362354a68fc55f1d452fc62bb866a97732fc40c5817317712fc668f817117e13c7e1378cc5819a0942650ccc50592328278ec4fd0cdd3c6e6988c970362344278ccd950362340a78bc17302f232ca6d3c5cb02713536406851f0fed32d66a68cb50362369a78ac4fd071d3c4e40587f707ee200a788cf11059a0b1c6bc4f119bea0b2c6c24ec19d823bbe0998eee9e1f13cc2a14f09832e3c22786c1e50abe068a785c17f19193c261098c9e9e0f1024209889490b3182c42c4f05892a12aa728c0a10136008a390ce510e413c0e23d83da87870f0c0114f0187d20f9c229848d02453bfe23683b4885b00e42164efd979603bc63d4efb8b2a08221dbceeb0242047c07383b69df301dc0554ef786e619a277ac48b07ad3bce18b810905bd3bc6221845307653bbe096881e9ddb1a6c3544eeb820a038c08e4ee9862e047a773c0fd02213b961dd83de9dc7229433f88a09847039c6114ee188ba119c4434edf814a047a76ec4d10af1393624b83651c993b5e76b89fa9db706ac0dc81b71af53b660d881b31b5d03b606580ec92df3b644b7830f060a234a4b7c8c3060e25ba76cc30b06020c34462430b86120bf418588e491c72294092890690e321c409488e29daf0bfc4834ed588c63b52431c60d10c53b5622e846911393b4e24b84269da314442878456913f3b441f24465913e11945344ed184060f8a767c8a11d9b049448148638c16218c46d4ecb82522422485c8a90252242a757c9d70cfe274a279c4f31d5d3b26345890a9d8f06c40db8d5a9d333a6407b4ec58aea02323b5c76b09553b0e42e812511ad3b06470812510d93afe1b2837090c70494305860d10c53af675d882d025a228a75dc133024a24121b9c48f022109c63ac874a81b30dcc06c82709bcf0ac41828de69d7315d472047478cd219bc24586550aea1d1a282c2bf0c2a14123b5c76b0e3d3ade2ba83d68e8f1d1c1f14eb588ea14fc1d6406b801601aa759c57f0cf13ac630085f49d5f13c43374ead8a3a08442e44eab877a02941f544bd897a1bf2754c26b04d200fc27b838e9d4f194c182849c9d4b1a6c30083531d3b3a743374ea380f60692750c59707cd3a7e0278e689d3b17542fa4e9b86c2124274cc05b0761141635085049d2f10fc1f14e9586ca37f273ac3051ce93a4e1898e8e9d23182c3144e8f8206196436a47198e321c0c1b3459f83d6167a1bdc4fb06f53a36047811a87bb024c1ee4e4d884639341e6442d807a10b2745c38507c50de601e83789d1300f4743c4ff06f938f6249845908020d9471e409f8246026604c809f00453a16727811081670f8405985c68dbf023c05986df07d53a0e281858e9d0315542bc44ed86ca125c276837097832f042134e7f8bda109a73ec03d06f539b673687729cf702847194e7980ee023273bc05b076539d62bf86769ce7114432646178c2e09242f54e7180f20232737c46b1c8939b638983de848f042409140e581ca091a212c2a9084931ce04a8c7298433084729ce550cd10f761c183dc8e9f114c1f240eb81d61d3a728c7090795393638587169c7b0dc429787210955308e07180229833110c7194247848e033a479c3bd07c522d6218839704dd2166329849c8ed3091414847678afe0c2c33c4765870a0eb23b0c0eb0ebf014422b474f81ca008a29cc5330a710db620b836c8e8f155445a46138d26184a3a2c67f18451cfe0a28e3c8e7b183c60c4675855a216224dc1771ca5090e0bf88f2827f04fc1214155827605520acc13b02b1054e09d8152833704f40cd436786b60d9a1eec49b07b9109e20a84268847105421144ab893212aa24ec49d0ce9045e24f81168cef127433b4673893a19ca33dc49d0cf5))) (q (ReplayFast.packedGroup 6 0x267e463897109022c04335497195e2233c58c8b43094617442d048cf95e20d347a548c795e22db45b088cf12e20f647aa857d118e175c5c18b1f036a2d924b8c4a3094212944b848cf95e2233c5b98b3116b206c47da8aec932326bc4c889a90cfe269a4c8c6810d0a26b2467c44d087a3964467498d931a2644340898e919f128c25084a51eaa233c34088cb1337024c4cd48cf894612944cf8093119d2db625184810b422c042e8866a96c32bc45a7cb2b16de06c40da8ae91f6a2e325a1c1d516f5206e099881a960f12944bd830b1eb6236a578caf10906120403d86c303420b7c088825d1f39286e2c28a1a9603128c2e685a095e30d04578834d045d2bc6240866a94fb0b841a0c07b0d850a5e2eb8238824f049c1a18341052e0cc411c822f0bae29f45c78f9c95c3051c0a282e28bd717ac26d4ac5958a2c540d98b6c958b06c40de8b26848704ec12146dd8dba0b7a31fca8d15aa05c457d4127824e0a5c53f863e94fb120c2408a7c9533120c240825314f929fe24184810222095453ec2df03c20b8a31fc127066208ba1a2c345158a2b840bf8a7c868b0d1453f817315310d160b8818b1601049e09382970662120c36e834488ff3d9c7c843458906120425282df05c60a1c7d1421f968206dc5b24127843e00c401d897d024d0cf65a78aed036e2dca10fc345043e049c241863f126a04be12f8110824f1284252812f1176049c41f412f894a04bc09a8818843f087c1a2833109421a9c23f8af1067a0cac0dd81b715c90cf6251844b094210f42e985730aea0cf45b48b6517ae0f3c5838b6095e3128c22584a1087a2cdc57885d30ae62d042ba8b4317ae0f3c59e8b07875a0e4c4a4421f8662128410f83450d4e2cdc23f8af10ba624d223fc25304be098423f4a9d960e2d3c0b6817702f22bb454e8fa717152d760a281a709a6008a23fc4810cda09b42b9838e852f11fc25283311f520ca414b8287090612045ae8f7102222a4c12f866d0d62174c49a8f3b05ce2cdc58a8fa583562b527b8c29716ba11fc24184811f592d7614b84830902230a23fc4a506623ea41948297057a1284353833104720d161a2833d067e2d3a1a2cb37068a2dca1a1c343067e0ce45ae434396aa0d0c5b94297852e0d02195cb6d166e06e456a42978662120414b832b0cd617647b8432b852e0cc47cd429786623ea414b832b0662120423f8669171f0974241811088ff1134250843d0bae19947d2432b889a3ea425283310656079c22581ef0a360ca414b8249028e0784240847f0aca3e7430384db003e00441ae83d701192d665b98b31036a2e3a57bc4fd0cd92b465688af715c205bc5804af782fa06245624ad195ee2d640b98ad09f533ea47d78b799f662de43588b1903622b5c7dac03b1e293ece0da81bd16322b5c03d81a71f6300ec260838e9f5f0cd47d44af189022d1c33681bd15e13ea67d48b5e9f5b175c549866c9f5701ec0d04fa989423ea47d5812f05f622927d5c4a5103e0bc44174fa98942129409a812711c20bc4483413f8bc604fa7d3c4f71f093e9632586a69f4707cc1964f85806a0e3a14bc44d089e129414b4a899f0a2a245684fa18e361cc2544ca8903162d627cfc4c90af13e76240866c9f37175411c4f99894212945b98b3105923b027cbca8d03062b527b3cf671532060c5704f67830a3d9a7cac5130ba604e2599cb331f2a2b340c38a869f2b06340c08a7c96672ccc568818315113c8e15882a71d873c8c7614f9386320d420afc4cd02be008a7c8cacd150e062c5a14f8f809e01a27c6c51302d13da6225843d0a260ebc2a3434186820cf47b44341966e0d045aa4f7d894a3df47c68f791eef3ddc4784f8d9efa129446a89c313670c1c4d94af59f1a2ccc566816f15e93e367c68ac503022bda7c6c17502da2b427bac513009e05a27b3c19114f9230e549866885ef129417b8f671eea230a7b2c51702c92bc61308acc935f26c44d7868b1355298e3408a6292173af433888e30d16242a53ccaaf154206240c38ab91eca29e2551caa303b2073c5534aa3954607545784f53889a113c7a94f8b80a6058a7b3cf8b05ef0bdc7b34f8b894a230c46e830f13c525f64be8af5150e05c4566497d92fa05b40bb8a7c92fb29fc0c18ac4918712944c8897d0daa230a7c4c8d1133b15f44644971919204b44cd48c78946129446680931339230e4b888c705ea230a4b8c2fb061a25c27b3c4a51ece262417d88c49ecf129417782f111a125ee2528f5b11a23d9c4bd4e3b87b238ea36ac48309021b527c3cad5166e05b457d4f859f0a064c0c38ae09f0b2a640c48a7c9ef7144c7bd4f839e6a3e1c7c28b3302de061c7c14f879e6a2b345688175031a2b147b28a7c9f0b05b40c0818315ee3d945444f839e6a2bd47b28a869f03013c0b34f7f809e058a7b2c04f16a7144c0b34935926a2d4c562818516012d4e0bc816d15c124d65668b4302e62bd248dc2cb16a5245e2bf857d122d243e48d858512b922b64568919025220c2458c90f11620c3c181893491631294460830511613d4604a8091117122be25282bb1ea23d94457830712551b263648f6a9efb12947be88d385f60bd417888d29efb12947be89b905de236a7bec4a505d60bcc4724f7b82ce006426d492d894a24b42528f7b11660c1c4a24f7b894a0bbc17888c09ef3) (q (ReplayFast.packedGroup 6 0x22ba0e8c12702ae0a6c57a897d126a0aec0e8834b09061204195821f0e0a3d841068a7d061507460ab829b15ea24d44be8a9d0656074425484f10062049c16084830902113425084a500e201a475e88e30026005c00c867f011a3b3c2b78111152614d412a85ea88ff3e5c59b429b824e055c195829b05763e0c5998f3506321c147b086d50d62082a14dc1570656049c74f847f1666144c1608169053618fe004801301190cae195863f036e06f45a3463f959a06ec572429b89e20f547b44127824e0a6a1e7c03d09f60f3a1a2c40514090a6e25084a5118204b4092887a843f2b5c5af81b71671074610f8adc832b16542c884da82af18fc0ab819503de22f40e88b6f05360d140f781e11656049c25283491532094c48d88dc868b079c0f78b05024e128c25084a516b622c445988bb045a0d347a7892506890a6e0ab819503ce07bc0e88b0509420a6c1a48b5b11623cfa0e8c755025a055c0ca81e103da1d54481809303a1240e25184a1024a22623aac92102ae08b445e87550946128425289030afa23f23aac3450afa1d52490c1270942129414d88c191d604cc410429b82ae06540f081ed024e074425184a101260a6a31fc19502ae07b40f081d101722b7458f81b116c90bde2548a16832b049c17b84a3094212940ca88e9053704b450b4195832a055c14d81e3156a07945bd83d916e90bde45e819502ae08b4460892116ae18fc17b8afd03be0a6a31fc63f053607945bd492189421294160834f16fa3af434088c78cfe240a460c157032a2d7c14d81e303be2ad457e8b7911820bdc53f8b569183128c2508093025a256a14dcb5f0906120414d48bd8942129449084a1094a04b4471481d8126230217bc17d02de05ec5bb8ad71f4e2a3a0e8c1d1154d0a6e1708b78832b049c0ca829b094228a4252812d11e10a6e0ca81270536129441084a1026623aa14dc19505d2055c09384a1060e0a6c36a89df0252219214dc30d05d2128c241848109423df44dd89bd05c2078c04983fd156d06560ca815705360bdc495812d117a0ba47a988c702662072463c4a1094a0c04760481d894a207245ec22d094a07ac0f481df16562a9c08a88bd0afa231a495c29b025a129448542f78536129417b890b025a0a6a17bc1570906120417482e103be079436a829b045a04b417b48b182f605bc0be8a9b15d23e9c5c442f785ee1d5625184a511610bde25282f7089f04cc40e42f7894a0bdc4634345894a231a17bc6850afa2e44582834f04ee2d6a14dc157045a065417484a30906120425084a505361b5417081e503c6077c17b8345120623f446b857d160a09dc5ad82c1069e241433f8b90868b128c250830d13a627342be809315790bde25084a511c50a6e17484a30942129414d89071dae29844eb80931ea607a40ef8aa6853708b417484a30942129414d88e1120623f4180857d11ae3d4c0f581df16550a6e11682e909461284183830d13ee27cc4da857d01263d4c0f581e91579065617481570946120c24084a1032a0b8414d82f705920d143aa89fb13e60c3404989b5089e0742492c68517091d56241848105d2065417082f7059204b41a2444f83d23d4a1a2c4a1094a2384099881e85ef055c14d848309020ba40ca82e1094212941a288af05ee3b045b782cd03d62d441298754868b113c5598b55068a045425284a11243241c485c133105d0d162278ab302ae0a6c116848309020ba40ca82e1094212941a281eb16de045445e857d119f240c463c133105522f625184a1094a23f4458c133104d18fe25184a5117a15f445c434585d212947a98afb04ee0d147b18920889f055c14d822d05d2128c0f881e916de3d4c57d82f716aa09dc1a28927125615f4492434582f605bc0be8a8d15aa3e9c5b442f782ae0a6c116848309020ba40ca82e109421294160834f12163e6214dc15709061204174819505c2049c226844f1efa24b417b829905360af412988b1041e0d14382863e868b06c40da8ae51f361c141a248b189061204174819505c212843aa81b1036a0b2457289e313be27842e686811ebd1d5657d8ad5158a05cc7b08b6885ef049c0ab848309020ba40ca82e1094612940f581e903a20bdc1648b6f0eaa0c1c47483d916c91d5625184a511e2024c50e42f7894a045446e41d1956606c40da8aa11f6a2aea0abc7550906120457882e905c20bdc18582bb1ea63dbc0a1844d089e0a5412488b1118e29e40e88b111592061c562818915062c8c0ab84f11ef50746241848105d20b8445881d116da233c02781670a2625c41648f5892e32d545b4818915a9233e54488cf03622a340c38b54919f128c56a8ae9036a0b24572898912fe17542be8984918f1d54241848115e20ba417082f706160aec226844f1e7a0a52185c4a51eb625ec583830b060626e23aacaf10eaa231c7b78aa6918f1d544638971119e3dbc55f8ab70952267c5808abd135a2a8e2ea8232935b2afc55784a3089a128421e8ab90c9a18944d48a750b0a297a4cfcab3036a2aea463c755118e25c67b78ab48eab2bc424184810eaa231c1708b7916bd231e57883491e951d560478af1089a10f44638971133e2d3c0ea8aa316222cc458c8f4b135a2c9c7da8ac91e5a049c25084a50eaa2c8c28385af0c4a062427285290e6e1bcc4d7cebb057126b624085670cd5) (ReplayFast.packedGroup 6 0x10b626384d50af1036606c80db08592d5e0878490885b11ac2508417078a0444216848f1ce1036606d80d896ab196417182df043e0d2c3354b5189863b725a7c1b71a0d26162ad81a681b303644c24b478d6a28725a1cb43060e0bfc4eb4b4393f60c344da40d98662044c11d83c50c3a169c56481110202023401e80d908623c94332840b1c551d663ac872688832b5c76042958882110c14a4b39809601a257ec60d15f92cde6f58ccf03162fea599c0310e8d0e5e1308396843b0874428443d887a1242598cf111ba12cae27c84fb08612c8e35284b2960f156c0d1423b825a08ea396c3ef1e0908ee396823b0e7a049434d8b2302062c1c32c866b04ba1f8c16f4b2381c2127c068886d05fe03ec45286530e961dbc3ba80db0a5e12ec76a889d022e125c23e809301223afc1dc889916462142593c25d05c51e260bf82808e5b04b4396474780f60232396c23b0e7a049442e88a50e5a3a4c436472d8f121e2c24f80d101f60c1c3298a1d0ede14bc06d8ed5113a125c23e8ed31d7e0eec2f688890d36399444c83850e8d1c8e2978e7e848b0914183830f130509164fd8303135508ee39e824504761cb44148a3d0d362384483874b0ee21cbc3918e348e5b08ec122873d147a1cb21cbcb9b072d1cb6092869b10da03ec17f80e1114a1d2c3ba81110976123424781170e5a19a433580910172024c44e85ed0ace2144726889916472ad444442d19b02356c0db8cae8477091439e823b11ae28f415d882908d2238434d89070c16194c59182e9063228743b8872f05a2232c47086290bda199c0d181971ae12c8e34d8be71196379c45d42d1856222ea11dc2450e7a049442e869b114a0aec7498e6510da03ec3298307143a1dbc37a8b23063221440cb82d1047609041334b238d360d52391c1110bda1bc238fc0a300450f2638483c8848b091439e812d0266118c24a840909561c7c39186b50e5e20bc3a5881f160e17b472e881896330d8c2108e98962b065c6ad4ad5891a0442485c3870a350916122873c8e5b1a6c396444f8882395a072c0ff01c90916122844e90372b546c9424588120f1412282bb08c61254255871f0d6a04b4485860b1dde194c7538a1d05d20d44116881a921704b4485424585760c4c12282db04ce2c4603d803b01192c2e1168356889f04b42274b078d361baa39ec8cf0e7a2894099887c95fb182c4ed473d95fa1cf44504b0581b63b9a39ec71513a6037c154880910163b9c06b8a7315f60c7418b89a713ee1d2c3b886ef0e7a258a580ce791c652bf677380d715fa118c24a840909561c7c35a81330f1e2c0418b879315f52c06437874b11512bf623184950e2a1f0c3e289db0c162bec1748317136e194c204876a95f703f4302811f00ee032a57ac46d079e0ec21cbc397086123960a08266919f2394467446d88da2f5a167c197059d0db6336846d06d922d606d8609116926e6280866c91cb04b476748d38252222a179c5670bda19b2177c2f305de26e2175c8d305d6239238ec71d0c592bc618f876895d332f45478d5495cb31a462081b118a52b5e56b8d871ba60b2c6fb4ad795ae35ec1638d6095af0b341648dcc95ab35b43118d96959b0d7c20c8456959304e42788f9e958b36a465b81bd1b752afe60b8e25031633b2175c2ef05d52af60258abb806201b255ccd911baa0b2c7054ab781fe051c12884d70a6111f620a849708f92ad62cb8e8a955f182c2be86790e6a3b923cec26f04ce179c128479b8f361e740114a95952a0442553c103068f036c088422785ce089c1a34aa1947a00e432c82e1033a023254ec31f1d1d2a6e21f8e5e864b03a419286048197039c065802291b7148428f883885d70bac17888da89db04ac09b882888b7116c2764a998ab615e20afc14302bd2a4617a8f788ecf183c3b340e381c6046a547c1ab1db1119676a846495130b04752442588d2109253cc68314f11136249844c950714346d340ed809a03b253fc4691dc129f60a28a9094f3194c1788a1c8cef15f47818676943b182c24e43c387d20f9c1c583c29183042425288c0939b1a5c4dec6010cdd26ee6c68dbf035a381a4d6c31506a1267e1ae836107ad262618c820c92f711ac372492d925a2f1c0bf818b193525c64bd869d12e1261606d86091d0925fe25188dc92fb16741f5497b896625c609681250f1524d6247866a925b30a46a181711a0122be6a6880a89372edc457849b192e060c5e1492b8f0a04cc40149258022007c45e808c85ab0b542484921880a393248dc21f06ad240e32c866a91bb0d8420c88c38206230632c8490917b0d741b08eb6916303f4248481791621a3c344881691631fc434087f2915f2edc5f48cbb02e234723f3c35d06be3ad23aac67d09b61b743aa86910d0a1fcc26d8817058218042fa86eb0fce1ebc7738715198a3aa23f3c1290f2d1f8e10f82e28eab136c3aa87eb0d0e203a3aac4db0eaa1b74406867d05820d540108e3104a20c6c36ac6d50f151d5626d86dd101a0b04300814c8dbb1a2c33f880e8dab04943d445eb8fc60d943f3444d88b212aa185c0810abe3cba138c46904e210920e8c157024e0cac14d821f03a20d4214dc29b06162c540db8ac8861706b47d2429b966e2b340d88b0a843f01ec36183150d6107462418481118607440938157090612041a5821f0dba)))) (q (q (ReplayFast.packedGroup 6 0x26ac305885108d2305c55185ed1232018409288cb062e0c6c4c1897501be054406f831706920ba477380d104ca29f407b86bf0dda0a0413f8173198e0b2c65141518c1611a4315876302a203dc0688ee6996f148448c4107820e046a551ccb704822a8a65bc34d1e3a2a8a614c00d04a12fde18b831b04a12a8e551891910a20a944ba831b17ed307e0c3817b19212e6e697816f19b52a8e60f8349069a08441748b9b0cde37846628aa31bb5307e614834904d20d3460f8cc5196e0d34551866e998b147430f85f51351307e66a81b1037a35c460f8df0996f33340d881bd1ad6307c6f54c29869209a466981b1037a35bc6f78c1f85a62c1a60bcc1f182e25d260fc31b119604944284c17854e24625fbc12511952f9e0198b388ce7161404a8e6d0ce52f5e2f0835096170c745854bc782222bee06b8afa97830c741a84b9b9bc636d41a48dfa8c270af43094b8d8cb2040c5c64b8f86460b7a324c6690bea19242878e54971b1b444814a2d9c2e339438cc1b31b01180e30184f10be9152e1ad8718834b069418a81a689eb07d4289854a86fb13d41be4a2b8baa0f5456443f187e228ac516868b0cfe28a202ac23f02d2015422b4b8b8baa04e2364c6c902952e2650283f9142d01ae009806a8017004c0058068970b0eac0384b8389ca052a5bec16f02952dee0528f0096f319f42594b7596f22dd4259896496f3210c098894316ea1a744b24b77863a3b7a5bac13310852dbe0258ef896db175411544ed89da2084096887a96d330341cc8e02955f0e1c1d94a77803e00440464a75803a003c04643f187e229dc343869114e929de538868914ed28b65158a2d0d022892515c6830d1a1a3c53943f19456289a08bc3f1155d020604081a081f703ec07082ff022d16e626f8509073616e42954b6186ce2d7e37f86d28c4f13bc3134b478ac2069a593c6011d391f8e08187e293d3129407e89e895e30c6c55bc2bb06a928be1f183e70716029a356ccb1199a05e4647461b81fa047a2d1c56103450dfe1cc836685df0b4c2d142eb8cb2186a0f9c103156d041617782ea81c7041407141a9851607cc169837f0d5a06a2059c3ff016514e63498538925f01844974677887e39ca196c2df05c607dc196461b8c360b8221ac679086a19da515ca2f0d0a28aa570c38907c922ae4558685114d2a8672581f110c9025e4888097127521e659d8490863f006400f835f014e0f92127c31f10f2093a38bc03d0e2d27d629d853509b527a620c8e9a93cb0ff450149b39c2a35fc0d78db2935b056c57848e5828e23924bec41d083609424a3c3bd07cd0a4e2518292917f0ef455a489d877a3a8244cc6d10cd91c7e1e983e2813b027438f487982ba083243bc6ff0e6503ae075829881cb0354072486b84521722432c3bd1d1520f626d865b0c411db610b819703b9135630480db09aa19ba3aec53507611d6e60e8cf502e234f2215c52108551c5e2c78c1f0e1f13ec2c7470b82062b8237cc61b010a069236dc6f90db51c2604989548dbf182c3b6423b847621a2365c75b08f22d1a313c6cb02950bbe17d82ee8adf20c404b883c8acb051c0a282da881b014c0b443f58aca10341fa89f48acb27941fd89e88977012c01143df80a6029a1eec3dd146a14944ab43dd8a42147c4a343cd953623ca1e5c4db0ade0efc0cf856487930ffc20888848703222c1fc889a861b0c344d9437982062a82113c2271d090dde497852113d109f627d8376844f3c5413640d994f209f4113409381b2024c25d43658c0e17ec26d42f397ee0772049c12b024a220409282f310ee0eec04983f304e621e424b836510e6309443e857d07be1c3c38483ca86cb125c1f983bb06ca0f741e4870e85e7049436f812504e621e41bc887d0816182c28f838110ca19641b2849708ba28f40688ebf0e2e14bc385875d079a0bcc3134381860e0e0236fc4af10e50de61e28c250d3221cc737840510f20d941bc8e268db31a6425943dd880a0eec1ee43cb881615a41e5462d8356339230dc8bf0e7d131e27885408977049406c887b022613b2003c0070db1127e26684d70c362b3223ec4c5099a150222dc7471cf2083a21bc4cd06be134c1b0897c88070194202852508b50ee626384cf0a850e8622e8bc0873b012c05340d98b8e03621c0c3650806147c22e849f01f6194c50e876f0ee21dcc3ba847d0e0e1d3425d83b9073a0e841c084370dbe045a021c0431d05171e34e84b284770d94435421d8d3a0d6206cc0d90662044c11d8ed5043a0a74092883f0846148443688a50c16194c183876c8847040c51e825516a90f1e26084c90a8508761e2821d024a108c1e3886c88470494452821d04220cc4089823b0ca60c1c50e87730e9a20fc290840b0ad217221e3c4230cb2040c1a68a3d078e2c9c37544238cb2040c17083c7947a0c3e01c8746843b0364198811304763b54092889d0c5a229410e89ad0c16102c24b8415093e03ec3298307143a1dbc3b887730eea14bc23e874d09760ee41dd88991f26217407081170872023c05b838107d615ec2e385c50c460f1c211421d8816214410e830f16c21d12316c331022608ec092840b01b23b544528b5f0c5a26b64d6886c8c5b182c3298307143a1dc4397862d16c3148441f4b5f843a36825accf1f04d12cae03b80a689ab10c45cd8b2b1cf9) (q (ReplayFast.packedGroup 6 0x11cc34083da82d71f040b5880e88e704cc3cb43db8c1611dc1ed446789a6135c26c84cd098a1d54350868110150e0e059801f0032110c719858d0c0903de73b80f6816702cc1c1849908d60d74008835f003211c423340b388e60e0c05983fb02621e52059c5eb01be1a343708a790afa1dc43b987070e261d3409880b30f051b8609887968bd704c43c944738db211ca2c5c1250f5912766c08db5035e385a239c473093304dc1c142cf85da0b3a239c38308d704c43c5438387f6037c00884cd098a00643f887b107061f7c036854707f214940328c1c88cf01a41d7438388ce0fec1c18817184a1faa233c4610f620fec3f8835d099a13141c184af09621f7c2a388bd0d3211ac29285eb1c510e0e1c1846189321faa1c1c7ef01be0fec3f887f30cfe15f43298f2b0ee21c1c3b987130e9a02cc25787de81670ffc233851f070602ca1fdc4b909a6135c26c84cd098a118424e83fb0eaa17fc23943fb893a0b0406f846107fa0d742c58f29139a180434b85ff0f0e159c2fa879309260fec28e87250e9a21aa2c5c13308c114be0998776893b1184212c425093304cc3bf447382661e4a230c0df084a12e423984d7004213143f582c1139a180434b89710f5211843fe83f30932202c5448bf70299126606f84d309ae136426684c50b4e1d542be859b1c59118606f84d309ae136426684c50aea166c405875507fe15f4716416b81be134c00f84cd00320d8c18e80950b0a1694055816b08c111ce3cb8133101d118662c8c5f04ea312a226c12d0fd510e61fe8f12884f04943bf4425826e04c425c878a882b04c43bb43fb88c211343c183fb0fce1e4a06fc0df0fca04c43c240df81be19644f4858a8723128446e40df81be200c34e80191c8a110c2c583718c0a38cc18e8ef881bf11cc40287630f7e18343e8849908c625c43d388070ca60c04340849d0ede1dc43ba852f0e5e1b04370876b0ffe1054249844d1dce034421383710f0a0aa406f8425087214741c88b190fe91dae4b88b050f4d1d8e38a858a8b1b0c74055447388e624aa2c5c9710f4d12de2c584b70b191b964b5868b12cd199e33386e506ba136a350c67d1c8a38e436e8814873f00fc1c74363960a171c1b1831d073e269c0998852873f171c18e839f0d4226aa1cfc39f0ed61a1418b831b063a104c42589730ec625e2425c68510961d2c4c089870ec7113416086010e4a1d343b1484b8ee61dd43a686e1089a269416086010ec51dae1cf85c7063a05444d4842b8d2e295a1cfc5c7062e0c6c18e82e90cfe10ac1cf813312ea260c1548653196e1b7a1cfc31d0b8e10ac18b839f0ed510ae231845d13450e7e18e884f05d219fc42c87750dc21dc439785c706360c741cf844d10a10e7e209897508562462059c0b3073d211e5f18845816e2e521b1cb23062e0c741b1876b93060c7418b884686c71a6c2ff8317063a03f4773803906c6054442883591526095448c866f00c22c1c762822100162f8c5ef82cb17950d8e42b8ee701a20c6c18e82e9160a2114329860f0266215442784630d022874249876b0ede0ff4204852f109a212c1b18370908f04cc42348458266211242bc31d0d4304cc42b446f88de0d7479445ff8d420b044ec446f88de17fa580c2611e3a0e3a0a6c6b302992ade5d281771921295e16083588eb30c6455b470d82de368a218c5fb08611ad630582af0eb2295a21ac6b50e1a15f41ff843495fb07c40f7861a94fb13cc2a2436386c63ae2517c3191f01276e4ed8da11a4605b466549db93b632e40ba8c9493b705bc0c08d1a93b3180474e835886ff00a41bf49d39a4a061468b49d1983e2ef24e7cd1918aa07346a549cb9a1234641658d14938b0a1c7b245ff9e5217fc27f8c20937f28f4773832e936f03f4580897780720442003c0071eb923662aa85cd0af1217e51780ac8f8b07ac7b947c38a121f0a121c5070a561cc420f81cf04851f0e2958f45015d1ade01e86b71ce11ae6432808c8ce70134034413f82e614240248f468193032409f40258baa0092313c6270e65185e2848a7c81a715e432b8078805b108401680c90bc6034a23dc131112d0b3e17382ce87bf07a41ef44799846115a1f0c38307f20f821edc3fd0b0a19cc33c847907b511de231860b08f611dc3b544d5809639a2218c6550c2d100e30480db086213541ea866e818b217c0628131137d032e43282031c95031606288d9024a217a062c85f018a04cc4e940c581fa217c3e187c508e627644ed8afd124e26dc3298403139612bc4e28ee7178e022c04482e9063a032c03189771c66085c0cb808f018a1dcc66989cf0cf5031625789c50d721b8c06281dd07f2273e2bd83cd139d100e2578402924f03f418b8bc6880703f408889c508e627640688403160a2742201c403124d334e18285850ca619ea662c475076920c648c81331061305e0a3814305212a8e33f868112c50dfe271837e8897112c21f8453088a3b441d28544951f2a3c64a817f0eb52a3e0a4818b0eb529f60aa8f450a51295e341860b0cf128de70c8d81039e34da3b1c697139a17d41ac85671d590b960a3814505c91bb61128221045225021eec3dd16ea295c2918a3680ff01fc07e80a88d7f050c0a2820885030a0476d8a8f1a950a066598cdf035e32920a8c15113521804551427f9bc633940b78d3682a3) (ReplayFast.packedGroup 6 0x25b222dcb130246111421d8a81030e06f44af891f164a16044b585d5163a39141da83f907fa252a08ec57b090a11141f1811d06662cbc0918b1308e62c840c4845b0672244223bc4e5082e11da22dc473164216142bf845a88ef2a040138b830d9e1cac294852b0c460e341cc8b2d1d122c6a22dc1891626116c4ae4473824602cc57785130bb23e045408187122e243a199c123162602cc577833b066611cc2898f811502061c4888585127511ce33e829d088e10ec590864d0c4a286c4c7433396260cec33e857b01662bbc14e8485088a111c21d83eb0ea62c843268e4509ca062431285070b5e14a4513873702661bcc15c411d8af602cc577829d090a1114223843b023a2c5c1a68b2f06660fac3a98b210c9a06243128b748667048c0598aef09121124199811b0d8e3e2a199c11d162e10ec1a68e45165e048c2398585066623f2239c43b069a39145978151066712a458e411d8af6048c5898489090e1124174867105c22cbc08e8333060a11cc464857d119a116e2eb845a88e702cc5778485088a0fac237c07707bd0cce2bd8485088a23142c283e311bd048e0598aef0912121c2428445089207ac0f481e707d62a9458b812305c20ccc08a846f11bd0cce0598aef03ce07a458b8aa5022a02cc577841b0912121c0f382e1083a2c4c58b82c7161a09440ae8333089207a40918445090a07ac1f58b2908de22e447f818908b619c45908b8b0d2e2cba237c0b315de07ac59481e9154a0f6458e4333962602cc57781e7162e0ccc244844903d2048c5528445090a07ac1f58b29022a22cc47488f1031219c42be8b21165e1764476446d961211b405e8a8088db2c240598aef0286119c05b8aa484eb0e644a740b3816609d4586814708da119c54080bf16390ace597829d088e10ec1598b2088db2a9405c8b1c8567193431289ae81672c4c23686cd0de605bc19c80b305662b0407a803915021224224843b1672046c72f8f4081670ce4059446d882e11b420b84ef09d22c6c1e78b2488db2df40178b1b079e11a622d8b1288cf00c420c841d00ee12ea231c45b15c606d4563445b837a06c4592443d887610f2226c50b1ed61b6c2c4443988f6285221bc4bf098216721fdc40f082628d21edc40b082628ca16ac2d705a90f2635386370cd90e5e1cb86d900ce0d7c1b084d3099a16741f143978f7604cc3bd43918d2611ba016c4eb00590bbe23688b483ff07fc4e241f983f20bba186c36106190e0621b8066849f1afc1274161982e058218fc3c90701045e33f8116861b0c7c03342fb85f60c321c1c0db072d0dee2898a2f1ee90dce0ae829886e3013c3e24327864e0d8c19742af807a0f3c1ea8eff06f508061008f3682eb05d41578c1b031e06345e142af82ea2eec68b81911a4905d60ba82af02ee05e45fc42af82ea2f840bf8da282eb05d40be817b17d106060c082af0d5a05d40be8cba83030dc44e98181031234721b8cc8f191a063c64b42af82da05cc38641359e0e2284205889281ef1024202888881bf05ac4b440dd991a32fc0ec8c34816703c415940ab8c4625a2037c4c31ccd019e037812b00ce01bc4b8844c80cf0e440378067024a1df2037c0ab00ce0dc43be806f0f8e0abc09a80b30faa27a4328846901be0d741af87db0d060e0c22180dd01d212c43de83730fae0bd432780d10afa1b7c3b886b50a3a1b0407b87ca8707019c1b8806f0f8e02ac3ed86830c1604d405987d50efa0abc4f486510c0a0ba450e87710e5e0e0c34c87d70e4e12bc3e54383826a019c05983710faa02ac3be806f0f8e0abc3ed868313d2194430282e9143a1dc439784690c1618a42f686df0022007c256866f0f963b1428f85ea80df04d403380b306e201bc3ea437187b604d2059c13507b602ca17cc58505f219e209ac38301560dc4033879f01be1ea409a83ef117a1e9209ac7770f520fec34d81350f410fee3d787a908c61a0448186ab0ace1e941dd84950e421cb21c1c38301be0dc43d584d301561b74033879f099a1ebc2cd857d172223721c1c0670f3e037c1b887ab015618741c187af0d4e15f474988dd0eee0044010801f00321e6c154842316b50dc603383910f3d02ae055837107f61b52055c4b901550fee05584b906e2019c3ea83db86c21064460438389a613342cd437181660d8420c812d026623043bb40b380ce04cc3be40ab80ce1f6405980ab062a0e0c0818795003e00641b880a90c0a110c72f40ab8166019c3ec81030f2a007c00c80ab06e33ba42c540b38f2a04c43f8406780ce0fec1c183fb00ce02cc1b887ad00df00640374383901a04cc3ca406780ce0dc64b880b280cf249403341199aee35440db8ca680cf02cc00c811900ce01be394844306e1019e3d583fb0166046434e84ad08fa1a7425687a30a3e1ddc00880190f3201bc0338c2b0cfe1eba08cc1190a5e1ea208cc383058a008426b80b30e2a094407e84a507f613342628019093e150c0b481191dce2a4c12f83db069e004400c806909361de21edc3fb098a13342a182c501be0d7400880190cde1ac40348ef107b6119c21c8ab887b71314269857882d72a8c372411981660d7438a83fb094a0e0c24f84cd003200444f4816909a6166c1b0801f02d60464055835508b619841eb416b858a02cc38a802109ae094438a80df0c360ba41b1816b07fa))) (q (ReplayFast.packedGroup 6 0x3222390c0b118dd1c4e0058b9681cb0394011470f944a04c445042fd93f6275c17e89aa8e1b05c469b47098e7a29c2383c87300ca20da37bcdb50186382a379c70916e91b9e43a809310fd1b9618c82bf06a91a964fc8197135118666f18ce504fe061c1b88c0c877f390c3368b470add06961df8087034a1a921b9c61906e51b6e04889a080c7018c03089368b0f0d2c1a68d9e82ab055436d85868dc3149452046df8c4636b236ac06300ca20d21e1c58307850a7e198829e8c4f16c436a45b982fe16e22b2c56515f50bae08182ea805700ac313424382fe090a36ec6590fc504fe272813e8dab075471d465b8d262c9a1e5c05b151d065632d8195079511361ec81d9089908de611823687c316141f043eb8d1227fa172c35f06c20faa11bc10906460b9411b46cf87ca019a236ce0519b605cc697443587fe15f421a846c8d9b31543738d4a87ef061c65943f587ea27dc1fa89e707ea0fdc4f9429388760a4a360ca690d0629aa1f0c09507c10ea61d483d68d7f029472546b582da336a203c407080228fa356c3870b491a96245848d05bd1a86245866889ff3ae427f847a8d331a8434c868114411a8e1a082d087d70fac03345398d2614e42fa46a18d121a66511868f14dd09c61388a4b02662242138c4b30cfa1a8447c87fb0ff2294434c8a0d0d461a945278a4d0e2a249c44889c913de09c429089528d430494448469982622242346ce63174919e60b98d208c6f3034672818b1c2118b65ba862d0c6d19465fe817f1a51193e327868f0d1226c2327c9ab0d0626a2325c7b90d121ed231bc943127e1a044a2462d8d1e1a0c4b3458d93c6277c34089e08b1712640b681710c51046608c858d0362162a2c6c58d19b518a65f181b1179517e63e987c908021f322f8cc85035631fa0e4cd7d0392313a171c65905c517ae32a82508b1b04640d68cb88b1735dc0d58daa85a30b442c5862d1b69162e76381ad1981160e1af836107c6019a2c0c9350cde2a4c1ac456f850215bc2c081ad037632aa2c0ccbd036a327a2b7c2811db606f4574424b849617c2297c07b0a3f1ac45a3866a89db2d0c46b88e10602241a275c2c11d61130e03d81a4847708ec43344bb8976331c6b381ab1b3d12ee25d8d49036e328a25dc1b1035a32c2258c6550bf219a224fcc8b191a06b46484499893234340d58d18893306dc0d88d0888fb0adc37b42458b2e019c0ca41a1834209144658305120d11ee2458f271ca9071e0e38d0c8343091447040f581320eda078c43d0e51021604280ef01e22f3a042cb9901ea31f2040c1a10102021408d44778aaa172c3a8447388122562237c07b168d07ce133879d022200540f9409b81362eaa236c7490b8911a6209840912ad05ae0b5896912ca1a144b6446589da1194099812511d5119609884ec853f0a8441982ab053e218222fc0fd184639ec54a42a986ca394a150c2a1106e20cc42142a18542248c154894285430a84419892888b712fc7cf4459940228cc3448a3888433a5c72f43b588ca3b5422c845f11450dee6008bd1059a2fb219dc2fd11950ce66fd8dcf059a360214bc29717790cce26f854f0a523e842c34297852e34c215ccf111b9507360e681d51a690ace5f1817f1b590a5e0c58c9084eb25fc03342378646027a0a5c1f7010102ae0c780aa8247105c222843b0e1e09f401b83b4812f0a1c0fe8f8a807f025c563827b02462cb40a58097158e00fc5968a81088a111c21d8bd504be0e3c58d8b0f09ee2c8432583b30c46064c13a414b812e2b1c0a58e5b1641052e5608097158e2f5458d8421088a10ec091851d07662a0458d8399082e03bc4434123812e2b1c243812304ca2bdc7c241239582048c5878097158e105c223843b1f0a3e9c5ea850116422c6c596864b0842188c4b0817d1d3e2bba091c097158e0984596825f15822f541298b1b005a2c3208ec0370e1d044e27281730a1214aa059c4890221025e08e8097022617b40598487052e19b208ec1130bda121c3344097822617b40598097161e121c1a7866882272cb404b8b0f09122a4a059c0b31611025e04b846c816706dc589409781662bbc0a1841b0832025c594851706e22a04013818702260cc4234855509b6137427884f902962c8459686cd0c461bcc07a82b882272c4c19c80b315de025c59483711502145c0a1829d0836106422284470876044c2aa84db09e213e427d8b21165a192c58d83b30c460e6450441138246025c59481130ba208da089c4870cd5025e0918485088a15ec08e8113012e0f8c0564097856604742bd8123162602cc5778485088a2a941f583331642144c7c08a81030e025a199c445090a15ec1f58aa5056604740918b130312025e19c809685670acc08e811301662bbc1a68b17022a11bc55242b3823a15ec09180b315de12142228b2f08b619c458b833305661d4c1bd8aa507d62a040c380f50add0ace21d8b2f1c8a2c4c19d811d02262c8427281890a0e18942d785290e6e1bcc159445b88e615ec0598aef090a11143a983eb08b511ce2238b2f053a10ec239411d888a12142bd83e3023a048c22d847b1502061c4af891f0b0616044b584770bb22c8223dc11d024602cc577804f1f02144c590818912be2c741ec8ef91549116e09180b315de0a74223843b165e116c7c0851308e72c8432681890c4a) (q (ReplayFast.packedGroup 6 0x121c034807108ea1d822aec7010a5502a6335855d0cde08bc53b8a750b2a0d92053c66f04f6030401380a9014e176a2d1c7191e8111ee31f80771656023401c8ee6814f19ac481822d0b4629d431f8a77126a13cc5a9847b014e1bdc37e859f0b4a16e438184090341167e2cf8e068def073403b86f68e331c6466e8ba50326331a38cc719030e062460347219222247c34489188e33376c0c58bf281530304481852f0cd6195432b893514ee08bc53a85db09e627d423d80a90da601c4388c0b101720002054ca75045e18fc53b807703da2f1c05447039ae6335c0d98df68e0305f40b98cc682cb05940b184bf00120e3a2f0c5e10316302c5ca81db180117866708c3903b6335a14bc5e1052d152e2a58d328dff33740d98d788bc317840b9817f17491bf638a81630c3607341b146f792ee0232369cc690c9f30e40d98c4e8c4f073c5de4619826620da2f0ccdd180e05c469841d7826622020e5c5e103ae34d40e58d7c8bc335cc6fc81cf1a5914ae6988c91031234820ebc1d703a63432015c4e5073200ac29545b9895205422d8cd2f177a02d462341cd839a34d468681d5188d07362d881cd039e31aa2d8cd7d03b2313a2d2c99707fa26622cfcd770366336a2a8c40907e628ea053c63f09163be403b80a707c6114c4db454b992206cc686450982e22f8a27ac3650cdd13a63aa8366830b06140b6817919b9061664881851a61138e327898c897b38146978dfd09c6185a23cc4bf098239042d2438381fa11921bfce3308c90dae25284788387308c71941c18386313c0e08c46838f080c1ab41c38386071a060c1c901810d9e3f788150d12202a1adc0290673205c40787eb0d0620320aac50b02a90ad630083f0850308943f7427f8706010a118c4ad00e107fe27386110c9a10fc28d41c9926a3ce433741c5832205dc698415b8d02247a072c15b01c9063e01d8e78831b063c603818d1bb5063e0c8818f17e5066e05e884480ab144c3218054830707240e281c318d504f60dc8e0c827704ec5d2819119b904ee0c28183180d032655b818302da2ef205bc0b718d1030639b828080eb0304703402f81623152014ce550cd5009e03a8fb5004e1bdc03a85cd0ea22dc45b98ce5005218640178c0d06e234dc0b98e1109e2112c3238a83075618d422b80af806219ca017cce50aaa173402d81710c6e1c4469b850d0ea6392c2cf402980ea009c37b8751019230340148d8106e234dc67283d3027631bc09e8e110a1200bc5af80ae827b15542e684f10a1a112c1f2859a827717340f88232819302fc7054029805201d601386f70ea2385c13f8e1109be0f140898d81027a154409d8ce500ea09ec5ea8e1b1c060d6c0648c0d06e234dc28484bc81932f54701817f03260dfc69b8de30dfa07fc12f8253056a32246e78339019101d609d8ce50076044c6c0855109be0f141b38c0d06e234dc5ea85091c0601d411985a71c160e4c3e1877680eb2f54701827b1c360dc469b81131b0206fc26a81ef18de01d405786d304621bfc0cd836b0e4e0ce21b3c13b19ca0f141b38d371c1616e439986ff06fe2f54701436784021c8213fc0270dee385c72d8ce502771c64089c1e51a3d009e0138fb5004e38643a88ce50276384413f8d3707aa00bc7058e030e0616c41c98739022500be27283c507aa382c701802f0e5509fe70c813b1c22141c67284e5004e1bdc3a883c504fe36041ea8e0b1c0616c4017839306ce1bf4381871b0e72189c2958c6f09ea18da13fc4e9004d04ee67280271c321bdc3a883c50baa13c42f08d37027628dc1ea8e0b1c0613bc606844b11e6113413f84d518de0f64259854a89df13bc0178171008e0e545b08f5c8bc7196408186d08bc31d4c6378e0b016a3a7c606454b92ba104c4ad44e98dee077c1a0444d846608e426a8349041d04ee01380298ea22dc45b98b8d0d61009e70c86f70ea20f1470b854f004e04ec6c0813d0366339472d827b1f0a384470d8bd509ba141c701835b00523a7c25e8d368053385c70c8e11078a3a7c69b8a370052012426a8c6e8277385c2a783c5089a3e9c7c285e117aa384426084dd0a0234dc70185070e02386c09d835b18de01240ec8029097b05f46f1825f04a612f464440298b52153c7ae80290da5113670b8ce500f62dc45b9873f03be34dc28581e318de06fc274854f078a382c2d683d90b121d04014c73b0ad5009e70c8e170a9e1d441e28c0d004e11346c0813d1cb6384426f850717aa380c5b4872d0052152c0c9827b1bc6386c12985e31b9d1b261cd8242889b303470b854f0dee178469b8e5b1c2216a40bf8b7116e61132013cc0d19ca1de40138d36889b1dec705844d18dd009e70c81711c2e06cc6c0802709d21dfc3648c6e8eff1bdc5b88b730ef7078c03d873e8ef3385c67281b31b0201ec37b8b7116e6077c39f472d981a1cb47014777967231ba27ac1e900963be44328abc897b373c1b585e30979093e1e986b105aa0d04018810b16720832085c4f1028a0d040278f7509ea00c4358810b049d1dd601a8f8e8e5b2da41bf88770e591d4638987508ee3175427880d28ed704fc69b47638e8e0b423a8ce0b017e30323a4c00b01190fee20483fa8e6f240c297472d8b523db2395c39306cd1ca627d8e7c8e233034672863702e213c43888d3680ab18d402a472784b2) (ReplayFast.packedGroup 6 0x15b415443db9dc6228a015c02b02db3ed401440c1940a0fb450b40bb8b7e16cc70740458bee1bea015c045017600ac30b8830805700ac02280bb040e06fc06040bb808a02ec119802b02d60b040158045037e05b20e6c1cd12c60ffc205841112b62554550894a839b104c23481cb9e9e103c550894c82db0d54060c3631e8102ee022802b017608b401880c1039a2af45b780770d7102ee0158045017603061168830817703041ed40458396032401881851f0e011401486730c4202ec27285b715f205b456940bb830a03247c383b9089a14242338ab101762cd2310c02b03960d62226c13904560eac768444b87fa298c532435b91561a2c34088a8839700a4022835b09e200ac0e58429089a135422582e507d213d425487130ae201c423a85370c4220241ff88008c43139c324435b852e113429541cb96da04e451583870226113426a84f50172311c61c816f18b5044e089836f06b60ebc1a485b3088612a43028ece808b00ac01485750ada15cc0228f870192061453a8a770c7e00c4298806d1d8a14d44fa807d1caa1882022c5750baa08b4295862708da0d240e584a9135602e4338847b18c100ae01581c9008a00ac1f885ab819200c437684e5830a03247c38b351a3232cc2db85aa8057011401584e50c6918ee31685530a7e24fc49c8401126d18d63908617842e34646a581cf1b6113960148045030a0324015857509ca0704018863f00da14fc27145538c5a192c299402b808a08242a980770b4e00a42ba856d0ae63b1453b8a75007a00e4018862d0a663c8430b82251a3232cc6d88da917c63214285802a8c2f24fc088812d01fa22ca299c5331e9a394a284cdab0d6a34ba0c2c1851a323c5c6d640c98a12032468c45538052011410484e58aea01dc5cb85090b163242022c045045d12d649f840912710e761f8839d0a961014520853708e7139c7294045847201140f681bf0052169c2ea84b50aea18b430e84b7023a38146978cdb09ca185c26a8047180904762ba84730f6a25541c8840507e6252c4ad8385198a11d408e876488e71a2423944b7927e24e44a284091be619c470444b58052175426a8296808b011411742b78e4e311a0e4c1c9056e1a443438966856f258c344896a808b011411c41558c7a19a2022c1cd05ca00a42d385d502aa2acc6238ab1189e31ac61c8c6518ce142c2728173056e12d43da86c9172a00c44b386830c5a185c2ba856d0ae601143088e711e66198c32244b58d121a3c1fe84b71f4214a215bc63b127d055601485d50b4e073431a864302aa34d47078ce11c1204fc20784050aea25520aac5a7039a0adc6978cdb1aee3814024855309ca185c3418154856f169c1ec82b712b622747238955080a252a15bc3d90d121a3c20784b70e86043415b84b51ed634c2321c5a7039a24fc31d8d2f19b635dc702804909ca185c3408e090aa6055231dc40907fa24e44a3893a8c6b00a42ea8631817211b2313cd351c1e05cc67045f38a263c3a0c1c1830d9906360c68dad1b3e064c5f1413b827632cc5f1818b1b5902a638c82870151066e2548700805f211c0cd802e809b01343af45e1970a19cc76841c18382273a2dec53f00e1056e48e815b12310ace318863b056516de31a86430ce60ace730807082f30acc0bc8177180d16ae0b7816d1b3d14260648509196515760c9817f1a41152e52c8a110d12294a166ca15141e1a0450941c9928224fc342894481bf11d466285f30d59030605f855c814f04b441540298392029c01480c101be077c11940df814e3a7c2dc8029018208cc05380c103d21dda053c9bd004e00a405380270052037c39b89350cde0b3426a8a9306dd14ee15d871889eb2e6c6ec44799ace37740d98cc688530b041b7411388523012053c0a70226143478743db9a5e35dc0e78e08873b20243f6868910250df620883da86df0dbc4e88d2086df0dbc0b88c1f198d0dbe5d2816f17e50d6e69a8ce102e2302a089c1131c0e16dc70241138b7a16fc70640a7814e38242d58e06814f16cc2de8e128053029c0608029045a022c0898e5b17aa0e3c23c85da82271cdc06080a7011200a4116859f02261cac1ce8be71dcd044e0538089018200a411681130ef10b36395859e822702fc2cf402981820d6c01481eb045d00a6337827b014e00a4060835b0d52122c1eb836f0caa1aac089854b045e173c37f859f071a169c0df81f1156a07bc12286d30e06051c09f8cc3194a0b343e783fd0fa50dd639987508053029c060835b133e08bc2ca85910052050427a402986b60304117859503e2044c36980c10226029c2cf899f01161aa4337848b07ae3a1c1ba80290dee005c036435b804e0df42ed853b0a6a14fc2f0814506b5178605385db1cb6022c2cf80bf0bc22ce4395455d97a2189c605452b8a5615746ed816f19b90df61be85da8ef32a34545873f0b711dde2cf80b50da510a666d81711a5d0df6053808b0eee0f5c1be866f126a10a40884777891619aa2f0ce5b0e6e16e2054c5e11c1e319c0ed8df4814f030405480a68ec31ccc6ff87518736300a39cc9490e670e4c1ca8c068e5b0af42fa472b81721b4a393cc6702e630e237fc6ff1c191c067028cdb03163012054c9350cde3ce448180a91e1a167c116847b0da618fc73486f7816a16e65d28c0903662f42240c6150902))))) (q (q (q (ReplayFast.packedGroup 6 0xbc02381e9046500a60158047005e07a4014822e812f38240e98d76805300bc0148047005607a404b857508f5025e0b6802f008e00ac0f487531f16025c29d816a812f00ac023802f0ea613aa023c04709aa00ba023c02b005e011c0298b53012e08040148fb50276177c0e440478056011c0ae8029012e050c08583f1067202ea085c02b008e05740148143021615d42b6857314ee11ca085c0470c2a00ac0ae80291f6a025c0a181c9027611fc278854508ea042c144863d159a394a085c02b00523ed404b802f039207d4376819b07ee12ea023c0291f6a00ac01781f5012e014c0a1840d1f1a04ec31681c907220f3c0d18047049d02ee2188e3e812f00ac0178359012e0d5a054c761038100be0158e9f017600ac014810b005e15d408e85d50b9a08bc1a08fb50c7e059c0b187150a320fa415783b102b602a40fd8f510e7231920adc5d50762056c3808761048e169208ec029005e15d408580bb00560d047da863f16a6059c09d85170306056a085c0bb0056050c014802f0aea0e441a08fb50c7e0f3c5a9816702c6145c085822f0dfa0afc2d1410b8346060c09d89130a0a1c82017c0bb046600ba05dc02b1d3e00a40e381c51f6a02ec01581eb021615d408e862d03fe1c0420283f3081205e47238a61142e1a0c52f4179948629143418a04823b00a40e381c50aea15b42b9802b02863ed405d81eb05ca079c085839108e60f3c28c83b107d2047438087610aa2116208ec3b1005215d425b824f023a05e451841c5838e08e405dc02b1d3e071c116802b03d6042c0148fb5038a05ac14683d5076202ea146c1c7021600a47da822d038a05ac38c802b0576116c13ec63f02d1068e0cd8f210732068a0e2c4eb021700ac0a180290a2613c413e85d50b960b940e28547005e3ed40858f7507560e94105828d051e38fc20d829b08ad071613e802b0566013c01881c4856709f401485d5005d09f60e382390056071c0f585130052050c1728139008a38e431f86e51f19071e0158e9f005d066e0e38be281771c040cd80bb0ec22902123c99507de264a060c0c1141d07ee7008c6303aa35d2060c0c108020fbc50141c797a206ac5d241a399b2068c6d441858aea39c2089c3f30812285a06fc6010d41032607f8490808f11d4557402b805200ac06f81850192011c08984ea838338140bccc05073237f2089c1c708ed011e0c280df008e05b42d581c88193044c06484eb01bd044e014802b0aaa037c0c28f610a1a011c2cd8647070a00bc278805707ca121424584730cd2003c33982b2819306140238029039205e40148fb5005200ac2aa80470a1a166c3238e4b09e207240c280df0192015c28481130062170c272418581be061427580470471061602380290056155427884770a1a191c2cd8aa111b1037e014802b1506011c0b580df02f33ed40c240df82d62a0c11981f11f6a18c415b405180e239a423a80510759011e02380310052002c762404782da011c01485750056172c2e681790c7e037c23d83410382046448c84091229037e01485cd0b2e2c2c7ab802e808f011c0148247005607ec014804706163ed42e685cb02f2155479081190c5a15d406f872906ea093e49b89510d12252a0fdc04703f600a4123c07700623b120fdc1fb0056165c0338595048d07ee014802b0b9a172c0bc8597008e07ec08c862d0aea04747a4404780523ed4023424787da00a20e6c11b08c9068e0d58d7480af0d7c1b086ce808f00ac01485cb0b9a061402383410b2e019c01485730aaa0514316859508e5011e014802b0b9617340c285750ae618b42aa811903821c842cb859500ce3d2432584728057073401585b5005100ae02b81cd089a011c014802b0ab605141f88367034607240c28179006a2c020e6c16d005200ac023823304fa3cc417280570ab60514358824f0aee251c3758247039a1844273890b00e1091e0f0816b052e11b405780bb0896091c767427d808e08e20d1c6030345093e2bc84f90dd507fe16684390d061a2452a404780523ed4014857500ae011c2ef41a383fe17d2023c0290056156c12780290056015c0a281a30722187479885a706822ccc1e781bf03c20a5c25b811d0b62301402384bc8347156c0d1824f845a3a8a0d1c62d16660a5a02bc0291f6a015c01580290d62087c375810315260d520aac3130632068a089c54b08120e7202bc1550226015c01484f1005610a426681c904fa3e1c127435385aa0832127c4f10ab615e43768b35049d09f611c8155822600ac014855b028a13c42c185328227015c01483f10aea2ccc015405784fa044c02b802900561ac410f865902aa0d4a13ec27d022603240e444298ab605142bc804509d238e213ec0570226032401580290b06246c29f802909e2156c0a285750722154c49c863b04fa24f474a89368227015c014802b0ab617540128113005200ac0e6cf31128e08cc21481e1039a2d8c7048c651be619c435883d312be230440e4113805600a42ad85d500ae07241b7863d0cd2196400240578b6e015c064816a80af16dc014802b0ab600942d786b107aa1bac02b822b02d6144408945b7805217542d785b5923600aa2d7c02907e21754064862c889b11342d741c58a7e01b20bcc179038a34622d7cdb10b5e36b2226c5b50b82383a0e2c179038a2ef21f6c4fd0282) (q (ReplayFast.packedGroup 6 0x2fbc1088e9f0766039415b82710126101c1b884ab0e4a1d3417d856915ae1724166893085f71cf453642b788820c1c1b382fb06160e0415b8f1105623722072c08901ca08ca183c3dd02660cc417283c10ad23c4444b8825060e37421eec3dd0a9238f42b488d289b304447da82410a02393a26bc31305761b5c5eb876889a707ec70b419d9c0e336c0dc8daa802300440ce40eb802203aa04ec011013913360088e5081eb004407a40e5802203921b5c01106d5070e00881c2832b00440ca44c5802214e222fc01108bd0aa600882a8897b0044308409f8022027a25dc0111c7d0d960088364896f0044611449f8022184a24ec01113e91266008883c892b004457d449380222a521dbc011076d11fe0088e5488e70044735446d802214f2235c01109cd0586008816088c3004429844598022136a011c011004504ee09d88a88897236c44685231085109e0d6881a8033370400c8da4884b2e7c645817b194510660de841917f605bc5e24419830e05c4693441597462fcc0d881bd179e0d0459b430d83620c321fdc3fb19fe06c46c943fb837a06d465442cd859a27ac29189fc872f0e5c0c48678872f32440be8cc6870b376c1fd8cdc87030e04291852114850e063708a7086eb0dd41c0818903162ffa1c0ce3719a904f61c08cdd027a36b21c0c381036e06f46e0438199fe06ec65d4377835a2e7a1b0c1b51a9d024e480809314d10d7e25f84c1034e004c0b4435d85a60d42186c18717b10bf6044808b02d90bce59d8b4b158505b6008816c85e30e14178817b06ed0bc65ff817119a903de07b8892856f29542b48a70851b2b6c56e849085030a3414083f307fa294a146c3ff0816104c523428194ba10245244275887a397a113ccf719f6199467e414d8cb21c2a033cf191c21015e66a82b7036235c2010cb59029a30a41c740198c463712008c0190022109c09580198022006420a87a0802329dc4cf801914ee0c3402b801908c209d4186806709460d8420c835f113e3ed414686610cca1244087835104ea004426b8021044e007e15d82508033004400f808d13d200644cf86610965006626284cd06ba019c75c842508d6150400c802104ea007c0088b5d08c20d7c17987d51016203c45787f70452104417e86a70fd60a046e182f11d5607bc71242fd901e1f54212880d01fa019c38a8b77072e0bf43a242f386ba019c75c827501fa118422c8b7702661df41c0808f072e112c179879685030a041cb8235162911ae03384d3099a219435f859c88c3249433e842508d620442598461101511ae26684d909ae13142698b790ea91186340881488570e4c6094425885612e4230846b0856109222cc13708c111360de8cc088971e4c099880a885710ac1ae806714ee3ae426684c504662a842a2824e80af019c1af871f03e2015a140c22905010fbe1f7849d1ab606d46e34439867e07ea200c275080110c62cc88f288533bac04c861a88030c5c2b28ee687f705bc69842378d2615d44de419d833a08da1fbc1bb035e35e46bf86231acd0fbe24e81ad037636621d3c3a3074e115a1f6ca2d07da341c0da8cae87db06c40de8d9887c7316c633862318d90f2e1ff83f9140d07666a08171184d073e0e78c8b03aa30c20e7c1d9039e30ca001c3cb0eb61aec00140c185660302182c1b518650bce10c857f032e39d418282f287bf078c11943db9f5615ba172c2e5114d0f0643688691c7a219a048c091133504ee09d8852806b0ccc0928034859f0a3c4ea4035806a0b3a1d2c6fb16b10e7620585c486fb0fec1be40eb982e03aa1c8c10305c10df61be8a41080a294a075c0e501d50e166958bc9030e3272184c26f019a09a217ec2fd06020c144ba4303860623841818983061226d21bbc16f17650dd66818ded030e30aa1b8c495092609c21b3c9f911c2024c4f8433b83f63842181c33b11ae0c0c4ba433b85fe0cea19cc60b0c550cce1ad83da8617228c414809311250bee37988ba85b70b6c12a8a3c85db04b441742e58e7a2252167c905118e241a166c52506ed00d601a8ec9121900d63408685121100ce01a803304dd0afe29288f6856f161c6f142b3881e2792155c3fd14310a960a386b281eb0c7407a41dd8b5216ec0ee428f818a1a1434589dc851b14bc168428990fe1a0444040d98cfe03620d2c3c10349085610a86a88427141c1094179855605e2064c41d0191093e34b84ea848f0f5439441f3947a07ca10ac8bd09fd084e2d4833281a7022406942018932127a04cc0a500ce0262014c0291b6907ee33e802881f3065c32982ed042a15fc73a876f0ee61bd437182cf03ba03e474641f58a2e177a0e9c19704263c246a4816f1a11071e6a28171185d0716098888c838304c441141a38256208a0aec10502b9066e0468e7100ee112471941838306006455d4183957601ac00480170096070a0bcc675054a27020b6cc230c09059e4598125106d05760ae8f771385057617d815c81eb3bac07a415d952223520adc12b105504ee2c2889a823b04ac098882a81b30bc406c410b8256207a05dc6750541020e3738820808f306472f402f826204ac40c402b826204ac4164027804e00a6015802f008e07a4117802b008e00a401781e91f0214647bf83710176020c5b78f27091a1b1a04bc0971be5020e0f480ad07be020c1f140bb8056) (ReplayFast.packedGroup 6 0xf8c1fd851301ce3a7c7a085b9030e02c461c43e3869e1a740f4834d0a3a3a7c38c830d8c363d020b2cfb5061a07a41a781650d2e199474f871916ea1c441f144338cca1984050826912fa05d21cfc4fd073d0c3634e830c81cf10cc09080e702d111be0c58bce861b08b423788cf1e82077c1a786970126199433081651d7a055c137852108ba3a7c0ba830d15bd11be0f4834d0c3511766b58ddb03623ed466644559e222ee4650444181622f6a206c6db11fe0254468440783da2caa1fdc3fb0dfd100661a80b117410bfe4f689c705fe23da00dc217189a02e408c400d8036003404643e7836a322a1edcb0707b50a8626484d105410c3e1878110865f09cc1974011828a00421f0c2a50989014e0a1805287bb00ec1ea808c81f31a1c07c43c181121dc2150c4bb08fe19aa14fc131111d05e63148ba0817702ec14f817905410e5e01f8397035a06d45a24397966a06bc5b5437b82e62efa0bcc17910fd0b361668be486e3016401141f58a2607d21b3c17f18610d6e5fd81b5179d018e0318706868b11e41a28ca3037a35b21a2c1b1036a333a185c30b15962b8c0dd8ad286170c2c0db81bd16890c2e5b581b9166904fe5588af9027e2d9a17dc2fb1b7d0c1e06b80d500450c067858397060210640bf8193191d0c0620c8f0b174605f45ce42f986020c1c17c8ba0860f06e40dd8ba486032fac5d781b718110bee0de8cb885f306f45f142e5836e33c2166c1b717510aae0db8cee853334ec675817118290a4e128826c80a701dc0298022850b2a1c542849085072cf443c42798d32287a11dc6591131081e25480808407129445841fd850a0a0c10341d38a1a144c10340998132070a0ccc4090689056e155813b88260ffc50b412d974e02c461d40cd83c6078430d40c790e604dc44440c5873208ec0cb8848814f02040948006814319641c8405f8abe069a02ecbd5071e3bd44dc40458baa175c2fa402183f62dc2003c8a9004221f40ad802110fa1e3c07e800710de011404083211dce031424a860f0646214c25c8659114e1a0c02e84af1116017c44d83e10e6a0be202fc2931cbd0176003886f0cb23b9c01c84a50335001e02280811dce00e40038e79008d001e162802110fa1e3c3c8878d008a020477384af092a00e4044888b03060b9c11281c3029609e46a58be30332065c02e806500be214c04c81fd0406031c06689cb000e36c2022c30b00430bec09680a700420d6c050402190de1e3c34b8045139a180412782c10ae215dc16684550a1e024c42080210a260a6418c815510a608cc0e940a78f1e029c34b8306814f0bec253833106b60b92050c86f06ce03143a583010ee61b8c053878f1dce022c17e808901aa070c04c802306c6023c050813b0ed90d9e1b382fa825b1004415812d05f50d9e38a80a6865f100c21786a6861704dc43e42fb8b8e020215cc1fb1bc50206404808111420a4476642b783163612148c4951dcd020615c8657091e122c174830b14e20bec3878081056e27dc2018a6708ba294c24b8a730ca6182c08880d1007239e4767831d05220f9c2bd84370cf615e43b787230cdd0ae617d80810cd20ae401c8265114207440cd8ecc86172024387808105f60c1e4e6824f058211b422d8a7c85f70204529870f066219f434b8708859f097417142cd8c06180407ac47f0cd10206166870f10120adc4fb8ecf011629cc04482fd096e03d422f83630102168452e8197042e16146ab42cd8572035c119870f101203d476742b99dce3b3a15bc70f08023b3a148c9a714ba16842c28a5d050231ca147c12d1685041e0838022843300fc10c81ad03562b4a10ccb3503622b2a00fc10301fe007a0bac039021e1b4473841658d2e3e52072c2cf051e3aba06dc83500ca219a065cddd0c463832055c0ab01ca3702055c1ad0376364a049c09304be1362049c09309b2035c132838f09fa2734721866f0cda1a6c34e80db069a0e3c260800509ee13f4055805b01963d0475e818d003206b41fb81911b25032e5e0836302ca05d45ba82170033006406581b513661b7c6cf40cb9ab235243118d5281570e3c260800509ee13f425f814101962f041b181650156135400581c2815705d45ba80ab07ee0a445f140ab8032309c6168bfb043202aa065c00517aa0cbc7a080cb02ea05a414acef50c7d0a461fb8271836a2f2a065c77509aa39a403882090c7e032c2cd40db89b2099406b838f09fa390c26080050cde1a7434d89cd09ee12fc12c809302820d4424a82711d7a3b0456b80db05221dd426a8e6900e2083c31f8aa10b35036e56b8f4101b6103414a81b5056e357c0c98d5c856f0b1c78881931ad10a5605883e281b7036c2ae82b885230dec0da8bd3058e2f3206dcad7036a036c1638d5f02fe342a06dc0db02fe343a138c35506a21a6c11940db9c4636140da8df48127135c26c80d704ca0e3c27e866d08de136413280d7071e13f4336866f0d3a1a6c33e89cd09ee135c12c80db01a20aec38a8bd50662024c1a68319086e09c477a8291052a35546ce8daf00321a941658870852b088c10c88ac84e33bd4198827105230b94148873d1d9629c2148c8fb0252294a138c56904e2255445b8129107509c61118749031a06d46ab85a91aa503960da8d5281270ed41c784f709fa0aec38a8bd502820cc41a882950522))) (q (ReplayFast.packedGroup 6 0x217430680e105d208840bc80b101f61b1439786ef114a1e2419c40978d020bb2036c02505763ed41368ee7012e108c2f5866880af3ed4020c06d00ae010407780a386ee2e82036c06d014603bc2f840a38c5206ac5e8406d98f203bc5d24057836e06c477e404198ee06b463a4025804a0a94036845b018a13f401d847f00820444244817a80830214062802500da0a9422d84fd16a2116402b821d043e043c05184a3050201045b240a3810a0314012806d054a116c27e847f021e2d4422c85591d0200ec02b821d043e124473c80a300822d8a062c057010a087c012829b04320d64330813902ea3b9a02bc08500da00941a682a508b619a423f84fd0dd6015c18d83a480af02140368025069a1bc408880391cf20a9422d866908fe13f430184f10422087c06281350b8e028c75e803500ce015c3118e2e818b0d343758319074902161a8803306a901b634d84b30c7e009437586690caa0f847da826f074a09a401c8af106b20d5403485d5051601b47a08ebd1e16187c312865080db0bc47a040258cca00941ac4041808208f45a081ad163d010601f81ad167d009627c88d90cc619941aa821f02ae01047738111091201b40128579045a18fc73880931656171c4df8031010a3d041338375051612a4496816f02a102167a082670516000a036c041022203fc2448a3d1dce055c3328355043e13e446c86630bda159c2b6863f1ce2101c01d80310b8e009c0518ec10c021e743ac806d0362065c4c8822680db364404283328083055c3328355043e13e446c86630072043c13280410ab215b411e80f1004200fc0d88e7901462b6a020c04104ca00e40ab866506aa087c33184f9004a15e4116863f1ce2066c2e3843b088a105c010803f02ca0eb40d8806d04ba2b645678adf14f61b740628f4105623af20bdc4831ce105be3db8189031610520a8c1cf02a1059621d8447004200fc32681ad036217547da8aca82c325bc17f4115822a199409cc033012e045410c829b04de19840ba4129847a15e433086d081a73af446785211e81025e1a5869b0066086414d811505760b0434e8ebd119e3d041118521196a3c84278813904562b2454180d303a621941e982eb0606217c04b4115806615ba053c549014e112c0948f2507022592048c0911196025447e40978b42058404b84131c11025e2d0841318ca37cc04b811482c316840b0841302ca06c461e8ce703aa045608a8f8882cb31446c1811503b62674206416182c206c42098d8e82c3104c67c4135886e3a02019c69b006504067a0861b05fa39e2076c35b17e503ae5e28bbd036a2ed2052c2911d8100ce019823281470a04723837c809302040e580a280671a741a6804900660294116828101d60ffc209880105f903ae116808101cf04cc00340a5814a2ddc090848d0e9d00ce34e80331e81028e234808108162552019c0930092039c116834f0066233c05180eb01d9028e1ef80a281db02e462e8c4102de3122075c5ad01d603b40808c9b02f62ec426a80b9188504060f281f101721102076c1b3037a05bc69a81e51a1903ae1a280eb03ca06f46ef40eb868a079466840a389aa1092050c04d1cd101be1c580a307c900ce1168033058a00cc15384f10092039c116834d069e2a8434b86650cc215c409c8a8300de3af428880a101d6055c13780d516b2035c227837302c20ebc224810106d103ae08183d307aa10f41d740a180160eac7a1820f130a28f474980ed02ae3b4479180b9155900ce116804901ce0d341a7869715a2233c75e85211e16002c03880a10cca15dc2b88033020608ec1ea843b088a0eb2019c665130a0c24134826f006610cc1248160814304d41bc82b1130a1172024c165060201247da80eb01ce08b41a6834f0d2e1a7433280a1054a10a475e8f41119e3b04290845d1e360e140b78ce9059232a20b2c04901d608b41a681e3019a1a5c34e86611d7a05947a086b10a4209dc51e430180923ed41a780390cca09ba075c04909e2090407542c58d2e2b22075c2c5045a01241a6834f0d2e199409c8ac90a1e0224045815701d610cc13742c580920a9c116869d09e214742b380e7042219f4066855b01262a6434b86650cc20db409c83b514561ac41e98511020628f4749843d051a3d044678ebd075e218c07681570e3a3b440b78afe854f1a5c5b6427796fe2e040ba404981261a5c1f181e30b8e0d3430d80491e8105f65a3849082b31124222841d06e1016621f844300b10126073834f09ea0d3c0248ccb037a37a2024c0e7009206f40b78d3e80930d3c1a681bf045a039c1f181e503c6171c18680490116056400283c702ca186c0be8ce9187e340475e8071022a0ac45508829104e15f417641598c363af403482b1054e26b4761404986de0c0420c83c7000a01245d180b1186d01261628331192a05ec5d38bb11726045413b850b0092056423e8310861b0f8c073822d069a0d3c1868b3306020f1c1bc8004861b171c1f1834d03c60c320bec17d031232642d48c9a88832b9432781bd030d10961a2836f08320c14212817b036a32621f1c59f07c606d40de8ca687c736340d88cf682cb186c46740e7812605940f481df01ce0f8c0c380b11d3e0c121f1c1df03d206c40de8c531d3e1102182cb9f036a2eba0c3c30515c9039e1a781df02ca0d1434e81e9069a) (q (ReplayFast.packedGroup 6 0x3060c5837a815f06f40d880710a7e014405740bb8c8a242c23540518e260f5402840af8bb607940f78d99066e361a050c1bd0bae176405d80711d3e11d405781731a4e2c0c31980a0815f01c46f58b870c66014405783a6817706f405d81df03b2062c0b98bc4817706f40d8814907f6062c5ed404d8d3e002c0a4815700ae02d403185d70bb2013431985d90016055c0df85a700e23a7c1c6805109aa02bc09f83a6816b0ae42ec852b1d3e1c62031c1fb0b4e00840318071071a14fc19d81bf09aa3a7c3b58c6e80c7052431b8c0d00aa1c32026c29703be16e40c583fa80171a7c00585d90baa26f2005c00b00ae013407d82e70c021a4c3758137126501361208cdb00c607ec30e81bf0b4e331c66d8cdd19ca18e42e885d719c6338466f84e10a0e153c10985290e62107c38d858907b230e40f481ed1922335c17a81528017015c11682410176002c06b8693009a175405a8017028601a400180c11c6208dc2fc82e703321f8205ac1570016013411686930baa035c05a8443046e39e41bf40b5816a111c25e80cd8aae05d205ac0b50c99030623a8cc508a219dc05ac2630c89013634989bc8017015c12080bb0016013406085d70bb202d40f181e9060a0fec078817f07cd02d62ec85d7016a2e4c0c38c3f03be0d9a05ac5d70bb2036c05980cd0c3a06fc2d383d9016a2ebc5d6854f09be141c2c487430e82043439d85270ad60e341c983c51cfa2ea205ac0b501b70f8c0ef8002819b24b468281df036a32b2060ccfd1766030405a8c448183078c0f483ed0baa04b2026c2410cfa0132059c1eb0b9e03aa026c6011c6208dc334826d001a17aa01bc0b319d1002e02b8241017610bc0ab807108ea14fc0668acf001619dc02683ac80172394137807108ea002c11680c10c5e11941d1803706d5033612080cd00e214fc02b8241017610bc0ab8051009b01c429f8475006e01a400b83cf0bb607942c88463097a0132066c0710a7e11d421781570ba218e4319826d028e03041d180370ce6163c0348457009e106c4be851b03290306038853f00a102ee0ab81fb198e336c5698ce50bae17643198641014233745d280f703be07a405a84408167324c0bf8ba680c708b449f83fd081e12d449d88bf126d015e14e800e803b19dc25e851b08d5003e1168057003a003c0a081450cb602ec762834480af196c02b405d9206147a02bc0c10bae02cc06085cd0bae0174031822d001a3ed43ce856d000a003401c8343096639e41e183a50cc6061402b803e8183017403181510b4e03045ea80cd0c7e396c5888241097e137473281690ba21c4c1d880ed01b60b9c6b38ddf1bb634846ec87610485033613d8e4281830d140f080c1019a0584082405d82a208b402e40c19bae37940de8cc880c70544116806300bb1b642ba805d068a07840f1807b08ca048404584b680c705440ae86d9018215cc2ea85d7094a08b438980fd00c60ec409182af079e1adc21f83870962198c3334063826a018c0cc81ff17fd03063898163018219bc481827b0a5e0d12060c22d0ba217641d8813500c6030407681e116f5058e5ea803d0e8e0d120aec151045a05840ae832902c63094232416380e2018c5fa416182c2040c721827b061e0d120b0c5d70165017601d805c82a308b432d80ba81f708b407d4139820204d60388063000104b66818c9d02fe2eca080c2b3171103ee30c893e81d7126c2e681e507f603ec0c5817301d503ee07880fb02fe0c145d240fb991606d407bc68d031605cc5de40f1993233fc0bf8bae81bb130c1ab40db81ba036a070c55f0aaa15ba06ec6d5125d0316025802281671aac3758103147a0c3c16740918d321b0413c406781660e7c03340739cbe1192033c06704b202ca033c06704ca121c336406780ce09ec1354067891204ba02bc489090e121401081b115ce015c1468a9f07b210e417b405795d62bb4248402585a204642df8f2080371c4c012801b069e3ed4033805708761224722830f0222009c01f8039036239e453d80b1153d019e0ab801a80af006c012834f0966009402b81750cb20954331801b069200e404683c11cf21d1c53a8495001a18fc389834f1f6a01cc2e6822d078617fc15d8af502c63b0475e8101000602440338abf0a4a0582048c4a903422cc430f809118e101ce127802500360d2453a8495006a009400d834f00721d1c7da8067004a006c1a48a75092a034a02bc0570b8e009400d834f1dee116c06281110c7e29d4230803d147a01ca062c63d171501ce38983b1004a006c389834f004e116c358863f1f6a0df40398d91036233f2039c07300060aec0b440578c7e29d4012801b0222118401e834f147a1ac41a48ee70e263ed411685d508f612cc01383b105760b040b18f411d7a000c02b84a9157e019c147896f057d015e07b84ed025a06c464080ef17a5006e3898057021e006c18780250696015c7da811514ea1252039c24f02d5006e02b802504aa0aec7da8357043e171c01380a3007218fc73c80731e820d8c05e801b03621002039c0a3018a01cc7c682010412162c36e817701ba0c9a062c0a31e4206440c58400814705e40db80a280af015c04bca3d0d6101b657581b71699015e389800d00da17b40128fb505820aec02b829d0cca3b9c304842309660ed416883571d7a3d0476080971052) (ReplayFast.packedGroup 6 0x14c1db4075828e09b2036c2870516099a02dc2d10d621bac0078a3c804301b4010401d803a016c26a8c0880b701d46d780b50066171c269401d803a02dc6d7401d80b6302400e80b480b7016c63480b118110076019823109a5003e27c801d001e02ee0338578801f198c33282650ae212cc04b800506820374007832308c9025e14d821902e9007627c8265003a02ec01c80cd012e198c0c240cd89f2099400e80bb02260a6c0668265053613e400e80bb08b2179401c8184822700e403d8ec48177106c10c81450ab6116200ec665096619940fa82630c0202ec132801d0bbe06042ca862d0d4500763328575007209943b186650a6a07d413186010aea02ec13281ff0c5a00744ed410d800e112c23883b2820b2bac0d88b7080cf15c42ab8067020a00ec2508e5f087639c2084c10f04e9041608285550ab2019c21085710ada12bc47a41058ae2006c2ad80b50231019e03385590ae2006c2aa8e8b0ab615b42608241050208e408c4067820a00ec2b885570036049c03384891ce1019e033823c820b15c42b685570036041433e82b50cd1041608285710ada155c2ac84c10036156c093837d02020e0c094828d036200fa082c5710ada155c2ac84c10036049c064837d09a213240fd8e0b16c6199411e88c316ae09b407e826f04a2151415e80a71c09040667e8e0b0362364207dc01f079103c601c808c81b7007c33740c5809a02fc1f1409782820742043c2c1016901ce01880770189013e6438c85037a31da01bc143009e00dc3d9404f809e304470e83991c41013e0278c0f0736387a027c3950855012e027801f1dce012a027c01f016a013a02ac08702f9013e018807b021e2ccc0a2801f009e015409380db061601cc04b81f7077a070c05084650db20386257831f0262018a06dc265003e013c02a810f01b612bc03840db828a007c06d844908ce073206dc07b012e122c336409785aa05f202ac10f16660f4c358834105a60b5c5c7805480e70cac185873e80ab10f4039404f806201ec0a2816d003e012e03884af08c9007e01980970096038403d80311666015400f832b0616069439f80db00d2230c02740db8066025c070804b00aa0c2c599832b003e06941a584c30ac2036a070c03301c2012c02a801f012e01ec07880af063a0a42078c3db0cba3bca070c04b00f6014434e8f41012e015401982f90d2e1a74078869b01c2233a078c04b00aa03c41a5807b003e14b40d340e1844603841e3813d031632f42d48cbe81e300cc04b805500960d4426185610ac600cc185832b003e036e5ab826680ab015412f80df00950156019835100963ec4261404b809600cc02a835101f6025c1b1803301b6085c07840db8066085c08280bf0201012e07d8183012e00cc2b78fa701f603f401d80af0096070c08d80890886114c1d683470085012e0c7804b01b63b9a082cd51036a36aa07dc03300aa1a7404b869701f504061388be281d706ec0da8c7a818303ac06040fb9d7a00662b782411cb6140400c40558066025c2b7803b015e0904281825f01f6118402a863e81f700cc04b812f0add03de0d68bda81e326ec05f8bea8197320c0d68c868033006407583f7084e032a060c9b301823712075c9b3037606b46cb40c1836a356204bc0c10d3603f4252801b012e00cc2bb81291f6a0862060c0971f6a045204bc0970d62087c060803306a2043c5aa40df8482130451e800481b7022418340c19f6a007e01980c101b6007c06f825706a1037e019807b0182179c16981a9029607e41ed898901bd007e01980c101b61994185832b00f6179c045873f04ba044400f8f9303e5036e060811504ba3b9a060c1470066030400d80db0536045410c80fd0da20bf42f4834b01e1036e060855b00661ac412680db01d503c618b831b16b103ae1a882d302aa2d62060c0c10066036c2b740df801a094206dc255147a044400284d1003d0306019856f06ba00cc2b783db000a13447c98b588103056c09d8080817715d400d405f851221ea008c1090646092c00882e0809f012c027820500be083205ac22f001608e2059c5a716f20fc2057c141028a15ba01bc0c1006d02860ce82fb037606dc67b4063879628642088a0280af3b9c232405595aa0f5a028c659168d011602281fe801708b436c8465064a002a026c5b9060a06f40d88bda801f097408782de8017002c007822d1cca1a4c161404587e610240898a5f0d06298200ec409080a066452186831489002e005822d0586003a005c05702ae002c34f80af0166013400e8063008a01442ea853f00e20152028c1bd0362052402885cd03d60fec0b98d1280a306c4116805103d208fc74f83e9198a04e2028c0ed00a2176a022c22d028a07940f181df137a17542ad84bd008a04d408080df1d41011623a80ba803b052405a81b1014207940ef801d0bb616f420c401d828a17542ad801d008902860a483450baa0144237845c809b02cc005815700ae028402640b3815e1a7c07d40af8d3e02bc09b8131107d02be005814902ae015c02681bd014202bc05980db0bb601540f081df05320cdc0e34055837a06c40a4834508c62f6c02a81711a25036e0d885d501b603ac19b80ed03ce0adc5e940ed81da34440b88bd881db062c0b98bb481d736540c58bdc81b707840ef83350183030469c81711825)))) (q (q (ReplayFast.packedGroup 6 0x390c00280c080bf01e409280708037006c02f404580360112031c01b00c5029e00d80b28123006c04840a580360cba051c01b0dd9020e00d8082813b006c0ff40938036138a047c01b0b19021e00d832c810b006c3f440818036285a03cc01b10fd01ce00d86a680e3006c477406d803623b2034c01b144d018600d8a2880b7006c02d848f091a122436c820308c9016e5ea805b07aa015c2b7807b00a1016e00d83d500b62f5405a830a80b70f4424880598036049a026c04d076200e202bc01b0169011e2ee86650bbd00e601c829f008d00e602b8039008e016c038804700b2020406c82a310b60c9407480f9109101660348059010201b202dc13110cd015e034806100b100e600d804700b602040038687147a00e432c80790642004442d80c70436212402b857f0ece390c3b9856700e61d341ce8882810304c402340798346011a038c0470256070202dc0470db2016a037c389086101b636c800680af011c02b81a280d304dc0234057808e015c02d8061808e12e40e24057808e015c098878080af011c02d829105d209cc0238ee701a2182c2f68a7f0262221c02b8e910d960e8202bc047055a20e2023c01b008e01640998872808f006c02388e7024a21ca023c4b900361b6450387dd05220ba47738039141203540308a0b00d22804023808f099a045c02b40698036282c3058a070fba037404482350452262c0e1845f0afe3acc047805700c616843b984350e8a36c437181b503b9018600d86d90166281a02dc13700b3006c50281311111015e00d88850262280a029c01b0585013608c8f210736028c054400f80da0a2c143800e806b00142b740338036059a014c01b07e219f401489bd1c6215dc045838f0a5e000a014c439005200cc34280e68067006c0eb4029803600cc1f887e90cfa26f4201846d079e1c4c01483b08067006c01983f10cfa26f4300842d08b619a423f86e9039213f4301872d010e01c401a849b06be3c8201ac27d176d00ce00d867d07e21bac48185fd017500a6279863d0a6e03d2013c01b08c9008e01380f3007d003e0078268803f016c00e401b803e008c2978a970035008e0118093003615bc1a482db0065006e00d89030065006e00d80930006087c042401d805200d400e8ce4806b00d45a74029805200d46e34049831a009c0558193007d00760dc801c806700cc3588048802f39a426a80170385012601980238046006a01bc037003a31fc0d78c84807f00fc07b8bea807f06d40dd8bca806f03ac0654033803e16040198935006e008c08880330cde035c132863f1cf239a422080b1009900de019852e804f009c0da81ad1b4900d60dd844c804f35240dd8d6c804b315c0da8c4c8047024c001c0030046007c1ac80270aea08cc01385750046007c001835900ae0214012808b03a20c6418e81f3074a043c33186010da200d401f40278046007c0018403004a03344e683ed091603141a2808b011201a459c801703863af431283a907f500962e380228007008c2e380610046007c02c800305a2046401282068007018402c806f00460b0400f842301160d2411981111526095433783d501020a4457e8b7700a6047c26a802715ea000c01b83f5058e0b2404e8ca101da0122030c06f004615d454980da80b3008c00f84f300de0b0415d808b011208ac1dc85f30a9a2194549866f07aa0164148836303861abc168820101ca053c0b54059803e13cc160854304560e1c2a685f30772108c0e881111526124c12a8669090e17841d78059015a007c01388cf1d823d04111807906920274080800100c20cca037c0230582007c24780fd1dda171c03782d1023212a44678ebd0cfe238a037c023003e24d42e386f104ae123c77680fd09120b04211808b03a20d2404083b917161784037408181a63d0476080811e220cec00b8143194239a45dc4081814a034c788833b194206c46af406f80460b0400f8423126a03f42478eed0de2095c2e3808b046603fc044857117e20aa40af848d08c201bc0408349004e2bd428680a702020004199806102d5029e76088cf013b027416382cb1b1216cc6c5409d994206c46b285b31ac502061a482c1003e01c45b6802700060fd405384551e81000e080800302d5015e01986eb0cb2040c05b40238046180408a811b0112022c25c80810cc2015c1378239012d015e043809700ad020625c809d010e1bb416881190052119419f84a901021fa422f409d8c0219a471883a5090202d43768079823202fc0bc40238046046c353802302360fc405a82d08047008c25940758caa198c14940739dce0f4c0844023823601d4011823501c20462011c1150cc20f4c13a811500461984332811b03a212240ba826f04da08e40fe82c28047046c03a81150ae2166c28a850d099e19840e883d307aa03240398023016a0862011c1d1022a0f4c33080c9023615c42cd8517099e01e40458023095e397c038805880e71d5c0398097013a3c8203ac1150cc215c408d81d1077a0f3403a823508ee167404b8f21099e0e2408283d5019201cc04ec041021901d61de81150cc2199408d81d101922a6c7248757012e01d4045809c823715d408ac0b50add044e23a85370d7904161de8ae0807f041401f40dd8112022c04c40cd8ade00cc33540b787220b8c18a831304ba26fa029ceeb0286) (q (ReplayFast.packedGroup 5 0xf74361805107a61bac0818011153a067c02c825b06ca006c043802a800f3ed44de801f0066015c33783ef04ca098405380370046001a00fc057003e00bc022c66b0cde195c32c85ed00e200d2017c04500ae007c057803b005e18fc230808d00fa2c441cb80590922197c72d86930092097c7424049803201245ba402f808a015c00f802f008f19b42f680708053016c0144045803e010e02b8008804b02c4012402f89162f5475b401f80ae3ed436c801f0ba6015c57a824700020d04026402b8a261434059401f800a007a00dc05706823ed4000c3b1007200cc000801b00560e545f481b7175900ae1728db880030ec401c8033000200ac1cd82ab016900ae166803280030e4c1cc80008053010c13f82ee803733d40db8dbc802b001c08e812500d9004e015805e801701ec00586b0801f03f44bb819a801b05040a28002800b0014014867d1cca26f411b8601001e29d431f800d0482009c24f866908e601d422180d700260c1a007c67d1c620016014867d000a1aac32c809d0dd6053448185ed09f2159c2b68aa705520244490803900b21c5c29a83870eba0eb4018843b0309002e0788a3c800b003c02780470036012c040867d0052023c732808505420aa403480610c160014044809d008a00bc049800b0029003e02780470036012c040867d0052023c732808505420aa4265806900c2182c0d38055013a011431f800d011a00bc183803b0126002c122800f00a61e7202ac67d0052399402a404f808e006c025867d0052399404282a100ee069c02780558482000a027c63f00fe124a025c0270cfa00a40238e650036021415082a90712164c10a809b01fa18fc249401b8036011e0fd82e7015100be1dd858519a60254736401b8266006a00ac1f51df5003e2b78209001e082a004c30b0ade01ec02c8009002a01642b7807b06161cfc1df86010bf6181c02e8051005e0be40198009015e040c0cf86b700e6091405b8047015e127403c80a0805f0024185856f00f602bc02c80310e7e00bc0818027096e0c8c008809f092a0b64067402f8ade0024185807b00b2005602a80fd004d002602784af007202bc02c856f00f60c2c39f80150012026402e804b05f20194017404f8ade01ec05783071dce129c0888a3d08c2022c018803305f202f402780ef077e0174300867d01060b9c08540b7958a06ec56281b719e502d66db83991b7900ce02b8032816705641a940a981520fac4fc40a98d061a3c4fd4013802601dc0544033816602d2017c02f006502d66d580bf17c502ce06180bd180902b66d483611b7502a6071810680f30e5401c407180763ed41c784c10c0e) (ReplayFast.packedGroup 4 0xc431f84610222023402b80970cc20b4400284ad00d5000602b801f000e0034250801b0d2a00743308001017613c4007800b012e3c840208015095e112a005c01d0016000600d801d0cca198400686950942001c00f803300ae000c1ea83d306821ac4000897b004200e4263806f11860424011841100c60fe411282f314b5008e59f81b715b50086257800c803b001c021401b89660036003801f00ae001400682d10a5e0074010833d0cb219a427c85e301750036003801f00ae006c32c802300ce00941e2800d000615dc1ea83d3068206fc000802b00b2126409485130a1a028c565828505062cfc57984ef169100ae081801a804b02ec27884fb004a00041a04025817613ec278804c8047006c0038057061615bc19582dd000e015c2b7832b0616006c32c801f0df203ec08186b70001006e00380570036195c33080348037001c00f805700121ac400d800309e202ea00dc00700ae1ac414d8003043239c401e804c800f007c0198057000e2c440c7801b007e02f4012401b89fa02ea003cfb504f6004402b8033007e02f4336801b00723bd40038141003e140c23f8113095e01ca00dc01f071a006c05285ee8037004402b8033007e02b41cc8e5b0155004603d80511f6a19b413280de800f050402b8007007601ec588852f00ba))) (q (ReplayFast.packedGroup 2 0x9841298bd50146097c06080ad006e00b40054007800a01cc0038013000212bc0c1400b9b3a351c0da8d9a800f000c02b8018800b015c02280038002015c001814516661ac41e98005000e230c2338b3f01722aa2003c705168202e455540058002000c59985750145000e0028fb5000500167da8a750002) (q (ReplayFast.packedGroup 1 0x140018695004e00c400b400380ae000c0048011000e39a400040078016001c00180570ade00a414a400b8006015c023856e800f000c02b856f000e) (ReplayFast.packedGroup 0 0x438980890002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21653 : (runProg 6 (evenMask 217) (s21653,get4 s21653 0) p21653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h76 h78 h84 h90 h94 h104 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s21653 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1193,Z5753,Z1193,Z1193⟩,⟨Z2060,(R Z6848 u94 94),Z2060,Z2060⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7779 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5020 u76 76) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,Z5978,Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z7219,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3270⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5298,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1585,Z6384,Z1585,Z1585⟩,⟨(R u113 Z2557 113),Z7480,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨Z1000,Z5536,Z1000,Z1000⟩,⟨Z1784,(R Z6656 u104 104),Z1784,Z1784⟩,⟨Z2797,(R Z7604 u94 94),Z2797,Z2797⟩,(R Z4086 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4927 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5776,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2175,(R Z6871 u104 104),Z2175,Z2175⟩,⟨Z3065,(R Z7803 u104 104),Z3065,Z3065⟩⟩,⟨⟨Z344,(R Z5047 u76 76),Z344,Z344⟩,⟨Z1419,Z6112,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7412,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3308⟩,⟨⟨(R Z775 u80 80),(R Z5352 u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1610,Z6430,Z1610,Z1610⟩,⟨Z2646,(R Z7522 u94 94),Z2646,Z2646⟩,Z3759⟩,⟨⟨(R Z1089 u86 86),(R Z5571 u127 127),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1863,Z6781,Z1863,Z1863⟩,⟨(R Z2837 u127 127),(R Z7646 u104 104),(R Z2837 u127 127),(R Z2837 u127 127)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4948 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1278 u26 26),Z5807,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2229 107),Z7078,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3097⟩,⟨⟨(R u8 Z372 8),(R (R Z5207 u84 84) u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1452 90),Z6182,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u113 Z2507 113),Z7433,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5378 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1642 16),(R Z6472 u104 104),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2675,Z7557,Z2675,Z2675⟩,Z3820⟩,⟨⟨Z1149,Z5669,Z1149,Z1149⟩,⟨(R u109 Z1925 109),(R Z6800 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2858,Z7678,Z2858,Z2858⟩,Z4496⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4999 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u90 Z1348 90),(R Z5846 u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2247 43),(R Z7137 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u43 Z531 43),Z5263,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1516 u94 94),Z6332,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2524 49),(R Z7458 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3522⟩,⟨⟨Z982,(R Z5405 u84 84),Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6576 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2725 113),Z7584,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3861⟩,⟨⟨Z1176,Z5714,Z1176,Z1176⟩,⟨Z2021,Z6819,Z2021,Z2021⟩,⟨(R u49 Z2898 49),(R Z7739 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1197,Z5758,Z1197,Z1197⟩,⟨(R u8 Z2064 8),(R Z6852 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7784 u94 94) u104 104),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z5024 u76 76),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1394,Z5992,Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R Z7264 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3274⟩,⟨⟨(R u109 Z660 109),Z5307,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1589,Z6402,Z1589,Z1589⟩,⟨(R u49 Z2579 49),Z7489,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨Z1004,(R Z5541 u127 127),Z1004,Z1004⟩,⟨(R u107 Z1827 107),Z6680,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2810,Z7609,Z2810,Z2810⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4932 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5782 u127 127),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2201,Z6875,Z2201,Z2201⟩,⟨Z3075,Z7826,Z3075,Z3075⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z5053 u76 76) u127 127),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1423,Z6122,Z1423,Z1423⟩,⟨(R u16 Z2455 16),Z7418,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3317⟩,⟨⟨(R u16 Z784 16),(R Z5360 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1621 u127 127),Z6438,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2650,Z7529,Z2650,Z2650⟩,Z3763⟩,⟨⟨Z1094,Z5578,Z1094,Z1094⟩,⟨Z1879,Z6786,Z1879,Z1879⟩,⟨Z2841,(R Z7653 u94 94),Z2841,Z2841⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4970 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1284 90),Z5819,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2234 107),Z7091,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3101⟩,⟨⟨(R u1 Z414 1),Z5228,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,Z6300,Z1468,Z1468⟩,⟨(R u113 Z2511 113),Z7445,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨Z883,(R Z5383 u84 84),Z883,Z883⟩,⟨Z1656,Z6482,Z1656,Z1656⟩,⟨(R Z2679 u84 84),Z7568,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3826⟩,⟨⟨Z1158,Z5681,Z1158,Z1158⟩,⟨(R Z1965 u6 6),Z6805,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2866,Z7692,Z2866,Z2866⟩,Z4518⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5004 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5854,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2252 43),(R Z7141 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z557 107),Z5270,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,Z6340,Z1572,Z1572⟩,⟨(R u49 Z2529 49),Z7463,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩,⟨⟨(R Z986 u84 84),(R Z5412 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,(R Z6584 u94 94),Z1755,Z1755⟩,⟨(R u22 Z2750 22),Z7589,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3875⟩,⟨⟨Z1180,Z5721,Z1180,Z1180⟩,⟨(R Z2047 u104 104),Z6824,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u113 Z2937 113),(R Z7755 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,Z5764,Z1201,Z1201⟩,⟨(R u8 Z2068 8),(R Z6857 u104 104),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u107 Z3028 107),(R Z7790 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u8 Z308 8),(R Z5030 u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1407,(R Z6005 u104 104),Z1407,Z1407⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7402 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3284⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z5330 u84 84),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1593,Z6412,Z1593,Z1593⟩,⟨(R u113 Z2604 113),Z7496,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3683⟩,⟨⟨Z1008,(R Z5550 u127 127),Z1008,Z1008⟩,⟨Z1843,Z6708,Z1843,Z1843⟩,⟨Z2817,(R Z7622 u104 104),Z2817,Z2817⟩,(R Z4107 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4938 u76 76) u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1249 u84 84) u86 86),Z5789,(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨(R Z2206 u110 110),Z7068,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3080⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5197 u84 84),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1433,(R Z6134 u94 94),Z1433,Z1433⟩,⟨(R (R Z2484 u80 80) u110 110),Z7424,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3324⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5367 u84 84),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1625,Z6448,Z1625,Z1625⟩,⟨Z2654,(R Z7534 u94 94),Z2654,Z2654⟩,Z3793⟩,⟨⟨(R u22 Z1100 22),(R Z5585 u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1886 u104 104),Z6790,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2846,(R Z7657 u94 94),Z2846,Z2846⟩,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4974 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R Z5827 u127 127),Z1306,Z1306⟩,⟨(R u107 Z2238 107),(R Z7101 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3105⟩,⟨⟨Z459,(R Z5234 u127 127),Z459,Z459⟩,⟨Z1492,Z6312,Z1492,Z1492⟩,⟨(R u113 Z2515 113),Z7450,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨Z957,(R (R Z5389 u84 84) u127 127),Z957,Z957⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z6500 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2688 49),(R Z7572 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3842⟩,⟨⟨Z1162,Z5694,Z1162,Z1162⟩,⟨(R u70 Z1976 70),(R Z6809 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2875,Z7707,Z2875,Z2875⟩,Z4528⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5009 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1360,Z5863,Z1360,Z1360⟩,⟨(R u107 Z2273 107),Z7150,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3220⟩,⟨⟨(R u16 Z577 16),(R Z5276 u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1576,Z6352,Z1576,Z1576⟩,⟨(R u113 Z2549 113),Z7469,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3582⟩,⟨⟨Z992,Z5522,Z992,Z992⟩,⟨Z1771,(R Z6598 u94 94),Z1771,Z1771⟩,⟨(R u126 Z2768 126),Z7596,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3883⟩,⟨⟨Z1184,Z5727,Z1184,Z1184⟩,⟨Z2052,Z6834,Z2052,Z2052⟩,⟨(R Z2970 u26 26),Z7765,(R Z2970 u26 26),(R Z2970 u26 26)⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4921 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1205 22),Z5770,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6863 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7795 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z340,(R Z5037 u76 76),Z340,Z340⟩,⟨Z1411,Z6012,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7407,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 Z3304 126)⟩,⟨⟨Z767,(R Z5335 u84 84),Z767,Z767⟩,⟨Z1603,Z6420,Z1603,Z1603⟩,⟨(R u113 Z2617 113),(R Z7503 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩,⟨⟨(R u22 Z1050 22),Z5561,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1853,Z6751,Z1853,Z1853⟩,⟨Z2832,Z7629,Z2832,Z2832⟩,(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4943 u76 76) u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z5795 u127 127),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u43 Z2225 43),(R Z7073 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3091⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5201 u84 84),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1439 u26 26),Z6152,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u49 Z2496 49),(R Z7428 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5374 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1637 16),Z6464,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2665,Z7541,Z2665,Z2665⟩,Z3799⟩,⟨⟨(R u22 Z1108 22),(R Z5662 u127 127),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1890,Z6795,Z1890,Z1890⟩,⟨Z2852,Z7668,Z2852,Z2852⟩,(R (R Z4310 u84 84) u127 127)⟩⟩,⟨⟨⟨Z139,(R Z4992 u76 76),Z139,Z139⟩,⟨(R u90 Z1341 90),(R Z5834 u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2243 43),Z7125,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u78 Z503 78),Z5254,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1510,Z6322,Z1510,Z1510⟩,⟨(R u113 Z2520 113),(R Z7454 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩,⟨⟨Z962,(R (R Z5396 u84 84) u127 127),Z962,Z962⟩,⟨(R (R Z1677 u80 80) u94 94),Z6552,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2713 113),Z7576,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩,⟨⟨Z1167,Z5702,Z1167,Z1167⟩,⟨Z2006,Z6813,Z2006,Z2006⟩,⟨Z2884,(R (R Z7735 u94 94) u104 104),Z2884,Z2884⟩,Z4544⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5015 u76 76),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1368,Z5960,Z1368,Z1368⟩,⟨(R u45 Z2300 45),(R Z7193 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3236⟩,⟨⟨Z618,Z5286,Z618,Z618⟩,⟨Z1581,(R Z6366 u94 94),Z1581,Z1581⟩,⟨(R u113 Z2553 113),(R Z7476 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨Z996,Z5529,Z996,Z996⟩,⟨Z1779,Z6616,Z1779,Z1779⟩,⟨(R Z2783 u86 86),(R Z7600 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(R (R Z4060 u76 76) u84 84)⟩,⟨⟨Z1189,Z5744,Z1189,Z1189⟩,⟨(R u8 Z2056 8),Z6843,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u126 Z2978 126),(R Z7773 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4626⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1194,Z5754,Z1194,Z1194⟩,⟨Z2061,(R Z6849 u94 94),Z2061,Z2061⟩,⟨(R u90 Z2987 90),(R Z7781 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5021 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,Z5980,Z1387,Z1387⟩,⟨(R u109 Z2321 109),Z7223,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3271⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5303,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1586,Z6386,Z1586,Z1586⟩,⟨(R u113 Z2558 113),Z7482,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨Z1001,Z5537,Z1001,Z1001⟩,⟨(R u43 Z1789 43),(R Z6660 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2806,(R Z7606 u104 104),Z2806,Z2806⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4928 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1214 22),(R Z5778 u127 127),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2176,(R Z6872 u104 104),Z2176,Z2176⟩,⟨Z3067,Z7808,Z3067,Z3067⟩⟩,⟨⟨Z345,(R Z5048 u76 76),Z345,Z345⟩,⟨Z1420,Z6116,Z1420,Z1420⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7413,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3309⟩,⟨⟨Z776,(R Z5353 u84 84),Z776,Z776⟩,⟨Z1612,Z6432,Z1612,Z1612⟩,⟨Z2647,(R Z7525 u104 104),Z2647,Z2647⟩,Z3760⟩,⟨⟨(R Z1090 u86 86),Z5572,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1867,Z6783,Z1867,Z1867⟩,⟨(R Z2838 u127 127),Z7647,(R Z2838 u127 127),(R Z2838 u127 127)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4949 u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1279 u26 26),Z5808,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2230 107),Z7079,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3098⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5223,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6186,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u113 Z2508 113),(R Z7435 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5379 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1644 16),Z6476,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2676 u84 84),Z7558,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3821⟩,⟨⟨Z1151,(R Z5671 u127 127),Z1151,Z1151⟩,⟨(R u109 Z1931 109),Z6801,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2860,Z7681,Z2860,Z2860⟩,Z4498⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5001 u76 76) u127 127),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1349 90),Z5847,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2248 43),(R Z7138 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u107 Z551 107),Z5265,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1517 u94 94),Z6334,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2525 49),(R Z7459 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540⟩,⟨⟨(R Z983 u84 84),(R Z5408 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1731,(R (R Z6578 u94 94) u104 104),Z1731,Z1731⟩,⟨(R u113 Z2726 113),Z7585,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3863⟩,⟨⟨Z1177,(R Z5716 u127 127),Z1177,Z1177⟩,⟨(R Z2043 u104 104),(R Z6820 u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u49 Z2902 49),(R Z7740 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1198,(R Z5760 u127 127),Z1198,Z1198⟩,⟨(R u8 Z2065 8),(R Z6853 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u43 Z3005 43),(R (R Z7786 u94 94) u104 104),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z5025 u76 76),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1397,(R Z5994 u94 94),Z1397,Z1397⟩,⟨(R u109 Z2325 109),Z7398,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3281⟩,⟨⟨(R u109 Z663 109),(R Z5309 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1590,Z6404,Z1590,Z1590⟩,⟨(R u49 Z2588 49),Z7490,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩,⟨⟨Z1005,Z5542,Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z6688,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2811,Z7611,Z2811,Z2811⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4933 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1221 8),Z5783,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2202 u110 110),Z6877,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3076,(R Z7836 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z5055 u76 76) u127 127),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1430,Z6124,Z1430,Z1430⟩,⟨Z2456,Z7419,Z2456,Z2456⟩,Z3318⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5362 u84 84) u127 127),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1622 u127 127),Z6440,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨Z2651,Z7530,Z2651,Z2651⟩,Z3765⟩,⟨⟨(R u22 Z1096 22),(R Z5580 u127 127),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1883,(R Z6787 u104 104),Z1883,Z1883⟩,⟨Z2842,(R (R Z7654 u94 94) u104 104),Z2842,Z2842⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4971 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1286 90),Z5823,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2235 107),Z7092,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3102⟩,⟨⟨(R u65 Z434 65),Z5230,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,Z6302,Z1471,Z1471⟩,⟨(R u113 Z2512 113),(R Z7447 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨(R Z907 u26 26),(R Z5385 u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1658,Z6486,Z1658,Z1658⟩,⟨(R Z2680 u84 84),(R Z7569 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3828⟩,⟨⟨Z1159,Z5683,Z1159,Z1159⟩,⟨(R Z1967 u6 6),Z6806,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2867,(R Z7700 u94 94),Z2867,Z2867⟩,Z4520⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5006 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5856 u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2269 107),(R Z7142 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z558 107),Z5272,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,Z6346,Z1573,Z1573⟩,⟨(R u49 Z2530 49),Z7464,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩,⟨⟨Z988,(R (R Z5414 u84 84) u127 127),Z988,Z988⟩,⟨Z1756,(R Z6586 u94 94),Z1756,Z1756⟩,⟨(R Z2755 u62 62),Z7592,(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3880⟩,⟨⟨Z1181,Z5722,Z1181,Z1181⟩,⟨Z2048,Z6825,Z2048,Z2048⟩,⟨Z2942,Z7759,Z2942,Z2942⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4718 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1202 22),Z5765,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u8 Z2069 8),Z6858,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u107 Z3033 107),(R Z7791 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u8 Z309 8),(R Z5031 u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1408,(R Z6006 u104 104),Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z7403,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3301 126)⟩,⟨⟨Z724,(R Z5331 u84 84),Z724,Z724⟩,⟨Z1599,(R Z6414 u94 94),Z1599,Z1599⟩,⟨(R u113 Z2605 113),Z7497,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩,⟨⟨Z1009,Z5552,Z1009,Z1009⟩,⟨Z1849,Z6733,Z1849,Z1849⟩,⟨Z2819,Z7623,Z2819,Z2819⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4940 u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),Z5791,(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨(R u43 Z2212 43),Z7069,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3085⟩,⟨⟨(R u8 Z359 8),(R Z5198 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1434 u26 26),(R Z6136 u94 94),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R Z7425 u94 94),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3325⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5368 u84 84),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1626,Z6456,Z1626,Z1626⟩,⟨Z2659,(R Z7535 u94 94),Z2659,Z2659⟩,Z3794⟩,⟨⟨(R u22 Z1102 22),Z5653,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1887,Z6792,Z1887,Z1887⟩,⟨Z2848,(R Z7658 u94 94),Z2848,Z2848⟩,(R Z4278 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4975 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1335 90),Z5828,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2239 107),Z7103,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5247,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1503,(R Z6314 u94 94),Z1503,Z1503⟩,⟨(R u113 Z2516 113),Z7451,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩,⟨⟨Z958,(R Z5391 u84 84),Z958,Z958⟩,⟨(R Z1673 u94 94),Z6524,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2694 49),Z7573,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3843⟩,⟨⟨Z1163,Z5698,Z1163,Z1163⟩,⟨(R u70 Z1979 70),Z6810,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2877,Z7708,Z2877,Z2877⟩,Z4534⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5012 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1361,(R Z5865 u127 127),Z1361,Z1361⟩,⟨(R u107 Z2274 107),(R Z7160 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3232⟩,⟨⟨Z579,Z5281,Z579,Z579⟩,⟨Z1578,Z6354,Z1578,Z1578⟩,⟨(R u113 Z2550 113),Z7470,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3585⟩,⟨⟨Z993,Z5526,Z993,Z993⟩,⟨Z1772,(R Z6600 u94 94),Z1772,Z1772⟩,⟨(R u126 Z2771 126),(R Z7597 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3884⟩,⟨⟨Z1185,Z5733,Z1185,Z1185⟩,⟨(R u8 Z2053 8),(R Z6839 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7770 u94 94) u104 104),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩,(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4923 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1209 8),Z5771,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6866,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3047 u127 127),(R Z7796 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z341,(R Z5038 u76 76),Z341,Z341⟩,⟨Z1412,Z6020,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7408,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z772 u80 80),(R Z5336 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1604,Z6422,Z1604,Z1604⟩,⟨Z2626,(R Z7506 u104 104),Z2626,Z2626⟩,Z3735⟩,⟨⟨Z1068,Z5567,Z1068,Z1068⟩,⟨Z1856,(R Z6758 u104 104),Z1856,Z1856⟩,⟨(R Z2834 u127 127),(R Z7634 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z4206⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4944 u76 76) u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1254,Z5797,Z1254,Z1254⟩,⟨(R u107 Z2226 107),Z7074,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3092⟩,⟨⟨(R u8 Z363 8),(R Z5203 u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1440 90),Z6156,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u49 Z2499 49),Z7429,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5375 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1638,Z6466,Z1638,Z1638⟩,⟨Z2666,Z7542,Z2666,Z2666⟩,Z3800⟩,⟨⟨(R u22 Z1110 22),Z5665,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u45 Z1892 45),Z6796,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2853,Z7669,Z2853,Z2853⟩,Z4404⟩⟩,⟨⟨⟨Z141,(R Z4993 u76 76),Z141,Z141⟩,⟨(R u90 Z1342 90),Z5839,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2244 43),(R Z7128 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5257 u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1513 u94 94),(R Z6326 u104 104),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2521 113),(R (R Z7455 u94 94) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩,⟨⟨Z979,(R Z5398 u84 84),Z979,Z979⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6560,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2714 113),Z7577,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3858⟩,⟨⟨Z1168,(R Z5704 u127 127),Z1168,Z1168⟩,⟨Z2017,Z6814,Z2017,Z2017⟩,⟨(R Z2887 u104 104),(R Z7736 u94 94),(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5016 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1369,Z5970,Z1369,Z1369⟩,⟨(R u45 Z2309 45),Z7215,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3237⟩,⟨⟨(R u45 Z634 45),Z5288,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1582,(R Z6368 u94 94),Z1582,Z1582⟩,⟨(R u113 Z2554 113),(R Z7477 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨Z997,(R Z5531 u127 127),Z997,Z997⟩,⟨Z1780,Z6620,Z1780,Z1780⟩,⟨Z2787,(R Z7601 u94 94),Z2787,Z2787⟩,(R Z4068 u76 76)⟩,⟨⟨Z1190,(R Z5746 u127 127),Z1190,Z1190⟩,⟨Z2057,Z6844,Z2057,Z2057⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7775 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4664,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1195,Z5756,Z1195,Z1195⟩,⟨(R u8 Z2062 8),(R (R Z6850 u94 94) u104 104),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u90 Z2988 90),(R (R Z7782 u94 94) u104 104),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5022 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,Z5982,Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R Z7229 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3272⟩,⟨⟨(R u109 Z657 109),Z5304,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1587,Z6392,Z1587,Z1587⟩,⟨Z2575,Z7483,Z2575,Z2575⟩,Z3653⟩,⟨⟨Z1002,Z5538,Z1002,Z1002⟩,⟨(R u107 Z1815 107),(R Z6672 u104 104),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2807,Z7607,Z2807,Z2807⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4929 u76 76),Z35,Z35⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5779,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2177,(R Z6873 u104 104),Z2177,Z2177⟩,⟨Z3070,Z7811,Z3070,Z3070⟩⟩,⟨⟨Z346,(R (R Z5050 u76 76) u127 127),Z346,Z346⟩,⟨Z1421,Z6118,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7414 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3310⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5356 u84 84),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1615,Z6434,Z1615,Z1615⟩,⟨Z2648,Z7526,Z2648,Z2648⟩,Z3761⟩,⟨⟨(R Z1091 u86 86),Z5574,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1873,(R Z6784 u94 94),Z1873,Z1873⟩,⟨(R Z2839 u127 127),Z7648,(R Z2839 u127 127),(R Z2839 u127 127)⟩,Z4224⟩⟩,⟨⟨⟨Z88,(R Z4967 u76 76),Z88,Z88⟩,⟨(R u90 Z1281 90),(R Z5810 u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2232 107),Z7081,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3099⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z5224,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1466,Z6296,Z1466,Z1466⟩,⟨(R u113 Z2509 113),Z7436,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5381 u84 84) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1645 16),Z6478,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R Z2677 u84 84),Z7563,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3823⟩,⟨⟨Z1152,Z5676,Z1152,Z1152⟩,⟨Z1943,Z6802,Z1943,Z1943⟩,⟨Z2864,Z7683,Z2864,Z2864⟩,Z4500⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5002 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1353 90),(R Z5849 u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2249 43),(R (R Z7139 u94 94) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u107 Z554 107),(R Z5267 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1518,Z6336,Z1518,Z1518⟩,⟨(R u49 Z2526 49),(R Z7460 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3553⟩,⟨⟨(R Z984 u84 84),(R Z5409 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1742,(R (R Z6580 u94 94) u104 104),Z1742,Z1742⟩,⟨Z2731,Z7587,Z2731,Z2731⟩,Z3866⟩,⟨⟨Z1178,Z5718,Z1178,Z1178⟩,⟨(R Z2044 u104 104),Z6822,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2924 113),Z7744,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4700,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1199,Z5762,Z1199,Z1199⟩,⟨Z2066,(R Z6855 u94 94),Z2066,Z2066⟩,⟨(R u43 Z3009 43),(R Z7787 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R Z5026 u76 76),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1403,(R Z5996 u94 94),Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z7399,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3282⟩,⟨⟨(R u109 Z664 109),(R Z5311 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,Z6406,Z1591,Z1591⟩,⟨(R u113 Z2602 113),(R Z7492 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩,⟨⟨Z1006,Z5546,Z1006,Z1006⟩,⟨Z1837,Z6692,Z1837,Z1837⟩,⟨Z2812,(R Z7619 u104 104),Z2812,Z2812⟩,(R Z4105 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4934 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1236,(R Z5785 u127 127),Z1236,Z1236⟩,⟨(R Z2203 u110 110),Z6879,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3077,(R Z7841 u104 104),Z3077,Z3077⟩⟩,⟨⟨(R Z350 u72 72),(R Z5194 u84 84),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1431,Z6130,Z1431,Z1431⟩,⟨(R (R Z2482 u104 104) u110 110),Z7420,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3320⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5363 u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1623 u127 127),Z6442,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨Z2652,(R Z7531 u94 94),Z2652,Z2652⟩,Z3769⟩,⟨⟨(R u22 Z1097 22),Z5581,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1884 u104 104),Z6788,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2843,(R Z7655 u94 94),Z2843,Z2843⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4972 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1287 90),Z5824,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2236 107),Z7095,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3103⟩,⟨⟨(R u65 Z440 65),Z5231,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1477,Z6304,Z1477,Z1477⟩,⟨(R u113 Z2513 113),Z7448,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5386 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1660,Z6490,Z1660,Z1660⟩,⟨Z2681,Z7570,Z2681,Z2681⟩,Z3829⟩,⟨⟨Z1160,Z5688,Z1160,Z1160⟩,⟨(R Z1969 u6 6),Z6807,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2870,(R Z7701 u94 94),Z2870,Z2870⟩,Z4522⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5007 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5857,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2270 107),(R Z7143 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R Z559 u76 76),Z5273,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1574,Z6348,Z1574,Z1574⟩,⟨(R u49 Z2531 49),Z7467,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572⟩,⟨⟨Z990,(R (R Z5416 u84 84) u127 127),Z990,Z990⟩,⟨Z1768,(R Z6588 u94 94),Z1768,Z1768⟩,⟨(R u126 Z2762 126),Z7593,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3881⟩,⟨⟨Z1182,(R Z5724 u127 127),Z1182,Z1182⟩,⟨Z2050,(R Z6830 u94 94),Z2050,Z2050⟩,⟨Z2946,Z7762,Z2946,Z2946⟩,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4720 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1203 22),(R Z5767 u127 127),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6859,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3035 107),(R Z7792 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u8 Z310 8),(R Z5032 u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1409,(R Z6007 u104 104),Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z7405 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u16 Z732 16),(R Z5332 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1600,(R Z6416 u94 94),Z1600,Z1600⟩,⟨(R u113 Z2613 113),Z7501,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩,⟨⟨Z1042,Z5554,Z1042,Z1042⟩,⟨Z1850,(R Z6739 u94 94),Z1850,Z1850⟩,⟨Z2820,Z7626,Z2820,Z2820⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4941 u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1251 u72 72) u86 86),Z5792,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u43 Z2222 43),Z7070,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3087⟩,⟨⟨(R u8 Z360 8),(R Z5199 u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1435 u26 26),Z6140,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u49 Z2490 49),Z7426,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3326⟩,⟨⟨(R u16 Z796 16),(R (R Z5372 u84 84) u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1628 16),(R Z6458 u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2660,(R Z7536 u94 94),Z2660,Z2660⟩,Z3795⟩,⟨⟨(R u22 Z1104 22),Z5658,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1888 u104 104),Z6793,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2849,(R Z7659 u94 94),Z2849,Z2849⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4976 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1336 90),Z5829,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2240 107),(R Z7109 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5248,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1506,(R Z6316 u94 94),Z1506,Z1506⟩,⟨(R u113 Z2517 113),Z7452,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩,⟨⟨Z959,(R Z5392 u84 84),Z959,Z959⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z6536 u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2708 113),Z7574,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3847⟩,⟨⟨Z1164,Z5699,Z1164,Z1164⟩,⟨(R u70 Z1988 70),Z6811,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2879,(R Z7722 u104 104),Z2879,Z2879⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5013 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,(R Z5867 u127 127),Z1362,Z1362⟩,⟨(R u107 Z2276 107),Z7189,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3234⟩,⟨⟨(R u16 Z582 16),Z5282,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1579,Z6356,Z1579,Z1579⟩,⟨(R u113 Z2551 113),(R Z7474 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨Z994,Z5527,Z994,Z994⟩,⟨Z1774,(R Z6608 u104 104),Z1774,Z1774⟩,⟨(R u126 Z2774 126),(R Z7598 u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3885⟩,⟨⟨Z1186,Z5734,Z1186,Z1186⟩,⟨Z2054,Z6840,Z2054,Z2054⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7771 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4925 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1211 8),(R Z5773 u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6869 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3052,(R Z7797 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z342,(R Z5042 u76 76),Z342,Z342⟩,⟨Z1413,Z6028,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7410,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z773 u80 80),(R Z5337 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z6426 u104 104),Z1606,Z1606⟩,⟨Z2628,Z7507,Z2628,Z2628⟩,Z3756⟩,⟨⟨Z1082,Z5568,Z1082,Z1082⟩,⟨Z1858,Z6779,Z1858,Z1858⟩,⟨(R Z2835 u127 127),Z7639,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4208⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4945 u76 76) u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1275 u26 26),Z5798,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2227 107),(R Z7076 u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3093⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5204 u84 84),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1443 90),Z6160,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u49 Z2505 49),Z7430,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5376 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1639 16),Z6468,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2668,(R Z7552 u104 104),Z2668,Z2668⟩,Z3811⟩,⟨⟨(R u22 Z1113 22),Z5667,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u109 Z1918 109),(R Z6797 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2854,(R Z7673 u104 104),Z2854,Z2854⟩,Z4472⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4997 u76 76),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u90 Z1343 90),Z5843,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2245 43),Z7133,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z512,Z5258,Z512,Z512⟩,⟨(R Z1514 u94 94),(R Z6328 u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2522,(R Z7456 u94 94),Z2522,Z2522⟩,Z3519⟩,⟨⟨Z980,(R Z5399 u84 84),Z980,Z980⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6568,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2718 113),Z7578,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3859⟩,⟨⟨Z1172,(R Z5706 u127 127),Z1172,Z1172⟩,⟨Z2018,Z6817,Z2018,Z2018⟩,⟨(R Z2889 u104 104),(R Z7737 u94 94),(R Z2889 u104 104),(R Z2889 u104 104)⟩,Z4554⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5017 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1371,Z5972,Z1371,Z1371⟩,⟨(R u45 Z2312 45),Z7217,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3264⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5293,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1583,Z6372,Z1583,Z1583⟩,⟨(R u113 Z2555 113),(R Z7478 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩,⟨⟨Z998,Z5532,Z998,Z998⟩,⟨Z1781,Z6628,Z1781,Z1781⟩,⟨Z2795,(R Z7602 u94 94),Z2795,Z2795⟩,(R Z4080 u76 76)⟩,⟨⟨Z1191,Z5747,Z1191,Z1191⟩,⟨(R u8 Z2058 8),Z6846,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u126 Z2983 126),(R (R Z7776 u94 94) u104 104),(R u126 Z2983 126),(R u126 Z2983 126)⟩,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4672 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1196,Z5757,Z1196,Z1196⟩,⟨Z2063,(R Z6851 u94 94),Z2063,Z2063⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7783 u94 94) u104 104),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z5023 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1391,Z5984,Z1391,Z1391⟩,⟨(R u109 Z2323 109),Z7234,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3273⟩,⟨⟨(R u109 Z659 109),(R Z5306 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,Z6400,Z1588,Z1588⟩,⟨(R u49 Z2576 49),Z7485,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩,⟨⟨Z1003,Z5539,Z1003,Z1003⟩,⟨(R u107 Z1818 107),Z6674,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2809,Z7608,Z2809,Z2809⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4930 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1216 22),Z5780,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2178,Z6874,Z2178,Z2178⟩,⟨Z3073,(R Z7822 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R Z347 u72 72),(R Z5051 u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1422,Z6120,Z1422,Z1422⟩,⟨Z2435,(R Z7417 u104 104),Z2435,Z2435⟩,(R Z3315 u127 127)⟩,⟨⟨(R u16 Z783 16),(R Z5359 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1620 u127 127),Z6436,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨Z2649,Z7527,Z2649,Z2649⟩,Z3762⟩,⟨⟨(R Z1093 u86 86),Z5577,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1878,Z6785,Z1878,Z1878⟩,⟨Z2840,(R Z7652 u94 94),Z2840,Z2840⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4968 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1283 90),Z5818,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2233 107),(R Z7086 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3100⟩,⟨⟨Z406,Z5225,Z406,Z406⟩,⟨Z1467,Z6298,Z1467,Z1467⟩,⟨(R u113 Z2510 113),(R Z7444 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5382 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1647,Z6480,Z1647,Z1647⟩,⟨(R Z2678 u84 84),Z7567,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3825⟩,⟨⟨Z1154,(R Z5679 u127 127),Z1154,Z1154⟩,⟨Z1949,Z6803,Z1949,Z1949⟩,⟨Z2865,Z7684,Z2865,Z2865⟩,Z4516⟩⟩,⟨⟨⟨Z161,(R Z5003 u76 76),Z161,Z161⟩,⟨(R (R u90 Z1354 90) u94 94),Z5853,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2250 43),(R Z7140 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u107 Z556 107),Z5268,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u22 Z1521 22),Z6338,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u49 Z2527 49),(R Z7462 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3555⟩,⟨⟨(R Z985 u84 84),(R (R Z5411 u84 84) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,(R Z6582 u94 94),Z1754,Z1754⟩,⟨Z2734,(R Z7588 u94 94),Z2734,Z2734⟩,Z3868⟩,⟨⟨Z1179,Z5720,Z1179,Z1179⟩,⟨(R Z2046 u104 104),(R Z6823 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u113 Z2928 113),Z7747,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4708 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,Z5763,Z1200,Z1200⟩,⟨(R u8 Z2067 8),Z6856,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u43 Z3018 43),(R Z7788 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z300,(R (R Z5028 u76 76) u127 127),Z300,Z300⟩,⟨Z1404,Z6000,Z1404,Z1404⟩,⟨(R u109 Z2327 109),Z7401,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3283⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5329 u84 84),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1592,Z6410,Z1592,Z1592⟩,⟨(R u113 Z2603 113),Z7493,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩,⟨⟨Z1007,Z5548,Z1007,Z1007⟩,⟨Z1840,Z6700,Z1840,Z1840⟩,⟨Z2813,(R Z7620 u104 104),Z2813,Z2813⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4936 u76 76) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R Z5787 u127 127),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨(R Z2204 u110 110),Z6880,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3079,(R Z7842 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R Z351 u72 72),(R Z5196 u84 84),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1432,Z6132,Z1432,Z1432⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z7422,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3322⟩,⟨⟨(R u16 Z787 16),(R Z5364 u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1624 u127 127),Z6446,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2653,(R (R Z7533 u94 94) u104 104),Z2653,Z2653⟩,Z3773⟩,⟨⟨(R u22 Z1099 22),(R Z5583 u127 127),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1885 u104 104),Z6789,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2845,(R Z7656 u94 94),Z2845,Z2845⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4973 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1293,Z5825,Z1293,Z1293⟩,⟨(R u107 Z2237 107),(R Z7098 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3104⟩,⟨⟨Z455,Z5232,Z455,Z455⟩,⟨Z1490,Z6310,Z1490,Z1490⟩,⟨(R u113 Z2514 113),Z7449,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩,⟨⟨Z941,(R Z5387 u84 84),Z941,Z941⟩,⟨Z1669,Z6492,Z1669,Z1669⟩,⟨(R u49 Z2682 49),Z7571,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3830⟩,⟨⟨Z1161,Z5689,Z1161,Z1161⟩,⟨Z1975,Z6808,Z1975,Z1975⟩,⟨Z2873,(R Z7704 u94 94),Z2873,Z2873⟩,Z4526⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5008 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5861 u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2271 107),(R Z7144 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u16 Z576 16),Z5274,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1575,Z6350,Z1575,Z1575⟩,⟨(R u49 Z2532 49),(R Z7468 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩,⟨⟨Z991,Z5521,Z991,Z991⟩,⟨Z1769,(R Z6592 u94 94),Z1769,Z1769⟩,⟨Z2763,Z7595,Z2763,Z2763⟩,Z3882⟩,⟨⟨Z1183,Z5726,Z1183,Z1183⟩,⟨Z2051,(R Z6833 u104 104),Z2051,Z2051⟩,⟨(R (R Z2968 u26 26) u62 62),Z7764,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4728 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5769,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6862,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7793 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z320,(R (R Z5035 u76 76) u127 127),Z320,Z320⟩,⟨Z1410,(R Z6008 u104 104),Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z7406,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 Z3303 126)⟩,⟨⟨Z750,(R Z5333 u84 84),Z750,Z750⟩,⟨Z1601,Z6418,Z1601,Z1601⟩,⟨(R u113 Z2614 113),Z7502,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3712⟩,⟨⟨(R u22 Z1044 22),Z5559,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1851,(R Z6742 u104 104),Z1851,Z1851⟩,⟨Z2823,Z7628,Z2823,Z2823⟩,(R (R Z4120 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4942 u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5793,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u43 Z2223 43),Z7072,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3089⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z5200 u84 84),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1436 u26 26),(R Z6148 u104 104),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u49 Z2495 49),Z7427,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3333⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5373 u84 84),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1629,(R Z6460 u94 94),Z1629,Z1629⟩,⟨Z2662,(R Z7538 u94 94),Z2662,Z2662⟩,Z3797⟩,⟨⟨(R u22 Z1106 22),Z5659,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1889 u104 104),Z6794,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2851,(R Z7667 u104 104),Z2851,Z2851⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4978 u76 76) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1337 90),Z5832,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2241 107),Z7114,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5253,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1507,Z6320,Z1507,Z1507⟩,⟨(R u113 Z2518 113),(R Z7453 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩,⟨⟨Z960,(R Z5393 u84 84),Z960,Z960⟩,⟨(R (R Z1675 u80 80) u94 94),Z6540,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2712 113),Z7575,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3848⟩,⟨⟨Z1166,(R Z5701 u127 127),Z1166,Z1166⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z6812 u104 104),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨Z2881,(R Z7733 u94 94),Z2881,Z2881⟩,Z4540⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5014 u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1365,(R Z5870 u127 127),Z1365,Z1365⟩,⟨(R u45 Z2299 45),Z7190,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3235⟩,⟨⟨Z589,(R Z5284 u127 127),Z589,Z589⟩,⟨Z1580,Z6364,Z1580,Z1580⟩,⟨(R u113 Z2552 113),(R Z7475 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3609⟩,⟨⟨Z995,Z5528,Z995,Z995⟩,⟨Z1778,Z6612,Z1778,Z1778⟩,⟨(R u126 Z2777 126),(R (R Z7599 u94 94) u104 104),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R Z4056 u76 76)⟩,⟨⟨Z1188,Z5743,Z1188,Z1188⟩,⟨Z2055,(R Z6842 u104 104),Z2055,Z2055⟩,⟨(R u126 Z2973 126),(R Z7772 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4926 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1212 22),Z5774,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2155,(R Z6870 u104 104),Z2155,Z2155⟩,⟨Z3063,Z7798,Z3063,Z3063⟩⟩,⟨⟨Z343,(R Z5044 u76 76),Z343,Z343⟩,⟨Z1418,Z6110,Z1418,Z1418⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7411,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3307⟩,⟨⟨(R Z774 u80 80),(R (R Z5339 u84 84) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1609,(R Z6428 u104 104),Z1609,Z1609⟩,⟨Z2645,Z7517,Z2645,Z2645⟩,Z3758⟩,⟨⟨Z1083,Z5569,Z1083,Z1083⟩,⟨Z1862,Z6780,Z1862,Z1862⟩,⟨Z2836,(R Z7643 u94 94),Z2836,Z2836⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4947 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1276 u26 26),Z5803,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2228 107),Z7077,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3096⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5205 u84 84),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1446,Z6168,Z1446,Z1446⟩,⟨(R u113 Z2506 113),Z7431,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5377 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1641 16),(R Z6470 u104 104),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2671,(R Z7553 u104 104),Z2671,Z2671⟩,Z3818⟩,⟨⟨Z1148,Z5668,Z1148,Z1148⟩,⟨(R u109 Z1924 109),Z6798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2857,(R Z7674 u104 104),Z2857,Z2857⟩,Z4488⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4998 u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u90 Z1347 90),Z5844,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2246 43),Z7134,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u43 Z522 43),Z5261,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1515 u94 94),Z6330,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2523 49),(R Z7457 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3521⟩,⟨⟨Z981,(R (R Z5402 u84 84) u127 127),Z981,Z981⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6572 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2720 113),Z7583,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3860⟩,⟨⟨Z1175,Z5712,Z1175,Z1175⟩,⟨Z2020,Z6818,Z2020,Z2020⟩,⟨(R Z2891 u104 104),(R Z7738 u94 94),(R Z2891 u104 104),(R Z2891 u104 104)⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5018 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1383,Z5976,Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z7218 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3269⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5297 u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1584,(R Z6378 u104 104),Z1584,Z1584⟩,⟨(R u113 Z2556 113),Z7479,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨Z999,Z5535,Z999,Z999⟩,⟨Z1782,(R Z6654 u104 104),Z1782,Z1782⟩,⟨Z2796,(R Z7603 u94 94),Z2796,Z2796⟩,(R Z4084 u76 76)⟩,⟨⟨Z1192,(R Z5751 u127 127),Z1192,Z1192⟩,⟨(R u8 Z2059 8),Z6847,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u126 Z2984 126),(R Z7777 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩,Z4652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21653 ok21653)
