import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s42640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 130307497500845) (lf 8707601871202370748430) (lf 57349)) (node (lf 119309428072601) (lf 3293515) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437512781245968695334) (lf 9371864807339775852568) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123709085573265) (lf 9298167931624653324364) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 22541666230281) (lf 8892402629997261095088) (lf 1044926383753330726) (lf 22541666230281)) (node (lf 1466531) (lf 3178869) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 1144026463994478620) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288981) (lf 90170691575844) (lf 6510288981) (lf 6510288981))) (node (node (lf 95117487743109) (lf 17114816751) (lf 6789194542823244169252) (lf 95117487743109)) (node (lf 6789194545579406164104) (lf 12885450816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217785703672605851654) (lf 8855355982071061905448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 6493920521460625080328) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559497) (lf 3408159) (lf 882809992380973104) (lf 114910844559497)) (node (lf 7583703085) (lf 8264916043329066860560) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 131953610063926) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911047) (lf 8559928838321111941132) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1597579) (lf 7449960527) (lf 8781695092272004923406) (lf 1597579)) (node (lf 12550660251) (lf 3342673) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651826838) (lf 837756396002066460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 9298167936022699835476) (lf 942163) (lf 942163))) (node (node (lf 92918464454789) (lf 8523800691) (lf 104465417109552) (lf 92918464454789)) (node (lf 6912663591) (lf 3359103) (lf 6912663591) (lf 6912663591)) (node (lf 21475369016) (lf 92369580261406) (lf 21475369016) (lf 21475369016)) (node (lf 778267) (lf 134155385176180) (lf 778267) (lf 778267))) (node (node (lf 2080497675) (lf 139654890127584) (lf 8781587017975575740452) (lf 2080497675)) (node (lf 8633913990596238000266) (lf 14227767331) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 7527109346167288709164) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 942147) (lf 6125057697579801018376) (lf 942147) (lf 942147))) (node (node (lf 15944596496403) (lf 3326251) (lf 1044949475510779984) (lf 15944596496403)) (node (lf 97318390276241) (lf 112159850332176) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644900102929465358) (lf 9371900854828492554298) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108608430249) (lf 1071944681640542220) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 10000343173) (lf 1144046262788374734) (lf 6494019607249497178132) (lf 10000343173)) (node (lf 88521357615247) (lf 3473755) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 927836086473162780) (lf 12953526425) (lf 12953526425)) (node (lf 8117540287063797563540) (lf 116008409620500) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 2885787659) (lf 8523833451) (lf 1071957877122252856) (lf 2885787659)) (node (lf 57727649128487) (lf 1134996726496591896) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 7822284265248361283614) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 104465416478768) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3350935) (lf 8560118003799113007142) (lf 1187857)) (node (lf 11879686315) (lf 16912449603) (lf 11879686315) (lf 11879686315)) (node (lf 8560262138234951729288) (lf 9298086849239174463532) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8929278100447367282850) (lf 6789194527430081380360) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14295408773) (lf 3424567) (lf 14295408773) (lf 14295408773)) (node (lf 11289668611578869858322) (lf 1143997876691763224) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412365) (lf 9298077853035035983936) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 6789194529629104635916) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 9597689991) (lf 16175194349) (lf 801730904363253796) (lf 9597689991)) (node (lf 106113677861009) (lf 3178857) (lf 106113677861009) (lf 106113677861009)) (node (lf 16845889723) (lf 900825483422728220) (lf 16845889723) (lf 16845889723)) (node (lf 1777875) (lf 122608298328076) (lf 1777875) (lf 1777875))) (node (node (lf 24740957888523) (lf 1711436586065756268) (lf 1099005863165591656) (lf 24740957888523)) (node (lf 101716168335525) (lf 11544059948) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 9298113863140357341214) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305037) (lf 950373883738456132) (lf 15101305037) (lf 15101305037))) (node (node (lf 88520417992845) (lf 3227925) (lf 8707691958588081111082) (lf 88520417992845)) (node (lf 3288686607) (lf 918813493921284112) (lf 3288686607) (lf 3288686607)) (node (lf 59928551710733) (lf 7527136373262611120182) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413))) (node (node (lf 12282159251) (lf 3506497) (lf 12282159251) (lf 12282159251)) (node (lf 2007225) (lf 8264979098121896673304) (lf 2007225) (lf 2007225)) (node (lf 53331750363153) (lf 138551351017536) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727060930605) (lf 6493920524759159963662) (lf 68727060930605) (lf 68727060930605))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855504637150434525356) (lf 8781397854696597929998) (lf 77978150488493595035746308)) (node (lf 7969822186296669536392) (lf 3457357) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 9371873814539030609944) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 139651667968076) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 79790579942186610048679940) (lf 68727329415253) (lf 792727003643379754) (lf 79790579942186610048679940)) (node (lf 10773348923201055662114) (lf 3342709) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 140200551866551) (lf 1080980466318344220) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510288921) (lf 116009618112550) (lf 6510288921) (lf 6510288921))) (node (node (lf 774698310208405636) (lf 17114718399) (lf 8560081973902582349860) (lf 774698310208405636)) (node (lf 8560118009301034123400) (lf 1144019869408149568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503843527) (lf 123156577386536) (lf 15503843527) (lf 15503843527)) (node (lf 15101305041) (lf 747685508200841224) (lf 15101305041) (lf 15101305041))) (node (node (lf 7674638247921714299016) (lf 3522847) (lf 1071961176730878000) (lf 7674638247921714299016)) (node (lf 4362477585) (lf 9371720687753653223440) (lf 4362477585) (lf 4362477585)) (node (lf 130305886822541) (lf 105565599039546) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 855765302456254476) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1089541) (lf 8523735119) (lf 765699907515662356) (lf 1089541)) (node (lf 15944730714125) (lf 3473749) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953558553) (lf 1080950779503951900) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990867) (lf 9372026969911710318676) (lf 1990867) (lf 1990867))) (node (node (lf 92919001391241) (lf 7986798647) (lf 1062946279820984368) (lf 92919001391241)) (node (lf 819747502366670982) (lf 3473791) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953575601) (lf 9297933719155262193694) (lf 12953575601) (lf 12953575601)) (node (lf 1007643) (lf 116011228758052) (lf 1007643) (lf 1007643))) (node (node (lf 113809185431691) (lf 139654084690112) (lf 6494019617145101828134) (lf 113809185431691)) (node (lf 26941055131661) (lf 1135023665269669972) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 9371783753541599313964) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 7674584199774221926408) (lf 1990885) (lf 1990885))) (node (node (lf 46731190542357) (lf 3506477) (lf 1099008064202113132) (lf 46731190542357)) (node (lf 106114751733905) (lf 116557896908816) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858267791) (lf 131953878499386) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080992019110461640) (lf 6789140486433576091660) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 11074117765) (lf 62129856946281) (lf 8707655917696434176020) (lf 11074117765)) (node (lf 105014032031887) (lf 3375457) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 1144008871808172060) (lf 1531963) (lf 1531963)) (node (lf 729171) (lf 122608298295304) (lf 729171) (lf 729171))) (node (node (lf 9597722763) (lf 17114833147) (lf 129755124072556) (lf 9597722763)) (node (lf 31339370061861) (lf 1597468) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 9371810767442782191646) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 1044951123838697520) (lf 1810525) (lf 1810525))) (node (node (lf 26939175854089) (lf 3293449) (lf 7674728331454972461094) (lf 26939175854089)) (node (lf 95119232770189) (lf 17046683715) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 9371900847131911159852) (lf 5302231115) (lf 5302231115)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080579607) (lf 3309881) (lf 2080579607) (lf 2080579607)) (node (lf 12282388627) (lf 9297870665461944008728) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 113262583201856) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846282987) (lf 8707691942095406694412) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 10134610055) (lf 16175194321) (lf 936838893184614436) (lf 10134610055)) (node (lf 864779649745617040) (lf 3342697) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105015911276715) (lf 12885426204) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 1062926485121818636) (lf 1777815) (lf 1777815))) (node (node (lf 42333143965709) (lf 2072827) (lf 6494001601647080685604) (lf 42333143965709)) (node (lf 97318121824393) (lf 12214255651) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 9298239963929923944478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353229) (lf 720652915320127496) (lf 16980353229) (lf 16980353229))) (node (node (lf 97316511015049) (lf 3375385) (lf 8560226092389193351210) (lf 97316511015049)) (node (lf 7449485327) (lf 1143993478645252112) (lf 7449485327) (lf 7449485327)) (node (lf 59928551661581) (lf 109963377180726) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (node (lf 1351829) (lf 7379562404179991855128) (lf 1351829) (lf 1351829)) (node (lf 101553901283135817486237712) (lf 7822347338732888768584) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110016824881924623630630988) (lf 792721504877281294) (lf 110016824881924623630630988) (lf 110016824881924623630630988))))) (node (node (node (node (lf 1335429) (lf 1957999) (lf 8781415869095107444750) (lf 1335429)) (node (lf 2080612379) (lf 3408207) (lf 2080612379) (lf 2080612379)) (node (lf 105015642841255) (lf 9371900836136794882072) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 9371900865823608832078) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 79791760605869320014209030) (lf 13724936101522781798484) (lf 882798996190953514) (lf 79791760605869320014209030)) (node (lf 11611218085) (lf 3219847) (lf 11611218085) (lf 11611218085)) (node (lf 1144019871287689398) (lf 15033171996) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14564368537) (lf 116010289201200) (lf 14564368537) (lf 14564368537))) (node (node (lf 918828891447050372) (lf 17114833089) (lf 8707691955289546227748) (lf 918828891447050372)) (node (lf 3020251147) (lf 13423370312) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 138549740404776) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101206689) (lf 828750301493657608) (lf 15101206689) (lf 15101206689))) (node (node (lf 1204243) (lf 3260709) (lf 8781713125362212110384) (lf 1204243)) (node (lf 62125695672361) (lf 7379562399781945344016) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707800064226900869260) (lf 109963645616186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960349040712) (lf 792721504743063564) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 4630585349) (lf 140203907735783) (lf 104464343269396) (lf 4630585349)) (node (lf 1279072873654468620) (lf 3408215) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1405158271937331240) (lf 864783491727163420) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 64327403610133) (lf 131956428636256) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 6198790635083801870468) (lf 17114783927) (lf 882803394237464626) (lf 6198790635083801870468)) (node (lf 1035927981061849222) (lf 9663963152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 9371765731446508404766) (lf 12953575601) (lf 12953575601)) (node (lf 1810635) (lf 1071972720797663268) (lf 1810635) (lf 1810635))) (node (node (lf 113810124955787) (lf 3195139) (lf 855780697364103206) (lf 113810124955787)) (node (lf 59926403964941) (lf 15033172035) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 7822338316140471222316) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990887) (lf 6494001586253917896712) (lf 1990887) (lf 1990887))) (node (node (lf 10182981044251920580612) (lf 3522863) (lf 8781695128555888640080) (lf 10182981044251920580612)) (node (lf 1080969475564863656) (lf 9298239956233342550032) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131405532684431) (lf 139650460008506) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080992019110232232) (lf 855775198061051916) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 13221798021) (lf 62129856913457) (lf 1062953975597072404) (lf 13221798021)) (node (lf 8191210140627843072142) (lf 3490145) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1414197357163462698) (lf 12214255644) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 680007) (lf 1004417075240370184) (lf 680007) (lf 680007))) (node (node (lf 10403045515) (lf 17114816747) (lf 1062957274937262148) (lf 10403045515)) (node (lf 57728185999397) (lf 10603749406) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 8855355976573503766558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321693) (lf 122608298688568) (lf 6510321693) (lf 6510321693))) (node (node (lf 44533509398541) (lf 3326221) (lf 8707908129171172032550) (lf 44533509398541)) (node (lf 97318390243469) (lf 8855121781696298680336) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 9298239971626505338924) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 8560090965708674318344) (lf 7315693605) (lf 7315693605))) (node (node (lf 2080563207) (lf 3473723) (lf 2080563207) (lf 2080563207)) (node (lf 8929061901273685835922) (lf 6862963498122637312024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434513) (lf 8855392024062220468288) (lf 62127843434513) (lf 62127843434513)) (node (lf 15772246187) (lf 7674728317161321299980) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 13356032135) (lf 132507057856721) (lf 1098968479770247204) (lf 13356032135)) (node (lf 1008911880453030032) (lf 3342701) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1532077) (lf 1080973869248479260) (lf 1532077) (lf 1532077)) (node (lf 1827015) (lf 1004392886386851854) (lf 1827015) (lf 1827015))) (node (node (lf 80999653353768227677749252) (lf 2072797) (lf 8781397866791225835556) (lf 80999653353768227677749252)) (node (lf 101716705222821) (lf 1144014371850010678) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172895966150788) (lf 100066832859176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1040479) (lf 720654014831771656) (lf 1040479) (lf 1040479))) (node (node (lf 114910844559503) (lf 3522841) (lf 8781713122063677227050) (lf 114910844559503)) (node (lf 7449403407) (lf 9297870661063897497616) (lf 7449403407) (lf 7449403407)) (node (lf 100344827939109294114947084) (lf 7822347328837284118582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167))) (node (node (lf 10330573028832560988180) (lf 3342661) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1098979476094877844) (lf 9298023787849274884120) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 114912858317001) (lf 123158724870216) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873069) (lf 1062937482520002574) (lf 132507057873069) (lf 132507057873069))))) (node (node (node (node (lf 1335431) (lf 8523751535) (lf 8781532962685419290638) (lf 1335431)) (node (lf 3959676955) (lf 3539279) (lf 3959676955) (lf 3959676955)) (node (lf 7010591510958326464662) (lf 9298239960631389061144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906966728) (lf 138552290541646) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 92919001325703) (lf 16980549845) (lf 1071950180540858410) (lf 92919001325703)) (node (lf 8412490009117514285188) (lf 3441021) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196298398) (lf 1144046255204073500) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1008925627771322520) (lf 129756533358700) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 43431850270727) (lf 16980517089) (lf 1062953976670814244) (lf 43431850270727)) (node (lf 129205167038635) (lf 13690830915) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 8855256905078282829868) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942181) (lf 1044923083607834632) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3211559) (lf 8707800052675719594040) (lf 10134659219)) (node (lf 35737416572945) (lf 105562780467216) (lf 35737416572945) (lf 35737416572945)) (node (lf 1695823) (lf 8265096210403906191418) (lf 1695823) (lf 1695823)) (node (lf 13282160193960348811304) (lf 882793497290637324) (lf 13282160193960348811304) (lf 13282160193960348811304)))) (node (node (node (lf 2483200005) (lf 140203773452495) (lf 1062937482922655764) (lf 2483200005)) (node (lf 10551960965571011592206) (lf 3539287) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12416639145) (lf 11274616860) (lf 12416639145) (lf 12416639145)) (node (lf 102762089264516544363790356) (lf 138554572243056) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 7379454317793767399558) (lf 8523849851) (lf 882806692772347960) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 10200834072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581233) (lf 9297996769550045495326) (lf 1581233) (lf 1581233)) (node (lf 2056415) (lf 950373881725190182) (lf 2056415) (lf 2056415))) (node (node (lf 927820697673220230) (lf 3285391) (lf 8707655927592038826022) (lf 927820697673220230)) (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 9371864818334892130348) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925315) (lf 8781397851398063046664) (lf 1925315) (lf 1925315))) (node (node (lf 14295408787) (lf 3309875) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 954846689523630104) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 109964048269376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742795) (lf 7674611223571009454092) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 1543577607) (lf 62129454063665) (lf 8781695095570539806740) (lf 1543577607)) (node (lf 123705863954585) (lf 3195235) (lf 123705863954585) (lf 123705863954585)) (node (lf 11585104749883086422042) (lf 1008908577555300380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 974919) (lf 1004392886252634124) (lf 974919) (lf 974919))) (node (node (lf 13624500363) (lf 9372081034555501134010) (lf 1071971071261786192) (lf 13624500363)) (node (lf 57727649128457) (lf 1144006675268616232) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 113260301500446) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 127558315655272) (lf 8389369933) (lf 8389369933))) (node (node (lf 10035389090457605750796) (lf 3522833) (lf 855780697632538666) (lf 10035389090457605750796)) (node (lf 130303739076749) (lf 756683904920027152) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 15906709733) (lf 936853185225162760) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671562903) (lf 3375425) (lf 10671562903) (lf 10671562903)) (node (lf 2007219) (lf 7822239225953552613400) (lf 2007219) (lf 2007219)) (node (lf 62128917192781) (lf 123158187999296) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478797) (lf 8781695091172493295628) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 22541129293831) (lf 16175145169) (lf 828753601639153702) (lf 22541129293831)) (node (lf 417827) (lf 3408241) (lf 417827) (lf 417827)) (node (lf 2072769) (lf 954875276826345500) (lf 2072769) (lf 2072769)) (node (lf 1630359) (lf 1062972117136277518) (lf 1630359) (lf 1630359))) (node (node (lf 81000834017453136398098436) (lf 1720444884832075870) (lf 7674611236765148987428) (lf 81000834017453136398098436)) (node (lf 128104447385737) (lf 13087752250) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528711) (lf 9371810772940340330536) (lf 4899528711) (lf 4899528711)) (node (lf 2089183) (lf 7674485120582419595272) (lf 2089183) (lf 2089183))) (node (node (lf 97317584773261) (lf 3473693) (lf 855785096081768496) (lf 97317584773261)) (node (lf 1450033) (lf 92368640737296) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 116560447045686) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 720654015100207116) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122774184073) (lf 3424585) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424767508531) (lf 7822338305145354944536) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085573321) (lf 139651399532616) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091597) (lf 6789140487533087719438) (lf 139104396091597) (lf 139104396091597)))))) (node (node (node (node (node (lf 90117) (lf 139104127393965) (lf 8781388847497343172622) (lf 90117)) (node (lf 6789122479188201341064) (lf 3342667) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437512781245968695318) (lf 7822347312344609701912) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 132505178595473) (lf 131955086458956) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 40133852274697) (lf 7852679219) (lf 1062940782262845478) (lf 40133852274697)) (node (lf 1351717) (lf 3195253) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 1080977167783411740) (lf 140200686117047) (lf 140200686117047)) (node (lf 5973385289) (lf 116009483894820) (lf 5973385289) (lf 5973385289))) (node (node (lf 112709673787525) (lf 17114816703) (lf 855780697229885476) (lf 112709673787525)) (node (lf 8560118009301034123428) (lf 13087801408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893181639) (lf 112161460944936) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457348696) (lf 7674512142180183867400) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 114910844690577) (lf 3440927) (lf 936853187909517360) (lf 114910844690577)) (node (lf 4362477609) (lf 8855211853688846254096) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323533) (lf 138550679928886) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 8707502790911056789516) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1335443) (lf 69826438291535) (lf 9003056021156922195982) (lf 1335443)) (node (lf 12550627475) (lf 3375445) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 900806791724777500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 9371954912317672259668) (lf 679955) (lf 679955))) (node (node (lf 92919001325701) (lf 7986896951) (lf 882802294725836848) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 3383707) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 21475369008) (lf 7527046288075924013086) (lf 21475369008) (lf 21475369008)) (node (lf 1007699) (lf 1004396186398179364) (lf 1007699) (lf 1007699))) (node (node (lf 2080497671) (lf 139654890127552) (lf 8707908128071660404772) (lf 2080497671)) (node (lf 1053944578863022218) (lf 14228414548) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147973) (lf 8264979109117012951084) (lf 128106595147973) (lf 128106595147973)) (node (lf 106994141370981130044981282) (lf 6493992579054663139336) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46730922074131) (lf 3375405) (lf 1062963874020294736) (lf 46730922074131)) (node (lf 132503030833321) (lf 9298077826646756917264) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929432590) (lf 8855446063959214129210) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789388457) (lf 1098966279404814348) (lf 132506789388457) (lf 132506789388457)))) (node (node (node (lf 11074084997) (lf 1144046262788341966) (lf 855780696156143636) (lf 11074084997)) (node (lf 105014166282395) (lf 3490139) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 954857684640038940) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406036) (lf 630578720192692232) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 2885804043) (lf 8523833403) (lf 1098979474886524984) (lf 2885804043)) (node (lf 31338833174537) (lf 286748) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 8855301933377975222302) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 116011228856368) (lf 1663131) (lf 1663131))) (node (node (lf 9346855575561) (lf 3514795) (lf 8781478932684030279718) (lf 9346855575561)) (node (lf 97318390292621) (lf 16913031292) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 9371873825534146887724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876069) (lf 855780695350837256) (lf 1876069) (lf 1876069))) (node (node (lf 954846693886673028) (lf 3178809) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11289920813158002606098) (lf 7084261376612771282968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434573) (lf 9371864829330008408128) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846266603) (lf 855780695619272716) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 10134560903) (lf 132507192107185) (lf 828752502127525924) (lf 10134560903)) (node (lf 123705863905425) (lf 3211625) (lf 123705863905425) (lf 123705863905425)) (node (lf 12550824107) (lf 918839882200645660) (lf 12550824107) (lf 12550824107)) (node (lf 1827033) (lf 882782498349154316) (lf 1827033) (lf 1827033))) (node (node (lf 42333143932939) (lf 1711436586065756252) (lf 1071986464424575084) (lf 42333143932939)) (node (lf 92919941079177) (lf 11543273516) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 9371900839435329765406) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980386013) (lf 1099000917779185732) (lf 16980386013) (lf 16980386013))) (node (node (lf 97316511015053) (lf 3277077) (lf 1044939578563952682) (lf 97316511015053)) (node (lf 7449485355) (lf 1080943082922541072) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162629) (lf 105565330604086) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676933) (lf 8560172030501967134728) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671546503) (lf 3522881) (lf 10671546503) (lf 10671546503)) (node (lf 12416491669) (lf 102264782405656) (lf 12416491669) (lf 12416491669)) (node (lf 62127843385361) (lf 139650862661696) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722466349) (lf 738678309348737038) (lf 62129722466349) (lf 62129722466349))))) (node (node (node (node (lf 1106053) (lf 9298240007368015970476) (lf 7674611224670521081870) (lf 1106053)) (node (lf 7969822190145161576584) (lf 3490125) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091751) (lf 8855392002071987912728) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 9372081008709192351820) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 79791760533807327459983364) (lf 68727329300565) (lf 801734202898137130) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 14227767324) (lf 140200551866527) (lf 140200551866527)) (node (lf 5973286937) (lf 122606687879206) (lf 5973286937) (lf 5973286937))) (node (node (lf 918813498284261508) (lf 9408965512754617893054) (lf 8707655926492527198244) (lf 918813498284261508)) (node (lf 8560118009301034107016) (lf 918844288233209928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893165191) (lf 131952670539816) (lf 13893165191) (lf 13893165191)) (node (lf 15101304993) (lf 765699906710355976) (lf 15101304993) (lf 15101304993))) (node (node (lf 7674638256168252850316) (lf 3178789) (lf 1098982774495150128) (lf 7674638256168252850316)) (node (lf 7583834161) (lf 100065222246416) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629901) (lf 9298023806540972556346) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454243913) (lf 738678309214519308) (lf 62129454243913) (lf 62129454243913)))) (node (node (node (lf 872488965) (lf 110621361578709332567834702) (lf 792721505279934484) (lf 872488965)) (node (lf 1279038238836817932) (lf 3490133) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 31339772715033) (lf 10603446300) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728659) (lf 138552693194836) (lf 1728659) (lf 1728659))) (node (node (lf 110511187435657) (lf 17114783987) (lf 1071953479075741744) (lf 110511187435657)) (node (lf 1035927981128999074) (lf 3506559) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953575585) (lf 9371720695450234617886) (lf 12953575585) (lf 12953575585)) (node (lf 104576584825608356753915930) (lf 122608298524708) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 87420906365063) (lf 138554573062336) (lf 7231889380094826070054) (lf 87420906365063)) (node (lf 59926672416811) (lf 1135023667417153620) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 105564659515436) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876163) (lf 8560027915313891016712) (lf 1876163) (lf 1876163))) (node (node (lf 46730922074117) (lf 3522861) (lf 8707800059272789360708) (lf 46730922074117)) (node (lf 132503030800529) (lf 9298113855443775946768) (lf 132503030800529) (lf 132503030800529)) (node (lf 131405666967695) (lf 9298239979323086733370) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080992019110461608) (lf 855774098549407756) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 13221601413) (lf 62129856946257) (lf 855785094202720276) (lf 13221601413)) (node (lf 8191075032088930599054) (lf 3408225) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 32439015923739) (lf 900819985864507420) (lf 32439015923739) (lf 32439015923739)) (node (lf 729159) (lf 936823494854443016) (lf 729159) (lf 729159))) (node (node (lf 10403029131) (lf 16980599027) (lf 130854635700334) (lf 10403029131)) (node (lf 26940786647049) (lf 1080950779504255006) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 109961766567966) (lf 1663171) (lf 1663171)) (node (lf 6510321749) (lf 1062972119417978928) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361898505) (lf 3326217) (lf 8560172046994641551398) (lf 44531361898505)) (node (lf 11611234445) (lf 17047249022) (lf 11611234445) (lf 11611234445)) (node (lf 99740291179273090748661770) (lf 8855446056262632734764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258149) (lf 8707655911099364409352) (lf 7047258149) (lf 7047258149))) (node (node (lf 1677910023) (lf 3326265) (lf 1677910023) (lf 1677910023)) (node (lf 16308953267) (lf 6862945483724127797272) (lf 16308953267) (lf 16308953267)) (node (lf 44535523123217) (lf 9298086860234290741312) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943819) (lf 1044939576550686732) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 11208351879) (lf 16175194289) (lf 1044925284241702948) (lf 11208351879)) (node (lf 1008911880453079192) (lf 3178861) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 138001528610995) (lf 1135012667535654940) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728711) (lf 1062972117002059788) (lf 1728711) (lf 1728711))) (node (node (lf 42334217707533) (lf 16980599021) (lf 6789149506826970382372) (lf 42334217707533)) (node (lf 128104984289447) (lf 12215148598) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 138549069316126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135030266232471756) (lf 855760904141242376) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 114908697059465) (lf 3408153) (lf 8781587021274110623786) (lf 114908697059465)) (node (lf 2886000655) (lf 6346391609265000529936) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947140) (lf 9298059833138968330294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759285257) (lf 3227973) (lf 31337759285257) (lf 31337759285257)) (node (lf 2007205) (lf 7822284261949826400280) (lf 2007205) (lf 2007205)) (node (lf 101553901350691461298487312) (lf 8265096218100487585864) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110016824881924623630630956) (lf 104464343220238) (lf 110016824881924623630630956) (lf 110016824881924623630630956))))) (node (node (node (node (lf 1597573) (lf 62129856897103) (lf 8781442890692871716878) (lf 1597573)) (node (lf 1946378259) (lf 3440975) (lf 1946378259) (lf 1946378259)) (node (lf 105015642841239) (lf 123155503644696) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085524113) (lf 123159127523406) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 79791760605869320014209028) (lf 1675407238955302996) (lf 936842191719497770) (lf 79791760605869320014209028)) (node (lf 11342749829) (lf 3375485) (lf 11342749829) (lf 11342749829)) (node (lf 9371810785588751548574) (lf 1135030259721961500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101272265) (lf 122607358967856) (lf 15101272265) (lf 15101272265))) (node (node (lf 918828891648401540) (lf 17114734817) (lf 8781478931584518651940) (lf 918828891648401540)) (node (lf 3959775243) (lf 927853686511222860) (lf 3959775243) (lf 3959775243)) (node (lf 44535120437257) (lf 139649252048936) (lf 44535120437257) (lf 44535120437257)) (node (lf 8302034753247350751392) (lf 104464343171080) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3422724115) (lf 3309861) (lf 8781695112063214223410) (lf 3422724115)) (node (lf 35737416605713) (lf 7527136352371890192400) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132620) (lf 112162668904506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282160193960349040680) (lf 801728703997820940) (lf 13282160193960349040680) (lf 13282160193960349040680)))) (node (node (node (lf 1409392645) (lf 132507192058063) (lf 882793497827508244) (lf 1409392645)) (node (lf 10478164980977407000588) (lf 3424599) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1405154423445192728) (lf 900812289282998300) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 64327672045589) (lf 9298240000213807661152) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 7379382255801213173892) (lf 16577781943) (lf 936846589766008882) (lf 7379382255801213173892)) (node (lf 1384489) (lf 10939924496) (lf 1384489) (lf 1384489)) (node (lf 12953526449) (lf 7084387480700872769566) (lf 12953526449) (lf 12953526449)) (node (lf 2056413) (lf 950356289538883622) (lf 2056413) (lf 2056413))) (node (node (lf 113810124955783) (lf 3219847) (lf 7231916401692590342182) (lf 113810124955783)) (node (lf 26941055082509) (lf 15033983072) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 8855355984270085161004) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892547) (lf 6789149491433807593480) (lf 1892547) (lf 1892547))) (node (node (lf 10182981046450943836164) (lf 3162419) (lf 8781713142954398154832) (lf 10182981046450943836164)) (node (lf 1080969475564863632) (lf 138548129792016) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8781650092566125297862) (lf 7527172407557188288576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080992018976014504) (lf 6494019602851450667020) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 7231862348606289805445) (lf 62129722695761) (lf 7674728321559367811092) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 3514795) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1414197357163462682) (lf 1135007169977434140) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 974931) (lf 1004380791624548364) (lf 974931) (lf 974931))) (node (node (lf 11476787339) (lf 17114816699) (lf 1098986071956291652) (lf 11476787339)) (node (lf 57727112224777) (lf 13087522846) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 112160789856286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820749) (lf 114361960652880) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035244958226898321416) (lf 3375377) (lf 8781695105466144456742) (lf 10035244958226898321416)) (node (lf 11879686285) (lf 83572547584016) (lf 11879686285) (lf 11879686285)) (node (lf 15772278987) (lf 9372026947921477763116) (lf 15772278987) (lf 15772278987)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549))) (node (node (lf 3691241495) (lf 3506491) (lf 3691241495) (lf 3691241495)) (node (lf 1515699) (lf 94568200896536) (lf 1515699) (lf 1515699)) (node (lf 53331750395977) (lf 116561118134336) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 8707745985290935238668) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 7305658333200028598407) (lf 132507057856689) (lf 765703206855852070) (lf 7305658333200028598407)) (node (lf 303139) (lf 3162479) (lf 303139) (lf 303139)) (node (lf 2072763) (lf 13422362652) (lf 2072763) (lf 2072763)) (node (lf 2023647) (lf 1004396184921784334) (lf 2023647) (lf 2023647))) (node (node (lf 81000834017446539126980612) (lf 16980484317) (lf 6494019616045590200356) (lf 81000834017446539126980612)) (node (lf 97318121808009) (lf 12482723875) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 102265856147496) (lf 1630279) (lf 1630279)) (node (lf 778271) (lf 6051171642093026263048) (lf 778271) (lf 778271))) (node (node (lf 88520417976457) (lf 3375389) (lf 6789203556619568693296) (lf 88520417976457)) (node (lf 1360113478563840014) (lf 7084306408210998558736) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 100344827939107644646129676) (lf 8265069186607118663734) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274535) (lf 8781695088973470040072) (lf 7047274535) (lf 7047274535))) (node (node (lf 84628054252196339615170568) (lf 3293511) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 7527172385566955733016) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 131954818023496) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307900154029) (lf 1071944681774759950) (lf 130307900154029) (lf 130307900154029))))) (node (node (node (node (lf 1597575) (lf 7584211023) (lf 8560226076996030562318) (lf 1597575)) (node (lf 3959644171) (lf 3211601) (lf 3959644171) (lf 3959644171)) (node (lf 9076653869361651925158) (lf 138548666662936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855378520966094717072) (lf 139651802185806) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 110511187370119) (lf 16443547861) (lf 1098971778305130538) (lf 110511187370119)) (node (lf 1368103) (lf 3473789) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 16912449564) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 129757338665068) (lf 761931) (lf 761931))) (node (node (lf 2080514063) (lf 16980517057) (lf 1071961175925571620) (lf 2080514063)) (node (lf 837764100167843978) (lf 13691805772) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135164195684672269221896) (lf 100067101294636) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 876647) (lf 1062937482117349384) (lf 876647) (lf 876647))) (node (node (lf 10403094675) (lf 3424553) (lf 8781587028970692018232) (lf 10403094675)) (node (lf 62126769446953) (lf 9371810759746200797200) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028331806735) (lf 8855392020763685584954) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282160193960214593576) (lf 936836692819181580) (lf 13282160193960214593576) (lf 13282160193960214593576)))) (node (node (node (lf 4630683653) (lf 9372026984762366017742) (lf 1071944682177413140) (lf 4630683653)) (node (lf 1288081172555055126) (lf 3359067) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12416639129) (lf 819749693805658140) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632852) (lf 139654083887216) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 7379454317793767399556) (lf 8389615731) (lf 936849888300892216) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 10939990040) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581217) (lf 7379562407478526738462) (lf 1581217) (lf 1581217)) (node (lf 1728715) (lf 1071947978162036774) (lf 1728715) (lf 1728715))) (node (node (lf 927828394321764490) (lf 3293443) (lf 9002803832771928522790) (lf 927828394321764490)) (node (lf 11068262641749675245580) (lf 16107724912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8560262142083443769540) (lf 7822347323339725979692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925283) (lf 855777396815904776) (lf 1925283) (lf 1925283))) (node (node (lf 10268876933) (lf 3326259) (lf 10268876933) (lf 10268876933)) (node (lf 32439284424723) (lf 1080947480969052184) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092016033906830) (lf 9371846814931498893376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315742763) (lf 8560054939110678544396) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 2617319431) (lf 13577312605488510795824) (lf 747687708834709540) (lf 2617319431)) (node (lf 106113677910161) (lf 3228003) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325107) (lf 12482723868) (lf 12819325107) (lf 12819325107)) (node (lf 581655) (lf 1004396184787566604) (lf 581655) (lf 581655))) (node (node (lf 7453250302387237781643) (lf 2072701) (lf 1098992669026058320) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 954857689941966892) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 8265096195010743402526) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241755165) (lf 129757338910828) (lf 6241755165) (lf 6241755165))) (node (node (lf 10035389090457605750792) (lf 3358995) (lf 8707655929791062081578) (lf 10035389090457605750792)) (node (lf 15906218125) (lf 774698303697944592) (lf 15906218125) (lf 15906218125)) (node (lf 44535388921925) (lf 7822257256844736544822) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443580645) (lf 1044939576282251272) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268893319) (lf 3408193) (lf 10268893319) (lf 10268893319)) (node (lf 16443138213) (lf 100065759117336) (lf 16443138213) (lf 16443138213)) (node (lf 53331750395921) (lf 131954281152576) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792478765) (lf 8781713105571002810380) (lf 68726792478765) (lf 68726792478765)))) (node (node (node (lf 40133315338247) (lf 16175145137) (lf 104464746020902) (lf 40133315338247)) (node (lf 1351843) (lf 3457393) (lf 1351843) (lf 1351843)) (node (lf 2072749) (lf 1080976068271767580) (lf 2072749) (lf 2072749)) (node (lf 2023575) (lf 116009215361044) (lf 2023575) (lf 2023575))) (node (node (lf 95117487743115) (lf 1720444884563640414) (lf 8560054952304818077732) (lf 95117487743115)) (node (lf 101716705222793) (lf 1080969471201927232) (lf 101716705222793) (lf 101716705222793)) (node (lf 6912860231) (lf 7527172394363048755240) (lf 6912860231) (lf 6912860231)) (node (lf 1826975) (lf 8559928836122088685576) (lf 1826975) (lf 1826975))) (node (node (lf 114910844559501) (lf 3490077) (lf 7674674293757002055728) (lf 114910844559501)) (node (lf 3288703017) (lf 9371702673355143708688) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 9298113876334496874550) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 6051171644292049518604) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094446217) (lf 3490121) (lf 101715094446217) (lf 101715094446217)) (node (lf 30239992635415) (lf 8855355973274968883224) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178595529) (lf 113263388508236) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091565) (lf 855774098683625486) (lf 139104396091565) (lf 139104396091565)))))) (node (node (node (node (node (lf 155653) (lf 9298240007368016167116) (lf 6494001589552452780046) (lf 155653)) (node (lf 7969714099905612644488) (lf 3375437) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104703966975552176150) (lf 113259898847256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 9298239989218691383372) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 40134926016521) (lf 9224480056519836713138) (lf 1071947981517602854) (lf 40134926016521)) (node (lf 24741763391493) (lf 3277173) (lf 24741763391493) (lf 24741763391493)) (node (lf 140200686117023) (lf 13825064988) (lf 140200686117023) (lf 140200686117023)) (node (lf 5973385241) (lf 90170691674148) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552868493) (lf 17114783983) (lf 7231916400593078714404) (lf 112711552868493)) (node (lf 8560081976655523119240) (lf 1135012670153392192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 8855364989270316662824) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457348688) (lf 8559955857719852957704) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 6493974569610265067656) (lf 3473695) (lf 1044939578966605872) (lf 6493974569610265067656)) (node (lf 3288670225) (lf 94567664025616) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629957) (lf 139650191573046) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 8781289767206029213708) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1597587) (lf 8523735143) (lf 738678309751390228) (lf 1597587)) (node (lf 12550627467) (lf 3391829) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 918821190502694940) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 131955623329876) (lf 1745107) (lf 1745107))) (node (node (lf 110511187370117) (lf 8523800679) (lf 936845490254381104) (lf 110511187370117)) (node (lf 100616656707719) (lf 3408255) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926222979120) (lf 8855211861385427648542) (lf 175926222979120) (lf 175926222979120)) (node (lf 1007691) (lf 950356289404665892) (lf 1007691) (lf 1007691))) (node (node (lf 5301854223) (lf 139654889996480) (lf 8781695104366632828964) (lf 5301854223)) (node (lf 1417261) (lf 14227767363) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 8855274919476792344620) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581))) (node (node (lf 46731190509587) (lf 3391789) (lf 1071971073275052112) (lf 46731190509587)) (node (lf 132504104607917) (lf 9371864802941729341456) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644899552838074382) (lf 123157785346106) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128108474212521) (lf 6272631652368769122316) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 13221568645) (lf 1144045712696983758) (lf 7674638249566820237332) (lf 13221568645)) (node (lf 88521357582479) (lf 3539291) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288604825) (lf 1080958476085461020) (lf 106115288604825) (lf 106115288604825)) (node (lf 9002984002601856041108) (lf 666607518017028104) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 5033287691) (lf 8255332411) (lf 114361961283664) (lf 5033287691)) (node (lf 57728185999399) (lf 1335324) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 105563719991326) (lf 614467) (lf 614467)) (node (lf 2056347) (lf 104465416577072) (lf 2056347) (lf 2056347))) (node (node (lf 26939175854093) (lf 3547567) (lf 1044939578295517222) (lf 26939175854093)) (node (lf 130304007577771) (lf 17046683683) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 8855392013067104190508) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726437) (lf 7231916385199915925512) (lf 7315726437) (lf 7315726437))) (node (node (lf 1237015) (lf 3211577) (lf 1237015) (lf 1237015)) (node (lf 11289920815357025861650) (lf 7822131139562495524888) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523155985) (lf 7822347334334842257472) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726091) (lf 7674638245168773726220) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 11208302727) (lf 16175194345) (lf 104464611803172) (lf 11208302727)) (node (lf 123708011454617) (lf 3260777) (lf 123708011454617) (lf 123708011454617)) (node (lf 12550758555) (lf 954868679756480540) (lf 12550758555) (lf 12550758555)) (node (lf 1777863) (lf 936825693877698572) (lf 1777863) (lf 1777863))) (node (node (lf 15944059559941) (lf 1711436586065690716) (lf 1099008062188847212) (lf 15944059559941)) (node (lf 128104447402149) (lf 13087637548) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 123155906297886) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 1062977069569114216) (lf 14832804045) (lf 14832804045))) (node (node (lf 114908697059469) (lf 3293461) (lf 1062953977073467434) (lf 114908697059469)) (node (lf 3288653839) (lf 9663905808) (lf 3288653839) (lf 3288653839)) (node (lf 44535388872717) (lf 9298023804341949300790) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676901) (lf 8707745983091911983112) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282224791) (lf 3547567) (lf 12282224791) (lf 12282224791)) (node (lf 16443187365) (lf 9297996766251510611992) (lf 16443187365) (lf 16443187365)) (node (lf 62128917192721) (lf 8855355999663247949896) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792429645) (lf 747685508603494414) (lf 68726792429645) (lf 68726792429645))))) (node (node (node (node (lf 1138821) (lf 9298226494919463764140) (lf 8560054940210190172174) (lf 1138821)) (node (lf 7969822190145161560200) (lf 3539277) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107859607) (lf 116558433779736) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556881) (lf 8855392031758801862734) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 79791760605864921497911300) (lf 1675407238955417700) (lf 828755800662409258) (lf 79791760605864921497911300)) (node (lf 10773348921001831055364) (lf 3449251) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140200551833759) (lf 1135023662652096540) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272277) (lf 116009886548010) (lf 15101272277) (lf 15101272277))) (node (node (lf 7527046280383705464964) (lf 17114833137) (lf 7674674287159932289060) (lf 7527046280383705464964)) (node (lf 1400875) (lf 927851487487967304) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 9298239969427482083368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101272273) (lf 792721504474628104) (lf 15101272273) (lf 15101272273))) (node (node (lf 7674638256168252850312) (lf 3195173) (lf 8781587024572645507120) (lf 7674638256168252850312)) (node (lf 7583703057) (lf 102264245534736) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 9371810782835944980538) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454227529) (lf 747685508469276684) (lf 62129454227529) (lf 62129454227529)))) (node (node (node (lf 1409359877) (lf 140203907735787) (lf 801728704534691860) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 3539285) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 1134993975837704220) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 139652204838996) (lf 1744981) (lf 1744981))) (node (node (lf 110512261177481) (lf 16577880247) (lf 1098975076840013872) (lf 110512261177481)) (node (lf 1035920284480454790) (lf 3539327) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1581247) (lf 7822239229252087496734) (lf 1581247) (lf 1581247)) (node (lf 1827037) (lf 1044951123033391140) (lf 1827037) (lf 1827037))) (node (node (lf 113809185431687) (lf 3162371) (lf 8560054953404329705510) (lf 113809185431687)) (node (lf 24741897609229) (lf 15033172003) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 109962706092076) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876131) (lf 8781388844198808289288) (lf 1876131) (lf 1876131))) (node (node (lf 46731190509573) (lf 3359023) (lf 8707908145663846449220) (lf 46731190509573)) (node (lf 132504104607889) (lf 123154966773776) (lf 132504104607889) (lf 132504104607889)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855486620552901755048) (lf 8707601870102859120652) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 11074183301) (lf 62129856946225) (lf 8707691946493453205524) (lf 11074183301)) (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 67623924949035) (lf 918834384642424860) (lf 67623924949035) (lf 67623924949035)) (node (lf 974937) (lf 950373879711924232) (lf 974937) (lf 974937))) (node (node (lf 11476770955) (lf 16980598971) (lf 936856485370658884) (lf 11476770955)) (node (lf 57727649128485) (lf 10603487262) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 9298059819944828796958) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 122608298639410) (lf 6510321741) (lf 6510321741))) (node (node (lf 26939175837705) (lf 3244301) (lf 8781532975879558823974) (lf 26939175837705)) (node (lf 130303739125901) (lf 1144052856904466556) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893214411) (lf 123156845821996) (lf 13893214411) (lf 13893214411)) (node (lf 7852630117) (lf 9002803816279254106120) (lf 7852630117) (lf 7852630117))) (node (node (lf 3691192343) (lf 3359035) (lf 3691192343) (lf 3691192343)) (node (lf 12550824083) (lf 7379454317788934766616) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 9371873836529263165504) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 1062953975060201484) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13355835527) (lf 132507191877809) (lf 1062939682751217700) (lf 13355835527)) (node (lf 1008911880453079184) (lf 3244397) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9224227823600260169882) (lf 918844280247222300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 116009215311886) (lf 2023635) (lf 2023635))) (node (node (lf 24740957888517) (lf 2072821) (lf 7674593222366639472676) (lf 24740957888517)) (node (lf 128105521160359) (lf 12214362166) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 139648580960286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 794719) (lf 7674476113383164837896) (lf 794719) (lf 794719))) (node (node (lf 97317584773263) (lf 3424537) (lf 8707908131370195288106) (lf 97317584773263)) (node (lf 7449436199) (lf 7084261372214724771856) (lf 7449436199) (lf 7449436199)) (node (lf 100344237589254090412032012) (lf 112162400469046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003074085041038983332) (lf 8781587002582412951560) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10330428896601853558792) (lf 3260741) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2007189) (lf 8855301930079440338968) (lf 2007189) (lf 2007189)) (node (lf 101553901350691461298454544) (lf 8855392028460266979400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110016382146554406048989228) (lf 882793497424855054) (lf 110016382146554406048989228) (lf 110016382146554406048989228))))) (node (node (node (node (lf 1138823) (lf 7584211047) (lf 1071961174449176590) (lf 1138823)) (node (lf 1946378251) (lf 3457359) (lf 1946378251) (lf 1946378251)) (node (lf 105015642742935) (lf 9298167903037351002136) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178546321) (lf 131955220676686) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 84122371432583) (lf 16980549875) (lf 1044928582776586282) (lf 84122371432583)) (node (lf 15369314469) (lf 3391869) (lf 15369314469) (lf 15369314469)) (node (lf 1144019871287689374) (lf 16107044892) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101272217) (lf 14966833312) (lf 15101272217) (lf 15101272217))) (node (node (lf 1171471) (lf 17114734785) (lf 936853187104210980) (lf 1171471)) (node (lf 7181131819) (lf 13690830883) (lf 7181131819) (lf 7181131819)) (node (lf 57729259970569) (lf 7527091331768779194412) (lf 57729259970569) (lf 57729259970569)) (node (lf 843877) (lf 882793497022201864) (lf 843877) (lf 843877))) (node (node (lf 3422773267) (lf 3326245) (lf 1062953978012991544) (lf 3422773267)) (node (lf 62126769446957) (lf 7600923328666862616592) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 9298077849736501100602) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807456308923179341512744) (lf 828750301762093068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 2483134469) (lf 140203907735759) (lf 936836693356052500) (lf 2483134469)) (node (lf 1279072873654419468) (lf 3473751) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1405158271937216536) (lf 918826688060915740) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 64327135043605) (lf 138553498501216) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 7379454313395251101828) (lf 1144050111280365750) (lf 1044932980823097394) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 9664225296) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581241) (lf 7822257243650597011486) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 104464745488422) (lf 1810587) (lf 1810587))) (node (node (lf 711647915559436422) (lf 3227907) (lf 7674638259462424887334) (lf 711647915559436422)) (node (lf 59926672416805) (lf 16107044899) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 112161729380396) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892515) (lf 7674593206973476683784) (lf 1892515) (lf 1892515))) (node (node (lf 10268876947) (lf 3195187) (lf 8781713156148537688168) (lf 10268876947)) (node (lf 1080969475564830864) (lf 139647641436176) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8191291231262545068174) (lf 7822320312737077985344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 6789167508031340363788) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1105927) (lf 62129722695729) (lf 8707800032884510294036) (lf 1105927)) (node (lf 88521357598865) (lf 3539297) (lf 88521357598865) (lf 88521357598865)) (node (lf 1414197357163397146) (lf 918836583665713180) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 679959) (lf 87970326142988) (lf 679959) (lf 679959))) (node (node (lf 13624270987) (lf 16846315707) (lf 1044949473497514064) (lf 13624270987)) (node (lf 31339370061833) (lf 11275624488) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 9298077834343338311710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369941) (lf 114361960751184) (lf 8389369941) (lf 8389369941))) (node (node (lf 10035389073414974177288) (lf 3408145) (lf 8781713119864653971494) (lf 10035389073414974177288)) (node (lf 15906250925) (lf 9297843639466133225488) (lf 15906250925) (lf 15906250925)) (node (lf 13893197963) (lf 138550008840236) (lf 13893197963) (lf 13893197963)) (node (lf 7852564517) (lf 8560117987306438590472) (lf 7852564517) (lf 7852564517))) (node (node (lf 3691175943) (lf 3522875) (lf 3691175943) (lf 3691175943)) (node (lf 1466533) (lf 9371720692151699734552) (lf 1466533) (lf 1466533)) (node (lf 62127843418185) (lf 9298113881832055013440) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1122313) (lf 16175177937) (lf 792724804620124198) (lf 1122313)) (node (lf 319523) (lf 3285391) (lf 319523) (lf 319523)) (node (lf 16980074669) (lf 1135017065582231580) (lf 16980074669) (lf 16980074669)) (node (lf 1826967) (lf 1004399483456716814) (lf 1826967) (lf 1826967))) (node (node (lf 81000834017453136398098442) (lf 2089087) (lf 6789167521225479897124) (lf 81000834017453136398098442)) (node (lf 128104984289445) (lf 12483584058) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 7379562412976084877352) (lf 5302198343) (lf 5302198343)) (node (lf 1843423) (lf 6124958618387998687240) (lf 1843423) (lf 1843423))) (node (node (lf 97316510998665) (lf 3391773) (lf 855781797546836016) (lf 97316510998665)) (node (lf 1360147563826987046) (lf 7379454313390888255504) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 100344827939109294114897932) (lf 113261912113206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927751) (lf 9003056017858387312648) (lf 7449927751) (lf 7449927751))) (node (node (lf 10330573028832560988168) (lf 3375433) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772796967) (lf 7822320290746845429784) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595533) (lf 9298239987019668127816) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823949) (lf 1098966279539032078) (lf 132507057823949) (lf 132507057823949))))) (node (node (node (node (lf 1204363) (lf 69826438324303) (lf 8781587005880947834894) (lf 1204363)) (node (lf 10671579283) (lf 3244369) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 139648178307096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906933904) (lf 8855446078252865290324) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 110512261111943) (lf 1135041812513980628) (lf 801737501433020464) (lf 110512261111943)) (node (lf 3691323431) (lf 3506557) (lf 3691323431) (lf 3691323431)) (node (lf 175926222979120) (lf 17046683676) (lf 175926222979120) (lf 175926222979120)) (node (lf 1007709) (lf 130856044986478) (lf 1007709) (lf 1007709))) (node (node (lf 43432789811215) (lf 16980385985) (lf 8560172045895129923620) (lf 43432789811215)) (node (lf 1053944578930204834) (lf 13825761358) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527523827993837576) (lf 9297978762848117375020) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 942183) (lf 1071944681372106760) (lf 942183) (lf 942183))) (node (node (lf 7748434236364146507923) (lf 3162411) (lf 8781695115361749106744) (lf 7748434236364146507923)) (node (lf 62125695639569) (lf 109960827043856) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644900102929465414) (lf 116560715481146) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789404873) (lf 1044923083876270092) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 4630814725) (lf 1144046262788374758) (lf 1098966279941685268) (lf 4630814725)) (node (lf 1288081172555055118) (lf 3391835) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 106115288719513) (lf 900814488306286620) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470204565) (lf 9372081028500401651824) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1138699) (lf 8389615723) (lf 1044936279357980728) (lf 1138699)) (node (lf 31339370061863) (lf 10201096216) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953526449) (lf 7527136360068471586846) (lf 12953526449) (lf 12953526449)) (node (lf 2056403) (lf 1004399485335765034) (lf 2056403) (lf 2056403))) (node (node (lf 927828394321764486) (lf 3318163) (lf 855785095410679846) (lf 927828394321764486)) (node (lf 11068532859376786292748) (lf 16912449571) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7969930299079227113608) (lf 8855364991469339918380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235077) (lf 3359031) (lf 117108257235077) (lf 117108257235077)) (node (lf 63225878470707) (lf 10200776728) (lf 63225878470707) (lf 63225878470707)) (node (lf 1712209) (lf 8855355995265201438784) (lf 1712209) (lf 1712209)) (node (lf 7449960523) (lf 8707628891700623392780) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 4764803079) (lf 13577312605488242360368) (lf 765702107344224292) (lf 4764803079)) (node (lf 123705863954577) (lf 3309923) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325099) (lf 1135009369000722460) (lf 12819325099) (lf 12819325099)) (node (lf 974871) (lf 1004399483322499084) (lf 974871) (lf 974871))) (node (node (lf 1155085) (lf 68727732084845) (lf 1062977066146562152) (lf 1155085)) (node (lf 89462576903014139050622984) (lf 954870334929666092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125908377215173) (lf 8855392005370522796062) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369885) (lf 130856850538606) (lf 8389369885) (lf 8389369885))) (node (node (lf 10035389090457605734408) (lf 3178773) (lf 855785095679115306) (lf 10035389090457605734408)) (node (lf 8707655931444491223180) (lf 864770297587531792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 102266795671606) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241477) (lf 1062953974791766024) (lf 15638241477) (lf 15638241477))) (node (node (lf 12282175639) (lf 3440961) (lf 12282175639) (lf 12282175639)) (node (lf 1515685) (lf 9297978751853001097240) (lf 1515685) (lf 1515685)) (node (lf 62127843418129) (lf 9298239982621621616704) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930661) (lf 9003074034455920082956) (lf 68727060930661) (lf 68727060930661)))) (node (node (node (lf 22541666164743) (lf 132506789224625) (lf 882796797167697958) (lf 22541666164743)) (node (lf 1368227) (lf 3482023) (lf 1368227) (lf 1368227)) (node (lf 138551351525548) (lf 13690830876) (lf 138551351525548) (lf 138551351525548)) (node (lf 9076798002143725928598) (lf 122606285127700) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 112709673787531) (lf 14093884496544902529118) (lf 8707628904894762926116) (lf 112709673787531)) (node (lf 128105521225897) (lf 12885426211) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302181895) (lf 8855337967672552390696) (lf 5302181895) (lf 5302181895)) (node (lf 1843297) (lf 8781289765007005958152) (lf 1843297) (lf 1843297))) (node (node (lf 97317584773257) (lf 3522845) (lf 8560118009296671146032) (lf 97317584773257)) (node (lf 4362477613) (lf 6715389541134645952528) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 9371900852629469298742) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257863) (lf 6272532573176966791180) (lf 15638257863) (lf 15638257863))) (node (node (lf 101715631349897) (lf 3539273) (lf 101715631349897) (lf 101715631349897)) (node (lf 65424633258023) (lf 112160387203096) (lf 65424633258023) (lf 65424633258023)) (node (lf 114912858284177) (lf 116561923440716) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057627309) (lf 7674584203072756809742) (lf 132507057627309) (lf 132507057627309)))))) (node (node (node (node (node (lf 155655) (lf 9298240007368016167084) (lf 8560036925811680657422) (lf 155655)) (node (lf 7969822190145161576596) (lf 3391821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437512781245968597014) (lf 9298086838244058185752) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 132505178579145) (lf 138552156323916) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 40134926082057) (lf 2007157) (lf 1098969579281874982) (lf 40134926082057)) (node (lf 10773096719422698307588) (lf 3309941) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 105015911309471) (lf 1135020364117164060) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510288969) (lf 122606553661476) (lf 6510288969) (lf 6510288969))) (node (node (lf 112711552835717) (lf 17114783935) (lf 7674638258362913259556) (lf 112711552835717)) (node (lf 8560118005452542083208) (lf 1135014321366990912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 116559507521576) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401457315920) (lf 738678308946083848) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7674566190327676371080) (lf 3490079) (lf 1062953977476120624) (lf 7674566190327676371080)) (node (lf 7583703081) (lf 9297933711458680799248) (lf 7583703081) (lf 7583703081)) (node (lf 121509793800333) (lf 7527136375461634375738) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 720657313635139596) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 7158066364012550996100) (lf 7449927759) (lf 747685509006147604) (lf 7158066364012550996100)) (node (lf 837756402512576650) (lf 3424597) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953558569) (lf 954849988058529820) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728707) (lf 9298239993616737894484) (lf 1728707) (lf 1728707))) (node (node (lf 110512261111941) (lf 8523800631) (lf 1044931881311469616) (lf 110512261111941)) (node (lf 127005875314855) (lf 3441023) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926222979120) (lf 94568603549726) (lf 175926222979120) (lf 175926222979120)) (node (lf 614427) (lf 1004399484933111844) (lf 614427) (lf 614427))) (node (node (lf 87420906365067) (lf 1144052859925168320) (lf 8781713118765142343716) (lf 87420906365067)) (node (lf 26941055131685) (lf 14228676692) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 102266124582956) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 855774098280972296) (lf 1925349) (lf 1925349))) (node (node (lf 15944596496389) (lf 3457325) (lf 1062977068159828072) (lf 15944596496389)) (node (lf 132503030833297) (lf 113259361976336) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967751) (lf 9298167921729048674362) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789159081) (lf 6493992581253686394892) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 10000375941) (lf 1974385) (lf 8560081965106489327636) (lf 10000375941)) (node (lf 105014166282383) (lf 3318163) (lf 105014166282383) (lf 105014166282383)) (node (lf 864792845495894168) (lf 11543085084) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002017000365523092) (lf 950356287525617672) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 5033517067) (lf 8255266875) (lf 127556100817000) (lf 5033517067)) (node (lf 57727112241161) (lf 548892) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 9298023791147809767454) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 122608298623024) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 44531361898509) (lf 3178761) (lf 1062953976805031974) (lf 44531361898509)) (node (lf 11611234469) (lf 17046986878) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349))) (node (node (lf 1677910035) (lf 3277113) (lf 1677910035) (lf 1677910035)) (node (lf 12550856883) (lf 86871619387416) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 8855365002464456196160) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 8707655913298387664908) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13355786375) (lf 132507192074417) (lf 882795697656070180) (lf 13355786375)) (node (lf 123708011454609) (lf 3309929) (lf 123708011454609) (lf 123708011454609)) (node (lf 16845856939) (lf 1080969471201902620) (lf 16845856939) (lf 16845856939)) (node (lf 2023641) (lf 1044951121422778380) (lf 2023641) (lf 2023641))) (node (node (lf 24740957921293) (lf 1711436585663037532) (lf 6272640672762163413028) (lf 24740957921293)) (node (lf 101716705222823) (lf 1144008874291871788) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907840311429) (lf 131951999451166) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353237) (lf 1099008066416705644) (lf 16980353237) (lf 16980353237))) (node (node (lf 88520417992841) (lf 3326229) (lf 8560172049193664806954) (lf 88520417992841)) (node (lf 7449485351) (lf 1134986279256293392) (lf 7449485351) (lf 7449485351)) (node (lf 59928820162573) (lf 9371810780636921724982) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547845) (lf 8781532959386884407304) (lf 16443547845) (lf 16443547845))) (node (node (lf 12282159239) (lf 3178821) (lf 12282159239) (lf 12282159239)) (node (lf 16443187349) (lf 9371783742546483036184) (lf 16443187349) (lf 16443187349)) (node (lf 101553901350691461298487368) (lf 112163608428616) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 68726792233005) (lf 765699907113009166) (lf 68726792233005) (lf 68726792233005))))) (node (node (node (node (lf 1204357) (lf 9298240007367613317292) (lf 8707628892800135020558) (lf 1204357)) (node (lf 1269787) (lf 3359055) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 9298113859841822457880) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579089) (lf 116562057658446) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 79791760605869319544422404) (lf 1675403390463279188) (lf 104465014456362) (lf 79791760605869319544422404)) (node (lf 10773348923200854310916) (lf 3187075) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864796144299327646) (lf 1144030862041055260) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14564368585) (lf 122606956314666) (lf 14564368585) (lf 14564368585))) (node (node (lf 918828891648401546) (lf 17114833121) (lf 8560118002699601379364) (lf 918828891648401546)) (node (lf 3959791659) (lf 13423108168) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 9372026945722454507560) (lf 1646665) (lf 1646665)) (node (lf 15101272225) (lf 801728703729385480) (lf 15101272225) (lf 15101272225))) (node (node (lf 7674638256168252833928) (lf 3227941) (lf 8707908134668730171440) (lf 7674638256168252833928)) (node (lf 35737416605737) (lf 9297996761853464100880) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117504253868195217548) (lf 7822320309438543102010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129453998121) (lf 765699906978791436) (lf 62129453998121) (lf 62129453998121)))) (node (node (node (lf 2483101701) (lf 132507192090831) (lf 828750302298963988) (lf 2483101701)) (node (lf 1279072873654468628) (lf 3359063) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11511056563710617518104) (lf 1144001175226662940) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 48933972254741) (lf 9372081013107238862932) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 110512261243017) (lf 17114783975) (lf 828760198708920370) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 1597475) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691323553) (lf 100066161770526) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810643) (lf 1062972118612672548) (lf 1810643) (lf 1810643))) (node (node (lf 113810124972175) (lf 3187075) (lf 6789194543922755797030) (lf 113810124972175)) (node (lf 59926403964965) (lf 15033720928) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 7600977387255553949740) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 6272640657369000624136) (lf 1925351) (lf 1925351))) (node (node (lf 10182728842672787832836) (lf 3457327) (lf 8781695121958818873412) (lf 10182728842672787832836)) (node (lf 864788446778294416) (lf 131951059927056) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405532717199) (lf 138550948364346) (lf 131405532717199) (lf 131405532717199)) (node (lf 1049465172316979368) (lf 8781388846397831544844) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13221666949) (lf 62129856913489) (lf 936853186030469140) (lf 13221666949)) (node (lf 8191210140627843104910) (lf 3473761) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1414162721943142426) (lf 954863182198259740) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 729111) (lf 936823495659749384) (lf 729111) (lf 729111))) (node (node (lf 13624254603) (lf 17114816755) (lf 1044942876427747396) (lf 13624254603)) (node (lf 31338833158153) (lf 10940039198) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 9371846796239801221150) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389402717) (lf 116011228921912) (lf 8389402717) (lf 8389402717))) (node (node (lf 44531361882121) (lf 3293453) (lf 8560226090190170095654) (lf 44531361882121)) (node (lf 11879686309) (lf 7084234350616960499728) (lf 11879686309) (lf 11879686309)) (node (lf 15772262603) (lf 131952938975276) (lf 15772262603) (lf 15772262603)) (node (lf 7315693637) (lf 7674647250169005228040) (lf 7315693637) (lf 7315693637))) (node (node (lf 2080563219) (lf 3391803) (lf 2080563219) (lf 2080563219)) (node (lf 16308986035) (lf 92369177608216) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412305) (lf 8265096213702441074752) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250155) (lf 1071961174314958860) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 11208417415) (lf 16175177961) (lf 1071946882005975076) (lf 11208417415)) (node (lf 8265006124671624741008) (lf 3309933) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581243) (lf 954873077803057180) (lf 1581243) (lf 1581243)) (node (lf 1728663) (lf 950349690858405902) (lf 1728663) (lf 1728663))) (node (node (lf 42334217805837) (lf 2072813) (lf 8560036937906308562980) (lf 42334217805837)) (node (lf 128104447402121) (lf 13087719478) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 94569274638376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778319) (lf 8559919828922833928200) (lf 778319) (lf 778319))) (node (node (lf 114909770817679) (lf 3473689) (lf 8781695107665167712298) (lf 114909770817679)) (node (lf 7449436175) (lf 86871082516496) (lf 7449436175) (lf 7449436175)) (node (lf 100344827885064449117683724) (lf 9298077847537477845046) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1892455) (lf 9002947931467330224136) (lf 1892455) (lf 1892455))) (node (node (lf 10330573011789929414664) (lf 3293509) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443023509) (lf 105563317338136) (lf 16443023509) (lf 16443023509)) (node (lf 101553901350691461164236816) (lf 116561655005256) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057873101) (lf 936836692953399310) (lf 132507057873101) (lf 132507057873101))))) (node (node (node (node (lf 1204359) (lf 69826572574799) (lf 8560172033800502018062) (lf 1204359)) (node (lf 3959660571) (lf 3490127) (lf 3959660571) (lf 3959660571)) (node (lf 135802505322663) (lf 131951596797976) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353681) (lf 9298239990318203011150) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 92918464454791) (lf 16443662549) (lf 1062942981286101034) (lf 92918464454791)) (node (lf 15369347237) (lf 3416479) (lf 15369347237) (lf 15369347237)) (node (lf 1144019871287656606) (lf 1135039055815114780) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14564270233) (lf 107762877620292) (lf 14564270233) (lf 14564270233))) (node (node (lf 43431850270731) (lf 17114603713) (lf 1044939578161299492) (lf 43431850270731)) (node (lf 90068884532266470469812234) (lf 13691543628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 7822239236948668891180) (lf 57729796874249) (lf 57729796874249)) (node (lf 876645) (lf 936836692550746120) (lf 876645) (lf 876645))) (node (node (lf 82814444134824463330082835) (lf 3162407) (lf 7674728341350577111096) (lf 82814444134824463330082835)) (node (lf 62125695672337) (lf 8855301925681393827856) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898083468) (lf 113262180548666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 104464343203852) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 4630618117) (lf 140203773485263) (lf 1044923084413141012) (lf 4630618117)) (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 954855485616750620) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632900) (lf 139653010145376) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 7379454317793297612932) (lf 2056315) (lf 104465953980472) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 13087408144) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953460897) (lf 102265185058846) (lf 12953460897) (lf 12953460897)) (node (lf 1827019) (lf 122608298541094) (lf 1827019) (lf 1827019))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 8560081975002093977638) (lf 7600770206283894702214)) (node (lf 59926672416781) (lf 16107462768) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 9298077842039919706156) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235091) (lf 3227955) (lf 9003083092232709718120) (lf 117108257235091)) (node (lf 8855301943827363070096) (lf 9372080975723843518480) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8781650092566125297806) (lf 8855337980866691924032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976939) (lf 855777397084340236) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1006706695) (lf 62129722499121) (lf 8781587009179482718228) (lf 1006706695)) (node (lf 106113677910169) (lf 3162467) (lf 106113677910169) (lf 106113677910169)) (node (lf 11585104749883086422042) (lf 954865381221548060) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778263) (lf 122606285062156) (lf 778263) (lf 778263))) (node (node (lf 11476885643) (lf 16846250171) (lf 1062963872007028816) (lf 11476885643)) (node (lf 57728186064937) (lf 13087604776) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 9371864810638310735902) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 122609506697296) (lf 6241820701) (lf 6241820701))) (node (node (lf 82209907429028706310520840) (lf 3457297) (lf 6789194546121779052586) (lf 82209907429028706310520840)) (node (lf 11611185293) (lf 711647907975233552) (lf 11611185293) (lf 11611185293)) (node (lf 8634004080183119200394) (lf 139649520484396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6778560549) (lf 8781478916191355863048) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268893331) (lf 3350935) (lf 10268893331) (lf 10268893331)) (node (lf 1466517) (lf 6863008534118911098904) (lf 1466517) (lf 1466517)) (node (lf 44535388905489) (lf 9371900858127027437632) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727060930667) (lf 8781587004781436207116) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 13745036271623) (lf 16175177905) (lf 801732003874881574) (lf 13745036271623)) (node (lf 352291) (lf 3375473) (lf 352291) (lf 352291)) (node (lf 1581229) (lf 1144024264971190300) (lf 1581229) (lf 1581229)) (node (lf 2023623) (lf 122608298344462) (lf 2023623) (lf 2023623))) (node (node (lf 81000834017453136196747268) (lf 1720444884832141406) (lf 855777398694952996) (lf 81000834017453136196747268)) (node (lf 128105521160357) (lf 12482797626) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912811079) (lf 105564391079976) (lf 6912811079) (lf 6912811079)) (node (lf 1827023) (lf 855762003652886536) (lf 1827023) (lf 1827023))) (node (node (lf 114908697043081) (lf 3440925) (lf 7674647272159237783600) (lf 114908697043081)) (node (lf 1360147563826954254) (lf 7600815242275805528080) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 130306155323595) (lf 9298086854736732602422) (lf 130306155323595) (lf 130306155323595)) (node (lf 6912794663) (lf 8781713103371979554824) (lf 6912794663) (lf 6912794663))) (node (node (lf 10330573028832560971784) (lf 3408201) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772796951) (lf 109961363914776) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912858316945) (lf 138551887888456) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057823917) (lf 6125057700878335901710) (lf 132507057823917) (lf 132507057823917))))) (node (node (node (node (lf 1335435) (lf 8523735147) (lf 8707908115977032499214) (lf 1335435)) (node (lf 10671579275) (lf 3293521) (lf 10671579275) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 9372080980121890029592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 123159530176596) (lf 696403) (lf 696403))) (node (node (lf 84122371432581) (lf 2023543) (lf 828759099197292592) (lf 84122371432581)) (node (lf 3691307015) (lf 3539325) (lf 3691307015) (lf 3691307015)) (node (lf 175926222979120) (lf 1144052852273938460) (lf 175926222979120) (lf 175926222979120)) (node (lf 761883) (lf 134154579869812) (lf 761883) (lf 761883))) (node (node (lf 5301739535) (lf 16175079617) (lf 8560226089090658467876) (lf 5301739535)) (node (lf 1053936882281627786) (lf 13826023502) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 9371765739143089799212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 942187) (lf 1098966279136378888) (lf 942187) (lf 942187))) (node (node (lf 1220629) (lf 3244331) (lf 1062957276950528068) (lf 1220629)) (node (lf 62126769446929) (lf 9298059812248247402512) (lf 62126769446929) (lf 62126769446929)) (node (lf 100948774286038799349235726) (lf 9298113878533520130106) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789404841) (lf 1062937482385784844) (lf 132506789404841) (lf 132506789404841)))) (node (node (node (lf 9463472261) (lf 1080995317913796814) (lf 6494001592850987663380) (lf 9463472261)) (node (lf 1288081172555022350) (lf 3440987) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 101717107875993) (lf 918828887084204060) (lf 101717107875993) (lf 101717107875993)) (node (lf 9003002018649834406084) (lf 139654889193596) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1006739467) (lf 8389615675) (lf 1062950677867495480) (lf 1006739467)) (node (lf 26940786663433) (lf 13087473688) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 7600923336363444011038) (lf 1597507) (lf 1597507)) (node (lf 1728667) (lf 122608298573866) (lf 1728667) (lf 1728667))) (node (node (lf 927828394254614662) (lf 3326211) (lf 7674674288259443916838) (lf 927828394254614662)) (node (lf 97318390292645) (lf 16912769148) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 113261241024556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990819) (lf 8560054936911655288840) (lf 1990819) (lf 1990819))) (node (node (lf 14295441557) (lf 3408183) (lf 14295441557) (lf 14295441557)) (node (lf 63225610002451) (lf 1134990677302804504) (lf 63225610002451) (lf 63225610002451)) (node (lf 44535523156041) (lf 112163071557696) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960491) (lf 8781415867995595816972) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 2617368583) (lf 13577312604388730732592) (lf 792723705108496420) (lf 2617368583)) (node (lf 123708011454623) (lf 3342691) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325083) (lf 1144016568389681180) (lf 12819325083) (lf 12819325083)) (node (lf 103367511432038938879508502) (lf 116011228561420) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 15944059559947) (lf 14020088513050675347548) (lf 1071984265401319528) (lf 15944059559947)) (node (lf 97318121824421) (lf 11543085091) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 116558836432926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 134155385421940) (lf 15101305045) (lf 15101305045))) (node (node (lf 79724190736521) (lf 3195157) (lf 8560118005998136262698) (lf 79724190736521)) (node (lf 3288686631) (lf 900799095143366672) (lf 3288686631) (lf 3288686631)) (node (lf 59928551710789) (lf 7379562420672666271798) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241445) (lf 1071961174046523400) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671546515) (lf 3473729) (lf 10671546515) (lf 10671546515)) (node (lf 1515669) (lf 7822257240352062128152) (lf 1515669) (lf 1515669)) (node (lf 62128917192777) (lf 9372026958916594040896) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930637) (lf 720657313769357326) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 13745036271621) (lf 16174948529) (lf 936839992696242214) (lf 13745036271621)) (node (lf 1400995) (lf 3506545) (lf 1400995) (lf 1400995)) (node (lf 106115691405471) (lf 1135019264605519900) (lf 106115691405471) (lf 106115691405471)) (node (lf 1777753) (lf 122608298393620) (lf 1777753) (lf 1777753))) (node (node (lf 112711552835723) (lf 17114816759) (lf 8781415881189735350308) (lf 112711552835723)) (node (lf 128104984289417) (lf 12886237248) (lf 128104984289417) (lf 128104984289417)) (node (lf 6912794631) (lf 109962437656616) (lf 6912794631) (lf 6912794631)) (node (lf 12986944728738600517712) (lf 720657313366704136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114909770817673) (lf 3359007) (lf 8707691961886615994416) (lf 114909770817673)) (node (lf 3288702993) (lf 6862963493724590800912) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257831) (lf 7674485122781442850828) (lf 15638257831) (lf 15638257831))) (node (node (lf 119307817394313) (lf 3244363) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437233557518980268054) (lf 9298077831044803428376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 132506252353743) (lf 123158993305676) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127590605) (lf 8560027918612425900046) (lf 139104127590605) (lf 139104127590605)))))))
set_option maxRecDepth 524288 in
private def p42640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa478184311e8e15e47b5833706563bb479e8049019a04441ea8f4f07d63dbc066827b1c9a394447586350af523ae2ac8f6b0e9a033413d8e4d1ca249b42c2857b9ec208362c3857b041a1f3c3638465063515e619283e91e0615e4776804907d60f547b78f4f127a203c2ac85891ec21d4c9368584901f0fa4781804907d63dbc49e8e4d1ca2044440788f311d646ea407c3eb1ede0f547a7888307ba498c15984311e8e203c40687c11eda21bc7b483090e8e223c913924d95062a44531493d8c5a18d47b084f1898e1624278458589821d4c31a84d48af30fa4781924d110e0c942188f4706523cf413d87c723aa3934728819f127a0f547a792751ec2161493f857892c32584545894c8b0b131c278880d24921b9c34786428af316142bc86c6a4ff1f1c13d8467063949f649789b3078549d60c98883064a13043a9863524da13542ac80ef101a236c93a493d88623d1c1948f3d064a09ec0068051127a0c847b08f4f089213043a9863504f2220c0c983c5136624bc4ae89e7036603bc26a526388623d1c13d9263064a48dc7b084c124fe0a640068029009201347768f0306520cdc79e8f6b127a1f1c19083eb1e9e11cc7b7880d0ea618d493e527fa4c60c9491b8f61098210c47a387430eca1da47b58f6f066e0cac7768f3d009203341f483d51e063d3c0888635007649f62ac926d09a925c654789b2928b07d44a28970a4f73db493cc909092149de3608592a4eb22440d992738a8a2a1a933d2671e6949c626384f0a4df01c433e526b93da2a1653a8a84a4c710c47a3827b07ba3d4c931804906ae0a643af8f6905ae33ba931c3d51e9e0fa478183eb1ede09ec776803324d648dc7b084c10ea618d493684d50ab2498c2b48f6b0eca1f1c14c880d001a11cc190526d910624e64f68939150a223a935c34724c549a603582aca4cf10c47a3827b06ce0d947b68ef901a6210a932c77f1ed1498e79e84311e8e486c1b0926300d63be2931cf3d08623d1c13d921b06c60ab43c18f6c94e325045384997951e265a930c7790f55497e53587ec94bf1c8c4a08a5e8f03132403685b10f02143292ec4631e79496e4238805921220f23e2c8050f871f0c3e286c6a4b3079c210493d80923bb400684311e8e09ec19b8f6b08c624f292bc8ef1019494e22d8f58a4a31f047b5443187d23c0c1a7827b08620b7c91b8f6124ae3d64929829900160ab4154877f07e610447b48f4f0e92064c1f58f6f0c6a220c92883c2a4a70fa478187691ede0d3c21882df246e1d7c29f89b50e861c942cb8f3d24ae3d8401d84c104f60aac156805500d63be40618f5908223d3c0c988830012223c929892c8b2f0b7c13d925505321c943938596a4af0b7c1a7827b04ee09e479e8f4f24aa0a64392872705560f1c18e525580160034156872f063d494e5478a80a4a326cc4978a81111d493e0c983c0886310c4926c3eb1edd492e4d98a8f1385492626380510ed613b2923c84710923db42589245921224a24dac62d0c6a3d844ccc4c700a21dac277496588d2210a49ec7c7064110c62188f34926706c42a2c93d12c910c621883d51e9d10c613a83e91e060d3c1ee8f530326220c1fa83c3136624bc5408431246e3d843a98635111d10c61a783dd1ea60fd413a888307d23c0c0c983c3136a24cc4cc89b3125e29844e182b305ea3da43a387730a8a10c43c9805f1e2e126c4238ef902da0eca921ca91136948fe13c82c507ea48fa920c0cd063d48fe2a280070785165e1568015063d16462cb86b10b2148f62a88592a477091c134523994de253e523894e93d72a2c4f5523784f601443b58298a46b0ecc919c4af1e2d48c6536922f9516263a916c75100720a3a915c7d101b20c8252dc36b1df124de49b8a5b0e4548a63e6831ea44f0b941f58f691ede21443a387710f25489636f868d0e25488e1ad880b90161c9c407522192a6487e551897e827b1b0c2c7413b8276005409e521d99de1e3c6964f3b86120c043af87a89def3cec77b836f1ebd486e79a8f4706be3cf290cc6f50d26184c38947b390f21ec63d987250f61485e43f83b4a42b1bd4312868d0cf9484e16082b51e55484637a85f30a9a16d28f3c6f723cd14be8858563220d148e29785230cf9483e3e6883e9cbf397c730867ca41b1f3c18f520b91ae23543a05209a3a6094c903c21f004d15163b982a28a7f1514332853ea40b241c24b47c98f961f2436352038d2e0822900c697041547fe525879b952e28923ccc79b0e2a1e628fec21f01b547ee36b863923f308b48fbca27151a25da8fac6d1045a1c048f9c97523e32a5c5254a178a9215b24a1c943142d47be22181bf041147b632e865711ed47ae37b85030a9a17c42da51e98dea17e48f3c5030b7147962a6858ca3c73cc47a082c51e91210e3e683229083210c3978840a3c325fc5518968a3bf22c424a51dd91ee476e4c38a531555476610b8452a3af1f44363420da3aa0c8423386c6840708343348202a3ab119406b83209437144c26885ef13d22a4450d47eb8f761faa8e9c1df043a094a8e8c8370271473e3ad87a8a39b0e7c2ee80e902b1472e379821123894726110824ca38f1bb434086cb0e0547160e9823aa3871bb43778e12a3831b342ed856ca37f3db47b5884d1e8d46f637685e50d121c1a8ddc0cb019e1b1a8dcc2730515) (q (ReplayFast.packedGroup 6 0x20b44188740a56b1bc495a52bb95462922932c6f124c94ae637d8481256f079412652b58e062924551926592fe2a8493252798dba49e2959c21f024e092a93fc6850c3e49fa958d1c7255f128452892ad94a62782955ca4925532a8c55052a7878e1072952ca49238d4a8e37888a711ed4a8624381e523914a7e3448702a53b23dc94dcaa1154627642505299903223e294bc8a725114a561c584a2a527140c2a15291952e2a52947c6f3043208ea946ca4b238d4a2e2908a25944a2a5c4fb4a27951a289a944c6f11172394447b9287952a2a5c552527f8c7607c493dca25152e25aa93cc6f11172394454a8a9713022a94932c23b0cba23da92dc63b24a7289c5468977045d47c68f88a94a46b07741035233910e238a912ca53130d486e8f9822e9edb2a5c4ba4f61a3963cf62508f3592fe3c0e55189d89df30774458841c9ca322e44714a898422472c4d9c22f133b25fc4c7caa312e5263637a92249263087c126492f8dca135c320492d819a48a23c3c7870f0a19f238ac27d0f0e1c52475c73b0e5e01941564805808e04422c5c971131516263ac87aa8af31d7429187ae896f09fc066834b064111a60b181088227044c496925302260f4c140820d1eb21044498892f08d20c8c77c8f3d06de3db43c182ab0b120c2a234c06b05160c2c154434d8f8e03341a6832085171dfc4754113841a3ca42bc8eed006a044c7ac828b04e612dc224846924363cf414380c11316263c5478a8b133a253418b87b50f761efc7b58f6d10c6162c2ac80f3028248d22c5c58b101112de1eb8f590952083479485791dda0a2c14082731c9a394478188051ed60ce4916898d131e2a445458a6314da26cc23e8f1711b623a447884b71e7a48ac18d87eb81ae1b1a25bc5791dda083479483390ea23d6414583d3076212dc3f58f69060e2124208927a9367044c43d8f611ed120167ac84a9051626ca2bcc28105163d649298a891e7a20147b6857901923be41b58f35082224ba402cf5905020a2c9298a891e7a12a41e9820d100a3cd41b58ef902c60ecc1d78867060d20167ac92530952104493c457985020a2c9298a891e7a201414581630af2002c08445799eb2058c2bc41139eb20f4c7a9820d1e520adc1688f3524663da2087c10f001a044a923c87b07613dbe43583b29ec30834794874b108e21ac3c987711ed9296e3e3831c93df21cc3ac877f05d61eaa4d9c8ef08f912de1d983b102da0bac77c836b1e690a2e7ac84b706823cf41a98eed01820c941068f2904e60d547b587bb006a1d441e98f5313de3da4168828b13162a3c4ce8317089212a4209898d1522298c4e281e907ae082434a8433248e0fcc3c984910ee226ca4f7ca5b06823cf41a98eed041a3ca401a83551ed61d4425b832507a63d4c1398e4d1ca23d6422d84a924663cd415b828b1326291c1b689ef1eda219c3bc841324b63d842b483d907ae3dbc2c28f02a4b71d7492d5233850210443bf82eb0555296e25b83d30cce19ec1eb820888270764209848e900b0dbc77c44b794b63cd425b806b2466201291dc77f05d649a2919c3d31ea60a041068f2905660b4493282ac900b0d4c776820d1e5200d41aa8f6b0ea20c94139828b13162a3c7ac83411e7a0d547b587bb064a0834794827306a63bb4060899d062e11245398a5b1e6a12dc0358281082212a415482b109220e8417587310ede1e0c47a8f6907a23db4424801d1056166409c44b794b63cd425b83411e7a3be41b78f591eda1e0c93f83a31009296e1a08f3d1eb2296c919923b1e2d4a1606a85ad026a4a0e034867ca50321ac25883b4896f12dc1a98eeca4ff0a0420882aa896f12dc1aa8f6a896f494c19283411e7a12dc39b828107a211dc78b8f5908223cd41b58ef9247705b491d44b7841a3ca43a880c1006a1ed4139828f1e2e262c25b8a8f133a0c5c22483c912623cd41b58f591df249f6123848ea4cf1a3c931c8ed0c85497636f8642a4b7148c3d4525181a60c7a920c4c10ad213522bcc5790269489e52389eea4370834794832d24b9162e39288048afb15f42c586c6a37f21ec3d54a89819a0c6a4dac77b0e8126ce4848f6c92cb141c0134941898218d4269493185021cbc39b82b1002e0f42497c281002a0074158873107a124b67a382811e6a0d9490d83671df23db47ac80d312c9203e347867c8e2b01c4157443192822a22106c9b50e3a1c54931880f05ca3da41068f3d04ee0acc1ea83e907d63d3c7818f6f032610c47ac83f312620f0c4d9892f14c22a044968798936b0f547a7843107e6083479e827707d20fac7818f6f0326220c93e9263101e0b947b48747056629845408797125b223c28789b48863203c1068f3d08623d1c13d892c927b1f044034931901e083479e84311e8e0d8c7b6878324c60b947b4885524a2496a112c2250446009a496c36306c23db477c878311d701ac158480f841a10c490d4347925a0022106cf5908ba499c2188f471eb211741a3820d24c609ec172831b063a033406987c70f9a3bb40c48ef9237e22040a28b828b131de443288048af724c40044579848e3c5a106c4311e8e09ec192820d0e4e1d947b5833706563bb49208f3c841b0c942188f4707d23c0c2bc8029006600ec7768f610af63dac195820d1e7915ee2c4880e841b09ec7268e51019a08340884579864a) (ReplayFast.packedGroup 6 0x2a344b6932f03e2351c0cf92628c8723dc32186951a99190e9e98d2b08e633bc7818aa1084a109c9cf8d571a9e346c1cd81dd0c86351c36b84a313b2276c5518a9724ca25d465392d104b24c0e0cf8206954334ac781821711ee4f4c67793031aae1bc44618d4d1a9e1bd4371839b094e4a744ec865d15464bd45508ca711f2096440b87130bf234fa981cd4d1aae1ec4461929d0cba4bd4653825927613c0e2398d2691ef4f4c695847319de4fb43488d271aae1bb446193030c9a1a0447b8d4515420e6c78153ef8bee16329f6cd2b0dfa11cc9cf49f9951a27e231cc61f03524b448fb8638a7d74e1c0fa53e9952e067c4ba92d0a7cf25b454689dd09414f66326929ca7a734ac2398cef27b224349e953e1a76a12729e9c67f27c21a4c9e953e594aa4b444bec9e512f94f869f092d31a4e35349f1c68d276e2f4c6968d47010e1b5c0d481ed259a4b429f0c67f0d2a4f4e6a693d31a4d4f66695847327b2243448c8d4d27bf349c5e98d5727bb1a2498152d3a76e2f4c9698d56a7b334ac239890d27b14f6e0ec8255015608129ecc919273f35346938d5726061a049cf53d795461bc455088f6a7ab109c9b653d39aae4c0e10b86d10dda230c9818702936f2a2c4db53d195462a849e7c8c325314f3646192a2a7971b4446193c9842e4ad695a864f0c9a47729e3c0e91f354b8e37d85030bfa4b8a9e2c6910c854f0e46193c18de223da9dfc103004d4ef630f8638a77703a411853b9a712129a9dbc42d17a549fe0d4927ea69f1bcc9a753b59eda276a9d9c9d909454ec66778d4f073648741d890a6a75f07f47a453ad89ea147a9d5ca0f12a54d5e36d9356a753098c90c53a7884e0e6c2525181899e46029d2c9b912770024523893aa6fb12249be53a38da20844982c6f326094e8638191c70cfe4e7e6a386439132190a914c27f24514e762a886c696fb2df40748d14a737067c11753998c3e067c31d51c58de64712976c50325d94e5e34b80ab031e063406481110096011c29e867904094e567b689549457294c515539382ba25664f28958a72301b409c4f399ee63cb415d8f38941f2a8c507538f807e04220fbc20507be082a0f6c1f70c9e07b29c6c9bd13b14e2e354869d045d4e260f89387a5f227729c2c5cf0da21bb42a4938112a6255c5518a7d141e293c2cf864b0e014e0e327864d080d18fe312863ea70303a42e28158925f18944974a7b94fa29ea9bfc1cd25f93ae675c867ca6fb0f1c9b2537b89ce014a9bcc0cd1f81499e31286e724cd4dde7a191310572440a9bac9d909494dce342932e8c8718943738642a6df076437d82550496082c103812726dd478e89b82db23c54dc637d824b20ea01ac154536f836a4d0a4d8c9e513614db61c184a6a6d70a7420353698bf6479a4d7ca7d135d4d9e0d4822ea5eb1bcc97a536588763be29b1c6250c853cd60e484a11e6a4a3a96dc6f30712046c96d84a2a6c34a444ed51dd8de2477294ec6f125394d7e0cf81eea6bb07040dc8026a6b71bec0f2822104a54d6633c867708394d5e074822ca6531534363441b8dda1b3c45c93288833106433d841aa6ab25ec5298a9ca3bb477411d535383ba4d463488206a4cb230c93252638c4a498a950c6fb25414d3e11d934d9e6a12929a5c5ab02754d2697784a2a68f1a4497052b78d6a1ab495b52a789124a9a9a2c0ab24014d0e04f8095004d4d0634b8206937f114c4df89cf952e273a99fc61f099e18da4decaa3137928be5518a2f0cbd4cf645588af0e813cf679e92dca6771aa4951533993ca278a99bcaa9142b29f450a53358ff2183c2c9533381063c42998c08303e94cbe0d481f0a5ef1bcc97b532d81d23e7a995c44104054ca647b92ab0e05472637d848b2391190e0df86429e073c0c2515327901642a294cc6f12531499610c92648dff1a1c2ef86fea64b04bc8f553238c521b1a3d6c77f0f594c8630185b8a63f22e4951531d810607ba98dc2111172263e117898f24c94c661179317931e2a82986c6fb26194c5637d84812626018412853138df6120495c8931043a009a97bc8b925ee4712988c6870bc21c02987c6730cf64c3623f91c8a6172a8c55092a2a53f1b4494f530991864c0a962c9d913c22a8c529897f14a24b1411d53078de220641c584a313b22a8c4bf8aa10476197447d525d8c4a4972981c6f126054c1694f81c914aa08ec4c4c9e513114c0e5248a511546294c4e68aa113c2115447c930186c6128a97fc6e10c1a1c4a4e0ca8d13814bf63688689253e4bee0f88a4d25f32a344b652f7a3b64a8a97acf3d04752a5654b8a9511c94bce45c929aa5e327644f08aa314a625fc528823b0d3e1c0a94dd29b25454bbe7818aa0a5a71bc436892d2a5db20d42d952bba57625fa975c8d1119e1d02974c01d02214b9e31488cf1109261e4c392ada55a128a972c6f911a6122c48552e3825e16d2970c6250dca190a96fc6250c8518fe26b863ea5bb074c94748578d9e1bb44ec8a491526128c382885711c94b6e4f0922504794b662a38594a5af189431f52d594a62942969c689255e1c0a968c217045d4b3e11792cd9eda25aa965c211039226cc11d51e1a3c207c205dc1c9251d02e605c800b01754b261c484a2a58f1bcc08d823ea58b193c38152c393ca2952960c38b0949496e0d4861f24b54afe45f88e2a57b))) (q (ReplayFast.packedGroup 6 0x184059547b954e07345005479942a2612a3bc8b911f951d6022803f0b2151ce36d8f6d140e08b4a38c6a70ad951be1c68fc4a8db011c084546b8a9e1d02a34c8ad07962212a33c6a511f9519635493c0a677487c954933b2389518e3a08553105e16caa30c22104a5517e398889ca85b0784a16520981a648a2509c98314264822a2ec65b0a3525b6443896ca8b71f242d78556a8b315442c7545789ea167a51dc7931476298aa2ac04509d5514e92a80b2a8a30e340ad544f8a9e1b1aa26c3ab015a1e9c0c7818d0a7e012ca25c0c90221484e0f39212a893489411f54478392084411c51ffa3fe18daa22c6d10e060844a21ca49243e08e2a20c4cf277a15ac5048a28a87f168c99b88f8a87b4ef43cd8a7f94961c02512c6d3099e28949de4943928629faa1dc1df004d50e645c93c0a86f092c1108490a86b4e2c47154338fbe216aa18ca9911c550be44c8646a85b0f240ce542b8ece13b2829c4cf20a550a62a685b2a84f206c2d154258a92167aa11c1df0339508649d8a3ca83f21242ce541d8d1e4b7aa0dc6dd257d5066224847ca82f059c0508a8aa4b30a9492c54158a921672a02c6d1281d4fd61e38418a6431a94472531b809e13b2962d2c501e54c562a685b4a627206447d5311817e4bf61a389c2a5e3205c2ce52ed91724a62274c75d09d14b2e14a829324e14b1649a894ca4b7067c970525580820114320524f80ce19f2920c5030a7948b60cf8644a427078401352098dde5012902c69127e9286e2608a1aa3f7079498951f583ca4c528f7c6dd26352a8e37692fc952f1bb49784a918de64b2a547c6d724b52a3637692c495171bec9044a838c3e47ea53ec6ed23e929d6453936a94e712c49024a698bf64bb252ec6f72641296e376931094b31b747284a5784fe296a529c74f2481291e15f9212948b09e49274a4384fe4952139c2732459279634891ee847b1bcc11e47078dda1c1a1e1c27907850f1613c83c4878309e41e0431784ee0c5a268c4c109a1134e26084d289ab130426a428984e60a22147c273051d167e377859e8c77187c31d46378c3e18da382c6ed0e0908e63798238847f1bcc11f48f98de223e247ec6f111f9169637785a48b471bbc2d1459d8dde16722d0c6ef0b410a36139828c850f09cc14349ab93ca26aa4eac9e513a928d65298a3493ff294c4ff497b94a625ea4fdca5313f524d6545893494772a4451d457b952215ea519ca91150527a654889e892bf2a444af4a0994fa28224d3ca7d134d255e53e895694032a34500499b951a266a518ca971461281e54b8a06934b2a5c4d249d7954628ca0cbcaa3032d273655189cc935b2a8c4d6493f93ae24fa520c9d714d128864eb8a2093e3275c4f8454b948e152a280ca470a01287e5238a1e9293291c4a449c794ea271a4b1ca7512c51c8e5478722868f2a3c1a34a3f951e29ca391ca570e4528f652e87229477296439146ab948a1aaa51cca410d5528de51f86aa946b290c3554a3394761aaa518ca3d0d55197e51a865e940728e432f4a019466197a4ffca370cbd27ce518865e8a9728042a5495b93fe152a49fca030a9514064f98500832f256c0cb4009927e002249ac9350011504e461821923b950463b982a384ea0a8a37fc6ed0dfd08ee379823aa81f1a24380c6ed0e0118fe34786e50c7d50360ec824c91f71bc447d52ff8dea4bfa9edc69727b524c637d89308b0b00ec2c2428b84fa0a2a928c27f24a149a613e9268925b09fc49653ed8f06483a906c27f2419210e13f884289d3131c27444ef898e13ba442c6291109475613f91d4833b18ac0ce429984f60a62157c27d055d0ac613e82b0863709fc18d47138dea1c4a156c27d05590aae13e82aa855309f415446478c4a191a320c6250c81191631286448aaf132c2ab44eb898e13aa276c4c709d916d637b85b48a1b1324286432384fe0c8a18ec27f06390c8613f8320863f09fc18f45b78dee16da2d9c6f70b6516e637b85b88b771bdc2dd490b8df2242a794c20d1e513d3e0898f4e87a30a041e842518df60942125c6fb0495093637d824c849f1bec127535b8d264fb2973c48726b548ee45592e6869b09fc1a6522b84fa48ea2cbc27f24550cfe19f8596a3a71bec8e9540b808a163a780c6351e01094e37d82528a3b1e2428e54098fbe42faa03c5050cf9501611c86a70b3d500e2a4856aa80315342c953ff807e02c29fec48d256d4fee37b93f98a0619f29fbc9cf13014fd6103820b036e4d0a959c6fb25654fce24381e508394fc62a380dd0b254fb637a86e10c0a1c4a9bfc6ed08564dfa9f1c6dd25a14f7e10892f6a7a72a74505ca5314154ede5158a9c944b289428c529f8dda4a7a9d8c127274304ac013539f8c260ec49cb497f954625fc8e2532f83b24722381c6ed0e054b4e96781eca587096410352ad84b24a82550c6fd1249278e21d81bf26a5190e32189e31541499637981c90475498e36b8a5183524b424f1ca5127a634ac67789e31a9d3c0e2e393ac93c74edc376839b094e2f4c4f192c3253d294669593d30c862944550c90f1a99294667786ed0da2353c1cd93a111ef4ab45284643a7a634ac2398cef0c8623da4bad2f903e923de47b92d31a4e353434993e291ef4f7c6938d4d11ee355a4b6c19f25bd23de37193b71186353c5e9839b093a4a744ee865d0c9a) (q (ReplayFast.packedGroup 6 0x1e0c9344287806a0a1a7adc6f70df6034c035813e8803100416882cf1eb5100688b82db1e4d0ffe200865d07fd588601791b8ac3f01c403585b4868b1f1c1a29250ac3b48c43f6561b806a46e2b0cd24909da011418556178a5a4922b0ac08d13e2252ab09c69504c64bfab08c82911f1583e27a85c70b3d583640d960b8b9a1682b04c69504ca081aaf8c06303f257c2419c8330a1216cab03c6e50a9a17d43fa84e30b195816299875d008a13ba0aac5c502a9580e34385c70e0158060cd80d1004d57fe1b48371226957f63438706abf701acade55f98c96196c38092bb047557de0f2848104b60942afacaa91556285496a859d0c961c02a4dc81725e2229ca4d55db8da24abc381554f8d0e177caa750dfa1c642ac42a90de86930d2402481109e47004400f81089e433c8c16682c105b23c82791cf2305a60aec7984f23abb63c8aaf9c29d2289487690e8d4eabe3010405b55ef8016005c0e155ed844e1b1aaf5c01900364cf261dc76505312df65be8c3aabd3256452a55e784ae0932af2c0e902b95546aa88980abc7316c0738b8cabc325ac7b6822aabb347cc1184a7f9eda29fa8eac30f2bb11f362cb87cd23aa1b1a89cd139065e43a2aefc7cd063957761979038abb70b1c87455d986f643caaebd1bb2b4e0422a5cc6db01de08ca11ac783297108ae115869f0469574e18795d2abab168434d8700aba70dfc84455d18f4e556aae7c6cd0e01573624295a4ab971b342ec8700ab93221c31f55c794ce1e52ae2c04d0c8d570e02680510c8157063998739107d56fe393883eab7b0ac44578783121554ae26b9574880b54ac381427584ea09e4202549f930203a436d949eab771a942ce55b9899a1482adbc3971f2156d696693e2aa2f545c8e555b38c2a1e9c2a155b1a3a656c41298a8b0d86142c2da55b18cf2078c2da95af8aaa009aad6c6c304a524be347892eab57067401355a986ca4212ad3c04700961902a4bc82909ea1524a4b55a583be4ec4903c1df04a2093c0f19206ab47028404b8026ab43032409c559f8d121c0aacec7952b3729044ca559984225462acbc221049d565690f91caaa3354648e255938a1604b42da5591866a43daabac0ad2ae9077e10e81df0499563e30a818ea8470874a11558d88fe093aac5c94914cd513630a944cab13292c94f55878b8255862a485a0a9c71a4ca715441839a5582a1dc1e328754bc62ea854909ea4bc2a0fc5d50a92507ca2051e183521a1410891e0ab0b20a47f94e1190363842ac1c6930c26150a93fc6d7039a49faac0c7d511c955fe1089264aafb1f7c45f88e4aa5f54bc11c557b946a2a728f0c1d323c24712abcd22f129955de3f388e4aaeb1e9c30a853eaae707248f09264aae3229c5ed556f8d3a1c0a29ac1d3039a2f1a293c5350a4e19f2ab6c6990efb1df43bd867ca5171754945556b981a1a2470f554faa9e1c020f8c1cd03e155a626793bcaacf4edc72855658fce133c8cf55638daa1b646fe5561839232baaafc2170dba08c2aaecf791de205347f4555b8a0617ec2a155598bca1c12aabc1d3152e1282aaac0af087e07749005553937629c43f655519eda08c2967d2cf03dd553e9eb8a48aa9b25ec4e9528d9eda4a32aa5c6e90ff21632551c1a9154555263bf82b0aa8f506caa2d2911301550e00680b2aa83275c4b9553f8d065102a9ec4f5293154ee48b8d56801327c4004409d813a009a4adc93712b554e652f8077001154de2378d26a43706a436b821124364a7aa9acf6d045d54ce8f9929eaa6308448e2921f14924a7aa97d4790b4554b6066831eaa574cec52455298bea16da9ffc06527fd549e26586c6aa4b049411c5523810a056aa90c0dd2a3f13342c7551d8d961c02a8dc8350b65546695d91c6aa2f476c47d5515871a046c0ad5513914e106aa88d21f25b9543e33d8252aa1b1f4406c831eaa17086411e47a58432230c95a47a18f421e943a05509947a489c26855078f4a136429d54a3823a528c2d055058d4e15c20aac11d02a9540e08e8238aa031f7c61f54ff907220dc3a054fd804e53ee10f8131049553e640b88b9255223e2a7bc211047553d6286867ca9e7074ca0954f19526237aa77c11d28ad53b645f89d6a9d71f542668594a9d325cc90f8a0f294f529c11c54e7a70221342b84fd1899e3f42a72c11b0479538e3d386110a85538622989d593aa2a7aa6fc5510b29537696a8702a9b7076c05a54d981920422a6bc8d3121553560ee820aa9a7140c2d954359eda4a44a1a54d18d4a15c2a67c211045d533696a8704a99715244eb54c9809613aaa63c67b040d53163618592a9871d9c27754c189ea5052a5fc6cb0d02174c267943ca97b04b401354bb89de1d8c2c954b980d60ac2a5bc5f523c9497e391925ea96b29843c954b38152080aa58c6650cf20822a57c93f001152b63b59270a95719ec1054a4f942a293aa54c1d90415529e32d859ea94b205c2d185a10cb6528e353823890131f0440454a180ca0c0aa4fcf6d04595276246824ca937285455488faa517133c369928b2779526637881cd114e27fc55588fca92f1674a4ad33711f9524e92a830a94274be4509549181920432a47c9f90a3d52364fc851aa9170794458848d08395226266819f0c81521e32d81f4a90b03742ca54839162123448554818ae251fe5048978a8fb) (ReplayFast.packedGroup 6 0x184c29d853d015a1eaa76dcedb1e720b1c16990f09f8318247634f5b898e1a440df86409e6b23643634f218d062c9a773c4cf23593b8e41e85b29dbf20f42dd4edd85e60a6276dcf7322a60ae48924eb78c2a3b1a523cf211d6e291c87782cb1e6d3b6610c8ed7a7823b4632e823a9d97183c7654ecd9d9a458419a91569d9b0c9c197917e9d4f1be431384c9162722c47534b0d8bea3b2a585cb0b0b82174c5864b0b9626171c5854ecb898e132caa54ec7898e132405586970a793af63018ebc9d7f3f047e4832b1f693af626584c92a353ade7908f4922120ae489b4eaf8d965764a8e4eab85ea249a753c1dd0cf93a6e0f284209d2b0e048ad4e7f825215542da4e7989ea1b6c34584cf03524ef45128a23141e507a73bc5dd286539d636f86408c7b039c0748ca288a318f4277444f88a21aa42274a8f8d0a2a3a473c3971ce12386470869d11cd39c63f0885a9cd74a7c95593cc9cc31c1495d823c9cbf1a7435493049cb313bc2c64e5794965472724c00b001a04fa61dcd3f1052355a278cde3105237221a2c31b063a0034278426f868a09ba35bc58b07891ab60ba93fe8ceb1cbc18f4673ab361e4a190c27f06421ce40134671809230ea278c727053109be137849b0ce2395c0f4867507d20fb40df96371da23aac356867309e2050474a817302c2392473b802f0d6d13c63a187570eaa1d447718ee7009613c272bc49b0dea1bec13596769ca7033418d4673acde19ca493c75f0f8f012414c46739d563b1c16786731c9119d637a86750df6198cb3482068ce3109424d963d0df21bec33887c7092610ec37d8bd3194e3cd469347c78ce20f841e983df07ba126cb1e86f50df63aac73f8ecd1dbe00e40c98755051e26444b18e951d4e09ac23e81e90c8606ba338c3dd04de58dc75586711d8e1ab40bc8e948d5b126cb2646738936598a338c335064e3b6c1a68ebe850f01940c3426f89360a1c33886ad124e09bc73a83371ca639e2137c9270d5a19cc338826f09361f1c72b4e538df21bd47294e5789361be437a8ec7066e3b6c729c8ef12491f1eb1e8e590dea19d437d86630f8d249e35686730ce209bc143849b2c7a1bd433a86fb0cc6394c7308e590f8f0fa4135964104d91ab633982870dee1bec3568ea31ca51ab633986f70df63a8c339867104de0a1c24d86f50df61ab4b14826c8d5b58f47358ed71ce119ce338849b2c7a395c4938e93066e0ca474a8e9b0f8e3a3a338c49b2cf21bdc37d86711d460a1c24d86728ce309bc143849b0ce219ce3568e768ce3126c33886ad1d8d19c637b86fb0ce2059c09d467189361ab424d86f50cea1bec33196272c7a59cc67786730cea0fa41eb8f5b0602107475f823506c63b721a2c49b2cf909be143967f1cee0f74b3f849b2c7a19c433986750cc659ec1378e5f1d5639247538eaf19de0ce419683331db63afc1a28ec69d5f0b4c16582b91db23b1c9158eb69d4f126cb274ea382da04ea739c40b092d39ae19c832d1cf21f1c7394e5d8efe0aaa72dc883078909be37a86fb03fa059c1374e599cb2396c753833706523abc3e38ea29cb70ce4199832d1d961f1c75e4e599cba396419a83271cd6396c3e3c7c708ba0c72143c49b0df21bd449282872cf6126cb1886f50df609b41358141088658f433886730cea198c1ee88ef1db6397c7558751017e0ce4b3656318df21bd437d9630ad0f005418f566d806a190cb3656858efe102c15546b78d6e0a3276bc6f50cea1bec33183e91dad5a0e3ad87ae8d5b1be437a86ad12490a1eb3d82872cff1bec37c849b2cfa1252b3ac473124958de24d9636accb1d7c17c964380860a62b1cc2ef2cc93b5e135963904111ab637c86fb2ce90a1e730967f09361be437a89251d8e0514b21963d0dea1bec477826b1db607a419b86ad2ce63924b418287005e1ade02b968513251ab676d86f50df609ac35b86ad02fe02a476b85930c86159c61f567f893659fcb21568592920222b3fc17d093658a4b3f96838dea19d437d866304d608241f48eaaacff05f40a0849b0dea1bec01a826b03d23b4472482cf00ae0224b3f8286ad030234b3fc949132558a60be849b0dea19d437d86632c4e0fa4b1488ef1db60ce4755567d88e658a2493c9271d2959ee24d9679ac5211ccb3bd6371d29249eb1e86f90df6249cb3ac4730929249e37c86f508fa249c22e88771d1e0cc474d56739d8e3b4416a8e48ace303fc013566f9da20b24755566dac8a0a3ab35cec71da20b5c76c566984da05cc10456678822102c1f856658efe01941575663ac723a52b30c3d50839597e3c182aaacbb01ac1544c8390522064641565b8f6e1fb2b2cc0650559595e03282a8acab0194b29c77f0559594602b808c9eb7034c7ad562387921072a79c8a729e53d6e37b86fb1eb60c040b39622ac9f1bd437d844304d55936b218e94ac9757d447c4db58d0e36d2b24c4390839591e3aa888311195916abc80f0ac871bd437d826ca56b22e495a564182ce0822b1fc2172612471a9e4c6dd117e4f22b1ec47b08ee58a2b1dc2e900ca1e0c15656398dea1bec0be826cac6f1be437d8494ac6b016c1515631ac62125ab19c7710f2958c621d826aac5f10ec10547f38fe61d02b16c869108158ae0698842ac531be437a8924ac4f0824135551d8d025472b12c56319f5588e0308136a22f)))) (q (q (ReplayFast.packedGroup 6 0x5dee1cf84a2aef31b8430587129a331f9c3ef8d18a46b10ec91a4719878a1c641474933926626e2bbbc39309455dd647a8922aee7206c42e577188724a9abb7c0e704615db6211843924d15dae24d8922aed30e542535767815a063aae1c06b0269137e26f92552b4e570c0294987930e08eabb2c7df0dba03a42ee82312d2725e44be8a09153e5a4abb1c471063e11b2a60c5bf29815d86092838b2c4d2d461c4838b16a151fe2a4947f0ad95d7e37087130c16248abaec66b0d8d5d6e36a92beaeb30da411e5757951a4a52baac8bf26c2238ab20c6e10be65904a14539d873e0474b135213a42608949ce57538be61c4aba8c61313195d3e27191aca91b5234526572f8d9e1c0a4a1d72f1255217642e89430b455d361c5934eae974ce451657499492292c7b6929104621b644eb97478ac22392ba2c7e701d65344b915743893624aa2b5c6d911ca1a942b55741a6aa08c2b9fc4cd2e2153a608e854929d208c2b9ec7810cf94b6e10892daae770d8422a573994f625e2a40c0e929024eeaa12c5c128495cde41a972cae6b2564516573385220c2ab98c7a70615501e4599406ae5f2494434972d91621224a6b480f8df20774458843b101e1494901572b83ba10fc10457298a0617f4b3c572783ba02bc21f9202ae4b10fca5957238db255dab90c37d093d5c7e1cf84a6ae3b171450b571b87120562b4cd20b0d8d195608e85490db21bcc10c88bf047a5a644c0865514615c66aa292dc8ae74f4c2b95705ae0a15caa77c5d70a9253bab8bc7df0fc62e1a92ec68d24b95c5634985030bf214f24b2c4c912c95c4e4a9815aae23067c73a570fa43e02eab86c9dd09495c2e9108158ad331bcc2a4811d0b8a5a6411c865114622602b84ceed0e223ba2b83c6012b255c16266888723595c0e3d38880ae0318044c656ff8eb21ea22bac43905220e842ba56fd8a92024ab7dc6d90fce128497a96f993b61aa454a412d825a009ab5cc8bf0db25ae2b7bca0f0b49479e2fe91e6adeb489c269412da4260a9404b812d0a1601cab79c549141e275cb78c65128295afe41a96beaddf1c9c3fb832306b95bb63c382aeadd71ccc39e88b52d111cd639687350f515ba639587330f515b9e3be87a885170c04145830a9dbf1ccc264873909963b7ab72c0c92dc7018409a558f8156563ab70d2a911f55b7e02894acadbb133c867445984ee09e422c4e95861e1f8c74a56db819204d2b6cc7270e522362b6bc2a9055601bc3c356d58d1a4974a158e7489db14b492a84ec8d374aa4a6740d981b20c8a2bac097054a0c022b7c56f0d3615d28e7c30b06021dfc8e756d38fbe4662b68c8cf0d8d5b3e3f38d52ad9b199c334841cab8f19a4333841f20a2571ab65c9cd08a542feb6290bead931c9c39b889cad8f1da41a887c6ad8b40e40f58f1aad5f0c0cb57830aa31f0e448c74dad917e22e46d646638cc61b1ab61c391230d53b637994ecabeb15242e088292bea23eaa5ec5c12b9d04a609494bcad83537454e56bf8c0616dab5ec6f70a06203aae3c2a5004d130e26195c6a943528418556bba3e24afab5cd6bb061e5ae2b5dc8bf2aed1fc63f88740a943528405956b993aa1152b5bc7e701d615c2b5ac12f049d5ace2818e7ead63019405a51ff8ba6133c8ff8700ad5f019415856ad861e1152b55c6cd2b3d5aa6354823cad4f495410254138392504ab52c21925b55a8e40d969f1286216ab50c5dd10365a7c4a18e76ad3f206cab05361a6c2128ab4ec00b001a04d2b4dc6930bf24a4a9a6d34d047d5a662a4811d047251e6a3c859ead2f0e6c1ca8ceead2b0e4c2535693a9a223928ccd199217d534634e94d0ad2322cc2849214813b1e8434985f90a0614ec2a1804501395a3e3ef88e0a3331c448cc568d8432589a3cfc79f0f464baab45c43905220c02b44c4c90c4e19f207dc0fb0202009a965d2cb06150f361e6819cacff1c9c39787ae833b075c0ce567d8cc219bc10354c78cce531a828c28104fa107a7c4d0510ad23e22b3dc50700e559e62a1853d0eba49c2b3bc061007e02d2049c61f0da628c2048c1bf2cd900060488001012558be0ee962eace7205c99bc8fb266e5582a76c21929d959be0ee80a9087e082ab36c443296559a60ed809b0409598e05784430405593e34985f90e2532963ef87e719495936128824f0cd21ad438956418cca1c4ab1ec6010e26199433485b50d86092aab4c6d32ad158de3688404aafb1b64abe53bb8db64eea945c683251528963418a24a99f229c989493f8da2533a0cbc623032d152e262854a8a03131449f44c38986140293cc21124f129ce20b8a7288a31d9c22846ad85d21ab2af3c1d92bcd0d260668348a93b034c18d543d83ca5272534c6f914d1294e01b8a52a61b1a04365943ca47707649864e758d1a39d21e7c3cf2475115e1dc8457061a0f541ae5631887a0774b0455bb902e56ec47c562988a6274c4e79225154a3b62b13c987047956be2dc85b70a1656ba986c2572619203e312880eab37171c27a859ca8b71b1c06a945aa54f22c4953450d80ce1494286554b84421bec46686e90d8d5146110824aa867020ca28541f84aa076410592b326854ffe2a4960ea60b183c2c752aba522237a8d6c68d0dbe4b5a771c4cb0e72132439986011dc5454e26384cb0dc218342c64f39898e1324399872b0d26) (q (ReplayFast.packedGroup 6 0x145c4298794b14b034c19158a38b9e617aafdd35d24b9147e327865b0a3d56f6ade95fb03c6094a9b1c69126c5137e34784deb14308740ce5843949229544e6933908a612841dc9842a7af22e41088987094619749eb589fa6fa09a2c4eca0f2552519ac4dc8b911f2476c93258998daa5752c4bc6dd1eda4a449f1914d257d5f5e4b98a9327c6506c8a6c19f2fad43c68e391f1283540262d985b70a1604d201bc3dd0e9e15a401b90090f6e1fb45368a6f245e253c07980bf051e3fda804c74f0ad200dc804894d12a248bc538828f0fda1edc8785009a29a402401b8569017e03cac4ad101221e0b048755893a0be418c16b906ab123624416682c92179624685382d1213d623e83890250c6a419aa7ac78729e9623645384068f9f1f3c18e588b8d9a176c38258898dde1b34a6558878a92171408f85a1310b4eac9c0543784b20764a1b987aa867178ca1958839162242aa33c5a30b421964a33530191f24c0422a5881825e58f412e86b10d6a16d4c3fc679049561f621e9344af9b0d9c2525495847e08f432d865d0d4e1aa4a4a85a4a9cf15242e2811d0db603a410882392f9a26044c28a0712ae539ac3dc1d904b20942c3cc02b0e8a15a4c3bc51509a161d625c909eb0e75334a675871a6924c7ac37c1d330db08444c3536fa6de0874a0f586b84c259bac34c06505d20ab2c33c25703ba10f490080a523e961963688702b0c7043c996586183ce1072aeac1a9152147b6954921f23d9528e507921f2945548e1cc95228c972614aea8a150c96168ac2fc6cf0e096176948969f8d9e60aab3bc5c32d3d58f612e963caad31a0cab4566982be59da3e8c6972cd103663e880d8a4eb00dc93a55d78c4a575a95ac6cf2569525e2df9496943700c450d4e798b8639e2c2dc5e11be561662a787d2b0af1b3cb5d972eb0ab1b3cc174ed784324aa490f88c31dad404e40d9012ad53205c76856998df25a62963d21f2d524b1ac29d2992d53046cb5457cd823a5f342d051ed847a08fc35491ecb0a31784afe556f90f221bc2c853d7a7ae2762768d21f255223e447d86a91da12a5e4ec89e1152e4aa496a956f23d94b1e954921f23da4b1ac27c8b911c9613621384a4b0975e4c44655bb91f61964add483d907a5842a24c6890852555a41ecaab024a51223e4c7c9107929d62158a749cbf0204c2544058d12072445384051cbe1a7c8ee54cda99a2aaac25c42b03e928f6444888b147961260e4823eb047110cc11571b82365c6ab59c5fd2d65611e21c830ab08b0e140ad5843884a1072c20c1c92e991ffe3ff94feb07f1a5c9fd55278c4e549ac1ec37d094560ee41a9528b0731ff42c95837a46e1dacb9384eeb06b179438356e1adc2292230ec5950b22153430e58338136480ac18c54d0b6d60be8f888e4b05b258c4f6575d8a9a5d742dd582b917e60a63f088e4b04f15342fa8592b04b0e4c1cc8ceeb04702bc901582180ea0822c0fc7a70a7554a62a69528ac0f189437b854d0bea20ccb0353298dee4ca2c0ec4e50c814c8e37b854d0bea20cca5b87f50fde4c8aa52c11d2949606e4f48a62a9470474a51865b0b45606608d943290bf1f841cb885eb02f0864a7245f18a9a17c4a6956998a9a20e49915607ac0e5a62991c74124164c8aa53c549023a529aaeac985243e285452495d4aa3715342fa951ab02b15345345813906a56ba99ac6e9266952362e3948d2c05447e7b4911f0572453ac00d80115495e5e2219796b023142433e580fa3b608e2c06c6792cf2013c29e55f58d9a57d2a55c6672955075e0eb81b50409602e0d4863ab01317242ce57df81ba5f7ac03d1bb0221601696f86470d1e4922c01c4e50c8d60064e78454afff00bc3a8828caffb4a74bfdd7dd09415fe640c90aaafef24242db4451809e1142bfac39509455fce19c90a8afe32a3425157ef8bbe1c1abf6c76b09dd5fae37e8928a8571904a1592deaefb53744f048038dd20414401977cafd3276c25343cd836a0f32bf3c0d503095f9634b81bd09bd4e6e9cd92deafc7084411857e1850209f421157df830a063c08a85bd0b3d5f764ed8f6d27155f6e1be8642afb3226492e57d7910e4972bead59304495f06be09344afa713d42df851aafa31d8c3b092d6af9f011c0e157cd9432262411c57bb8b9213d409297baaf971b743f397912f934d5447257c78dfa24aa98ac5f726295f0e45884892f855f16b878a48af874af4a6b4dedaa66557a6f4cde90bbe171c7064de99bda17346f457c18cf259e2bdfc19f29655ef605483ab031d5eee40d952eaf731f5475f8331066e455abdbc4e50b1d4b2e05687a72aea0eac96557b5912e51a2bd9c87b12555ec6283813eaf5f21dc40557ad8a8e164abd5d3f708a95ea60809678af4f183c0c757a589464ed411857a3821e03a47ca57a18d2a5d7a5d5cbab173e133c5d143cd84460f32bcfc49b124952eea5d858eaf3b0d8c22a579b81520e84105979986160c040ed9548af2f028c0dd8202a69f074c9a757958c1a2632bc9c72315015e4636d80ef046123164dc88c507855e3e1dc8452ae175c2c11e578d91ea2492bc5c09501f6062a4b0c96101e558a610c9628af13183c2c8578793b20ee4b654933832624cabc2c86b12155e0e44d84e30c8d221644b8884af03183c0c5577f946a274abbec54d0bee164ab67c7df2d9d) (ReplayFast.packedGroup 6 0x52363439465aefa128aa27c64d29b9106e45c86cf0d121c0c20d8a491496229445092a9252223e447288e3103e4e463a6926baf26223a8dfc6590b4942165188a150ca2169281dd41b033e0ee444383f09e37487c4e6973b2a153a8676889d89d3f22e44484e93a89e1d02748c5f330613a2ea2d890a9d130fa41ae49ef84b21a544f7987a8b53096434a81e50dea22c4246943d27fa61ec49886bf0e2619f42d493908bd35dc42f44e7d9186224273dd3cf15f72ab4565d33925292a5e03882ac93df580412649b7861a0d724cfc6cf0d125df4c6f4939b13a2922496c9d9152e2a34954864d28c9224e0ed809b24012246214929a90e72424761484baa1e242a3e8ced127651ebe948984e8eff1fd43a0477b8d0e13d4a46471fa4aa50aa38bc6df24aa5b5214bc29710020d7407f8107004d1ade2e095cf311229222f4d8831162445c211458989825422147c7170e3e1adc14742ed8ea60bb2293c75d09dd0f962b1851309a10bb631a894124d6224a05ec6351272250201bc2ed006e0f941ee80bd204a409c29389ef2071149e9158fdf1cf639f43bf877b0ea20ab40328eff005e149c2bc90352066144c0a5856309a2489c4f58993143a14ac81d8867051e0c9425e83b08a57212c2c440bd85da00dc1f283dd0a5602f43bf875b237d16262cd85e8817b1624915877f032609e43d78e9f20e23fd4750877b0af200e43a890d30982149c86d85632caa3c7c02b851309a2279c9138971068e264c05e80c304e6426c192831b055611241f98a448a4f21f429387b08f5f16243bf81930e9a0aac156968507e61034005801500ca639c4dc8971244e262c3d787d104e60c9418f8727237d1f467438e831e0e15e4016988f20ce135452985591f160d0c08847af8f5e63d483247af8f5e41723bdc669081a01ba3a1c17b021d16262c487568e33267c91789b70e3116263bf87430eba1d6c3ac90d121ca41b431a803b03260aac15683f300ca639c78d89b912e2489c2a2898b09a663a404387548a570bb41f2852b21060d543ac88730b121cbc47788068a5714ac1f090868a570bb41f2803707ba416c01c877b210a1d44259819304f2109444187d1131626444ca897112c6639c1e283f3088e07a4c6598e9042e18d483e875d0f6e3a24745887b0f621eac291852b0ede076483f8a5f10962b2c9a78afa8fa30f7482d87af896609cc19292468ef71de449647578efe46fa1f2c03705da40ac83a87571cba102484e875f0efe1ebc2878e931d220fcc2068579214600ec0c983e5215a639c3a986352dea26e238ac7fd0b2110c6218888e80df1c54157806f0cf91d5e815905f007241d43bf8e931d2200dc176877b0eae0abc223806f03d21f442bc87af0f621d0c3ad875911220f4c84e4891a056428c85686352152064cc1688790ac642923abc77f1d263a441f9840d081215e484e90a30eae0f8485647578eae064c01c86351106639c4dc89bb12e2489c218898b0b0a134c448828f0a1e1f9c3d7875921511dee17690750efe10dc155403785da1dec01b840f055500de176902720ea00dc43d8f09005a1dec2c490830cee199c3d887ab0a1e1d0c3af875d0eb6416c83e853d210e18d42699227132609cc19283391f1a05ec25983b6925b162484188670f621eac28787430ebe1d743ad905b20fa421c31a84d3244e264c13998f5064a0ce4839892d1f1900de176877b20ea409cc6e907d00765a0c3bd98dd20fa1624841814102d205d40c08fe51f1a41fc05f856531ee211c43383a7006e599419c905ab1ef1d3c3d887ab0a1e1d7c268905b13e20ce44a880f2ad07409cb41908510ce12f41da56838ef6637483e858921061d3c01d84bd2d0516264398588a46348c41475683876a0ebc423887310fa0c94841907f0f6e158c3f68a6d13d613442c2850f2d06421a176c2fd05da41d2c6ec53331b956a6c7b90ab2b523fcac7bd8f706d20dc483a58f79fd20d9c7f258f5865e09cac79cf8724e63e4ac78c1090196092ac77c015001a02d2c76c015001a02c2c75c84b2cb563a60c981b0b1cf220c1e147558eaa00e414658b987ea62e2c72c2b70519638e8d28711219563860f298830d8a094ac6fc429094107c621481f0b1bb1d743d753318d164cc2c6dc69712ca009c04d853cb1b3013c2c758d7944655a2b5fc1152d7d635609786033155634e3ef838b2d45634603095a0843b05ac10e824ab19f1f7c36e88b925e22a5450854a7941e487c10894a6a8ff1b6c92e91ad033e1334a3f822ab1031804c405479824a08f4afc9478afcb076c12a812b0495516605586970dca135c49786092fca14f40db896501fa5162a6dc20729b6080ac66c20309da2632b39c5c32ce50d5e1ab8926a4e7064c31a8883036249cc448582d836260b426a58cb832606ba02ec05d011d632600b801d0271631e0cd8226b18b1b2c36686d118f1630e10894430e0963067b68a4b0e0962fe0df82029cc30844730532b84c202ac99558bd84ba4862c5dc5db01d6624ec4595e9abd20562919d23324b96246c489892b173265c4b896350e3a0f0ac5bd1f327c55806105820700c20104b0058b58dd61b1ac59d4c7083962c6368954ead4f1a440de96a6b15f242485558ad8206063ac55c1d92566092c0c6821d268562a610c81d3047129fe36c80e914fe557ac53c7450ee6))) (q (ReplayFast.packedGroup 6 0xbf4173927520e6629ccc6d09302f66422c7fc1931cb5066e1928335065e0ce47c787573036012c01790890ea20a344c58991150a06641f6909a833325c40f483d72116220ccc6862d038600740c8819b03320424c7383c531fe0fcc224908f0952123acc6c883111d1d5e84482b305a60ae484a90730eba1d5ac0dc32f06723e3c19a90890ea2012c0178325051a264c4a4981b01120504025810f29b216047f3814b2125606e02b8fe708d3032423457af811e000402b814129b23f9aaeed0d120cd4396831832f21193a6684d832f21c93a36746832f1d314346868832f21215076aee9028a4eb425419790dca4af03ac0d9832524ae0cbc192810f10e23e7a92bc10f1f1d3b76316888e94a740a4845863524da294a5fcc0431db921c647797ae84f307ac2b4863517f103ae43880e701d631f20d9d99111e61ed40d9804304f20ca4785814d10e32e840778b6484f3664447987b504f2663a3dac7b51f1e0c9c7c547b586660ca482e41b3b31e23cccc881b304f33e3c3b2832524ae1f041b18fa08367663c19283d50eca0fa41f5829911e60ca484d9029211609e43e09099036618b431a998c84f340a41928765101a49d4848924924ce52b20d9c8f306520f54845998f07d240a484d88ef0326220c13c80330eca0c94405880d0f6a5074924909109821d4c936858501de15940d9909312ba21c439187712129507642382b30a1e1e9c84a87470ee2664c3ca48f3b322663c19290891f220cb482f8765283a23cc405880d108e1f0485583eb215a606c924923700a252b428787a7056618b485383d50e8e1dc484e87951106664e5318a33111d606e192832d20be23cc40583eb215a428c3a9832d20be0fa4815863507aa427493685850aca21d485255c5b0361e62a0ecf91065a417c1f5876507d240acae283d5213a664c938941d2491664e856902b2146191ccc955c5a15a571402890a30c6a2ea407380eb18f1664e31a875324da2ea40758584b3230c94087598f864a662c0879988b31b52b4848598bb3160cdc1989088b317425c19490a8b3133e447cf832b1f1d661e9da9294b09b0e64c26451f93ba27e497c851f266166160cf81b5045e009c10797e4b3075e5c0135371853a4dc2a7ec1d92f2e110c900820b040e186c04c81b529f9660610886d12fe165fe91b8644b2fb0974950597bb12e276acbcc6d1042e039caec8704a8cf26245568985142a047440b9466a53353948ed9298b2ef204447d5853954a2604c294ed9954a26044618ed8b2eb085cc215973a0ea417c15c8f0caa7301fca9c595db2ba55a2ae2c0512b8965c625c90a0b2df50f43629482b2db09c413681d928c1478621491e0abab1b5caea596ba87619f29d7d17d275e429acb4c43d11621082cb3c219130d5f7e27a85492fbe285acb2c4f50b96168aa1fc829287d5ade2a496b6a37f1a948df42dd853a0b72cb1c4cf229165861088987094619744ec89db25523db49c593c09197232ca3455778dba55dacafc1a927795b86b70929eb2bb288c50794c09d17472424588d30cf63a2c12753d3a7a62392b82c97912fa282454f88e511c21a94b82595baf221aa4b91580b8dae602aa18ca270d5250c29c3c4a7270e07b2a53c4cd0a35055607494a712a60552cacc0df068e279c26a59578dae06a411654578b96515ab8ec6db01d25c7295ac211256965564b98f6d2552292c9e099538c9a1c0aca8c49113dd653e0ec825528a16536108823112e6487c954994ba9ee1974a1c59498dc6248aca3d7411ca165161328695088206fc38b8202b287028c104594191864f0cc9fcaa5327b273ca87421d83b20954959821d268557a6af48704b043129c0ad8425304164ee24d88db12555c6ea7292212e3553a610880e90b8a53a2c9cd817133a557ac9bc63511c564d61a389c3070610cac99c0e702b964c60548208ae1b4be4b86592fa7ee5422a6ec6cd0b82537226dc6c30d6a182426d992d8206163ac95c829118623f2c94c5ab108127be0ec89eeb0ef0a0413e84188e931d24c3b5927b24e43b4163911eb24f0a0c169911eb10b1524c42859ea033408480c85151df93a8640c8ea12581649637284d70b19648e94c91db29ed480622180af240164861c3881b06ed4abe957929ea69f08449a7401fa1922124c7140198032007c09c591f850209fc236591d840a0bec103591b90921462c8cc7b105fa0bfc1015773823e5dcac8bcb99071a376ac8ac389175d644e06a8138b2233e440a18f0cb21f1e3c8534b138df22c4a927c1db249d6436483867cb217642c82f50f3866243cac85d089065a3e42911c1dd03b2123a2c1c5832445642643f83b2b20f20644148d3ca5eb084445c929d0cba4bd2c82c68b03e1640e30f926312fa280ac80c69504c659bac7fc17902c6092ac7ec12f2bed20be41794d2b1f713d42e5952f823a54bac7cc1dd0412108404a80ab29e963de12a932e9d47091c751524b8866492cc7358dd805a1d1c28a863509a6606c3cb561b8ea20ce4b0d558d84be5632c65c1d904b25142a82c6dd01d2613c54e897b1416541411858298cb223f2ba9c6e12ea55e4e36e9828ae774f3cb7ad2872af95a1605d93f72a1d5a0e4e69508acab199cb0055cfa3e2573ab25c8c32c51543e10b96acaa1322fcb5651d9917e4762a6ec8290a92592a34dc69b1491) (q (ReplayFast.packedGroup 6 0x504b288f0c86cb0acc1b244c38972642222dc45b1e120b7c783445b85d20bcc82d4451864a417c7c88fe9008614a21edc2b30e9e013419887bb065609dc01e832506220dac1b68197077e11443ca8a6313d213442ac856307b623cc7c8817721491146423885307c60bcc7c5906520d205d4254990887c73fa485590a1214a62bcc9443db85e63e2c7f1803f02ea52421dfc3251e0e3c347748ef10347012423441978e9e130402d836514c2298c53389970e460d1c4f489492c6a18841f2874909a6023c04681cd077e228c3f1855f0d0a068c0ac895312ae283c0cb85a10d42130c32f43658e9e1e5a176c03b0e9e0d9417680bd244e1f8438e8a670f210d5e1628d0683f31d3c01882db03f213443f387e3111a49343cc41f993da489c5428a67111a1f843cc404d83f242443a7804d0a1e00f41ab905c86cb00ec4a0435786ae0fa401d902883f30134287803d20ba0c943b5923705660d9484681f91e1659945fc82e3212a4224839874510aa1dcc3ca8a6107d60f544cb89712136422c441923e83f30d940fc908c86cb00f41ee905c83f300f482e8051064a48dc159804d0a1e1f540fc907305be0b94cc59089212a662442a879907d2299c8148949005a07acbd741f9807a4174192923705660134287805b03f240a401681eb011e251c1b28285832662e20fcc03d07d24172026c03d20ba07e47858285009a0acc16f82f120e642341f1909107d20f6c84d902903d60f5484584318326116a1edc0510ed613bc316845107b640a4845802d03d6064cc7498b912b90f8e142803d20ba013417a909503f21d14785851500620d5e1f483eb06ae40a2026c03d20ba0c9491b90910e9e0f8c84a875f124e0a647c7804d07d615a4814909b0a5a16121f1c1f91e1600f482e8325246e424428a843107c6423416d8cfe886307e4785803d20ba0c9491b90910a2a00c43a78285205210c47c79879246e4244296c3eb213618d42964431a46e42443a796c706af426c31a852d12810a160fc8f0b007a41743ea832533164224cc4828506ae48dc84a909107d20f7428a82d92052423410181eb17990a1601e905d07d200f482e87d53316662402483eb21361d340fc8f0b205200b414290912fda18b41ea83dd211642340c9888303d606c42188966850b00f482e83eb21361d3431a82850a5b49b41b2c3d521150a16016803d20ba0fac84d874d1282161428a87e7212a0bdc84683d503d649cc84541f9807a41743ea83250086599484a874503f2662c8449989050a0b8c83983651fce14a60af94d8850b0c941f5909b33166624b329095246e42441ea83e9211640a4441803b0c6a49b405e85850a2215648498177331d07e601e905d064a599484a874500862fe417987690ed6426c84881991f1e0f541f48a528337161431a926c833305d4ae2403d864a0cd4197833921123e3c0cc8f0b02ea00f4259805f85f60eba01ec335065e422419c8f8f03323c2c0ba803f1d1e1f547468283064a439402f8005007a00e414290d120520fb41eb810f02123a648458581002a00744419093033649d442985290a1e18fc2988799038629840f481f9015e265c4b8924b247e0fccb7690728a530054c7780b305d207a4839845b87ea492a0cdc2ff0a6663ba02fc28321ca0cd4197908906723e3c0cc8f0b02ea00fc74787510faa3a34192805f20520f5c08781090aa2032c0cd909505fe63bcc7685330a7214dc29495dd03f219f42c692270d661ba44c998e520e658e420b846d051b12e423e419b8faa0cbc02f902907da3a641eb908b11060ce47c781991e1600fc1928335211205d4084828321ca1d44168828d131626444ca899712e22a14520923f2c8e41cc3f082e90f32143cc77405f8506439419781991e160ce47c7833521121d443ea8325033e1d5c4c58993132a265c9138a41213249d4168805f0a1e116c0cd879488b7143c19781991e161d443ea87e310a61344849852d21a1017e0ba803f2cd2017c0598413802a042202fc2e920e605d401f8109019603247f3805f28220fcc1fa908b211e116c25484130496123ab34c175007e5716c778108a1331d44197833521120ce47c781991e160a0c87287571326489c0ba803f0faa0bfcae295dd016a59a40328fe720e664641b888672131577619781991e161d4414187d50a1e14cc29b95dd2126158c26855c5807e0c9405c98ed0a1e14cc08695dd283b1564268475782ea00fc14698e505660b4483990952c72019435681dd016a14e4103419b8ede1dccc34907283330a0c3ab90e5059e1f540cd95dd005e0cbc19c8f8f066a42243a883252ffe262c4c88993138e2a1491383e5212605eca0e84d10e92143c84a887d2b8a40a402383ed07ae3a6484581992c2a0bac839842f87ea10bc24d83b2ac2b12e41db55c58b0a426c3ad83d92116064cc5c90730f5b0bac3d6541d864a495e2ac810e8eaf0cd4197908909660c943ab924785fa491a3abc7d50506066caee802f065e0ce47c7833521121d4493a82d30a2a1d5ca0e95c50ab2495aae2c51505a600bc3a895c509a150760a0816302f63f9c84980572c2a0f923abc335065e422425983391f1e0c94429998c83370c943ea8335065e0ce47c78757303607a4844819b283a07ac84684b307c23a643aa898b132a25c452083d32116064cc7383f3088e) (ReplayFast.packedGroup 6 0x2d44e189e707ca41a443e817b021e1564268850f0f5a416c1618325085d02d602f8fe32456416c16198b8800f0cc47c5832b20be1334192988f016a1334c47902503d60cc47c5832b20be00c419289ed13e2258c4a581b1000e068c0c8819883470cac82f81a3181e1f8443d8c0a834711cc1878bde801300a401e805d20d6013402c83d707da41c4192832b20be0cc47c5804708d23f8c02b800920c2220c0d1810f0212033c13b887d2c2a0bac1b5905a84ef015c018874f099a1f54834858d0a26052c1f286e513e2070c4a581e90115068e02380310e9e05040bd90690a260f944f689f1150a252c04581e91dba070a0c8c14102f6022c2899068816b00c43a783e506ca135202fc2770186015c1a3400980621d3c2608277003a0644084816302f63f8c83480c300ae00241f2405d80b200a402e83e907d6438485e8031206e07ac02f83d52169017e31a874f00bd017602c80310e9e0134198832b07d202d47ca8f8703d60fac1ea8fa31f2618d4c79819300b902d619283e900621d3c49383eb05ea0f5484f902b215a42740f5863500bf064c939805d8fce60b202cc029009a0cc4195832500b201747868ee91d563c6202ec3252cca429c7ce83eb02ea43841f483d5206e068c85a4059807a3c1c01e802920d60c94026832b20be0cc47c582ff02ea5854014803d20d60134195887b20bd00a60268331065600f419280290a1e145428880b500b20f7482f8f8b1e0e12cc02e805e816b0fa482f8f8b1e0e0174023810929b263bc7f1836b08b5016601485150a1e0134198832b007a01648128eff205e3e1c81582f3008605d405c80b507aa531c03281db205a409c20f82c507ea33c20fcc97108b60fd41878a4480b300f402680590052144428a83311f1641a4192832b20be017426141998c8e1b94087405980521454287804d06620cac19283eb00b242b478f81991f45016601485150a1e0134198832b064a0164788909f1f2a066617980430331016631a83d5007600a428885150a1e1d3c026833100b207e47748f9b1f260bcc0c0926d017213540f487e731e507e631a804900ba068c78782f3016a02e4a6d80650d220d5c83b41a38c6a00ec3a7832524da495c26a405d82ea05ec78b40598c6a00ec01485110a2a1d3c026833106561f547c88f0d214a42740bb926d331e156426a4029809a0cac01e802920be0fac1f490ad05da40aa014c059009a0174014419782ea019435682af016a07749a0405d899a0cc43ea8325032e068c02496c705320fa41ea83dd0e4a017418887890e9e1334260827702ea058c0bd853f04060a1c1b582e1055a01540fc8f11217640bc857803107ca064c00441f983f240f478f81eb05b62f320fcc2ed1dfe40b444181f885c3409c1769086850f3fd41768fde834716447cb84a9075e183c1d8419786220cc43dd832b04ee0c940d18f9709520ebc1d882871f1a1dcc1b5836d1ef205a47748031058e065a143cf9705c23de41b78fa10f0621b414382ac85c31e24266965d02d205c42058ee90a7e3e6c1708f9483470c94087832500920a6439283dd07d21e24266817502c605ec101853f0222005415681a310a6158c6f28cfb17e60eb46d9842d1e220b1c83c41a3a0fe0dac7f7402980b21e24266804d066200f41928f8b0052416c0868fe303460dbc832906f0952597c1d7840b02ea05ec8728f0720d214fc170c2db2c49068e2ac804d007a0c9402c83311f1600a482d810d1fc6068c0a0817502f63c1c834803100ae1d244f889eb12962874046852b05b641bc831965f081641920d1c32500b20172086c16300bb12e41d74029809a0cc43dd832b04ee00f43b9802900ba3c1c163836b06220db40cb405d807a01341988f8b02ea0cc47c5803f064a068a014c03d009a0cc47c58325005200c41704059809a0cc401e832500b200a4018805d08b604347c582e19e0e05d40d1d4d906d63f8a086c05d08b60cc419582f306d60efa02ec3310656417c78682e308a20dac83a4059809a0cac01e80590e3a1dcc086905f20ea0b8417183eb213e0174786410d80b21dcc38e803d08b6043417882df20f20fac0fc9086821b00f4026832b0f760cc402c810d0ee6116c02b871d05661d3c1928f8b20b60b9c87281a309a20f941b2c5590e8641a20d1c9f11296023c0f5902507da07e4838410d8ee21dcc3a7810d08b6068c7c58fe320b641bc0b1806b2b4216642d5906910a6158c1f2922713d629bc50e87e90bce236c37e84b910d624aa0d1c773064a0b7c7c681a31fc904363b9871d20be114483a83bf05c20fac84f805d83f242b202cc2b3009a0cc4195803d06ca016482f8451077e0fac85698dd07d240aa02cc36507b60acc3a7804d06620c9402c82df1f1a3f943cb80490192058c531810d13d2507202cc03d06ca0f6c22d82b30e9e013419887bb065609dc1928f8b1fc6416c0b1806b05ce4394ad0805909a2489c5338795108e12e41d940598b323e2c7f180c91d023a143a784c1064a15642b187e3100a41a43ca90250b5629845318a6703d641bc51f872313d22524000805d1056134c0478159114218bc02c8a2f12a50d96159874f009a0cc401e832506d60d945318a6713d2252426885590a52116c02b808d028214b416f810f1f1514b60878f8c8a530acc026832b007a417c83a88f305c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3104176c2ed1a811c764898d568d43171435046ad8d2a593c9d487130b7a18446a78d3f170a1a86623863d823a0e7ca73865b310918ce0ec93db07be4d12317ca050ae1179e44393628b0f4d6c48e8847101617e4b2786b51a6a03a42ee8fd50fbe32a4af384b128dd12f6ba884bc8b0b55ecabe44bda6b61a543099397015612f4105980d0405160640b9467023a52522afc7df0bba5412268cd2d09a22f4a261c39f098515162e181152d45130eb1683b3098642aa298d45b29ad14b69a488f889a314b49ad84d10a6248640878d35188e2e144238d2b01d20e7c1d98f908a6314b437185311aa9011e02392e9038514de2ee93c68a63311c423935b0dc6202c29b810f1a6a1f7c2984537a6b634d43848c47108e4d6c371880b0dbe1f7c86b85c31a7e620465398991a8d14ce42389228a5b311c268935b1a56353c48c8611122634d45e98d571aaa263436d8e9f1a8e346c0d48a91194e4a8423e44d19a5a247c6a7891d1aaa14b4623891f09a2245c6ab87df123a4d6c40585370a6614e6c408d3e8a6f1f7c48e935b1016245c2cc85c3102e14cc3098841236514ce0878531a65a2e12296d35b1a69134662384d117a50bb63ef82ec89a354ec48e84d1194e355445c81c9123e14b4c918b828a5b5d446a38529835247ba268c91d26b6134426944d584224bdc68a891f1016346417644d38282043c654863d1946247c4058ca51f3d13469ad891d2a6e084476b897309a206a46aa97d7277634c2268ced712e608448f793571a6d130e2cc99071036354a259c5bf09535f4c22dc0752fbd114645c88a7292d112e27a88172a5d10c62fc8d40885f1a2c98e43db8cee16ca1e0c11d0b9613d40e48a132661023e047945504050efe90e949329410d9636b936686af1b6c07482112aa24712188c24702750be693794f485eb10a493f42f38352020cab497352bc90bb60a098628493084408d824885cf25fc549423b842224fc4ce823a85c347cc9dd42cda3ae11b2157c2af22f644fc15a910c855f0abc88382bd21d90abe15b82c922690a8e96681ee851b3d0479982b51e490a1e21481cd050b498c13bd2cd26e509261c680e92e15089e054826c83f345e41af913c835f5c3499841a3a2820b3489741998a8e5afa0cbc2391492193c3804175925e34d205ac6090b25023e02784ea811b073472f408b8dca581a02fc9bf07fd0176155965d05521ccc005920680b7008401282272a4d016608e804da9465c4a016cc45170634cc69e86db29d100a6108957280130e244149886800f092406890090275001601e804d066201647c5800720ce012c00490e50656417c192802920d2016c0a0817502c63c1c7f184b9061e015c02e9071016a0dbc837800506d6017c82d4005800a00b481283d71cb6418202fc05f0116023c046906b1296214c5208798816b26ec520836f06d641bc82d805f0116023c83588530f31023e43382eb0761022e287851720d61d7443387ac80bf0acc16d83b110ce41aa02ec05707b20fb48309025032607ac016836f06d641bc82d805d137225242a28089011606c416d850f0c5a149c835405d80ae0f041e283f30e42597c02f82b3128e022202dc03d009a0cc402c8f8b000e419c025832b20be3a1c7418325021e04242c391bb00b623a4146405b88c2419202cc009000e0134198832b064a016c8518f9921720fac8698059219a05ec1f4903307aa42c425c819300ba21fc1db82b305e6492c0f58f1480bb0fd483e82df075d01661f483250656428c1988f991d56433c429804907d6434c85c874d2066016414c83d50e4a42c4441819300ba3c540cb907d0ee60b140d1405d85b6066202cc32506623e641f5832b21463aac86782b305e60b7c78a907d07aa016202dc009009a0cc4195803d064a014491b83e907d60acc1ea805d1f22427c856902b213a1d344418193016a42940d790a705f20b94786907503d600b4142805b128e257404781b10a1e18b4bf641af8326220c3a682b310a6066478682e320ea1dcc0d1c3f50f260f0c9218a628333220c28b81eb0f3229845318a6512e228cc4e398ff111a10d4224819191b6043624d847c816b014419292370566160492494ad2c2e23cc287862d1e1a050444781eb00022524543405d864a1dac1ea923705660fac1f4833117f20b7c02e810d00523ba47ca8fa31f0e3e4c05a8f8c821b42ec85990db1e5240d405a907e80bb0c9491b82df05ea1dac5fc83d505660fac1f4805d206e438485a8f19217a420405ac1eb08610176192923705be1dac5fc83d505660fac1f483310656214c02e845b204e421c83b90790a2e1e640f5802d032629845318a6512e2257c4e398ff036206bc21a844b0c665e9202ec8530e8a0acc3b980591e223bfc78781f9296901663b9851700b6629c5308a67132e25c44a482a3061e01641fa902f31fe430a02cd0af205a07ac016808e805305ec0144009809a0cc4195803d064a0f7482f80091f1500a62c0810e801300a425980091fc6016482d836d1ede41ba02cc2e70219002608a80088053058c7f1800980123f8c1b5905b05ce12cc43583b080130dbc8374007809a0cac01e83250052001c1ee905f20d612cc923400780b201d4014804d007a0174872906b0012080c81281eb06623e2c195905f00621d3c2608325000e0f643ad90610326) (q (ReplayFast.packedGroup 6 0x2b946938ae11a5a085c9b7920531aa22fc33f86951a8e34fc6a6861f0b8e1adc69a860f227e5974c5543f783b24d149598c4715ca349c5708d2d0dba085c9b7920531aa22fc33f86951a8e470c69f8d4d0c3e13d4b018a49139a114c1fc83f7145d0e1e35188db03b2096c22093450f62487467783f3070e076413e805d2cae1214105869512410e1e14e95f31a9e12c41c391368d47076412d923b1aaa0bb44888c471aae134422093451a9e229c69388c31a9a62c469646438602552418544d19aaa246c26882ed1a9913466238d550c86355c69586a30e42229c5e996e1253e073426846a383b202a4368966d0886067c105867f0e0629245258539a5523db49c592a289ab10a496043e3871614b2176cd5505da135412f8c471232620412e83e30a721a54346867f005a349c69f8d4717a61bbc27a81cd121e1a8cc814539805a243c29c43e384ba00b4c408919121e0f8c29cd2ff0a7116065548a15298114e66ab8d4f1a7e526c69a43e384ba243c01689190cd251446ab8d4f0a720f8a12fc4d505da1c246aa8c47123a097c2c08d2b170a1e4c01689190f291e4e5c28d2b0dc6243c34a98cb1aae246438983b33252353c1c497f88b031604212891d1a561c845728ae1121e65422c0c91d1a56349c25089d925524f343c9425f84be34ac12c8919121e1c445c285811aad1e464ee92c08b031a8c3908d4f0f2a0e7c2c08d2d094a34fc4ec89df0a064aa44ab99770f211e5e0e687428f2b1c845e98d4f039a0e7c0d7472188522f4a351c8a71aad13563848d1a85db355448e8ca709aa1c246aa8d2b0f2a05041348d1b0e42243c3888c4703a61bcc8e589851312355c4ab8aad114e0bb49e292a311f634fc6a386a310221e44279850314061a0c6964791a85216e43c88d34849317741244795970a13543ca826317a51e563848ca70f2e346c69584290f2a311a3cbcd4f123235523a1c0830d1610a4b8681f48b030e7c0aa937489ab1c246aa84d5194e1d0c2c08bd31a3624646a78429121e3a846ab45819232353c68d802d0dc6243c34a96131aae1c4c69a8601293634fa26acd550e1213545c28d1b194e1b8c34a87130b7a2464487802d03a6311c6a78d570422229c99d858123ba281469f869d0d4a4f142f98d471a6a133c074856c89ab3554384891d005a34ac4878ca71aae2e145e98d1b03924cec21484d48e13355438487928f2b0844c204793921e355a3c8c1152399138627087408ee70adc8be4749912a232a384cd550e121d223b4d80b32be1d4cc2547098e12329c48c8d4f0eaf20641c587d08e9335543a1c91d1a551c2638487219232353a384c91d1a561c2497388190716349c38ec8c30a591c2640c884703ca23d437186f507c62474695838b0a7200b4696825d048e090434983b31d864624a0387c88a73178c2e4853917090f8e40c884711ea2474695838b07c6097412383b331c664a48c143e3822a0f8c1d9988102e2210486c404da5ce0884b9688d300991ab630b898c8d431f54a4242e185c2622a319c0e9311647cc11545f9837e19122c3c43d29a914de45395f48a0f3b4495244d592d24cc2269c7030c9e4a3a268ca4914aa26f499c97cd080d130e10b930888633b5c9d942ed8ba216020fbc5d701d25c6a0aad2a9141e205c2e895ba809b48241e3846c805b1344696802d188e4d6c25e810f123a247c405804d02aa07dc48b8d3883ef03a47cf89172d9e35620aac9171711013625e8b8526b612f4087891d123e013426981d9247605540fb8d371a663484a7c897327c6067c220960883ef166447a86db01d217142a48e551f3607dc40b962d1f4107de3788d511a4a22e410b95412abd05569ad891d09a6076448f880b02aa03a47cf81f72c9e1ad4256824c83ef34f43ef8d4082ab247c9ad8d330b0e34ba026d35b097a043c48f891d0d2a08440fb843d03ba5554b18820b19de067c03a804d05da17e4b2785370d5e1ac436488b927f6534c44f8811263223f2026c04d1a6617140aa404d823a205c1ce85d100990bb64058d2f05da34f20fbc91f26b6135468e8d371aa214dc0e994e7086100b6696935b09a21a5469584c303ee311c28386330dc62464b2787130b7a2e1469f8581005918ce108935b0d2a18cc9eb86dd25ee65345be9555304a2e12319d35b021e2e1c319964f0e2635042de86110b023542319cb8726b634dc07486b10e1214dc7cd85c51a82534c43583891f2107de0fb8c468a6f35445c385371a6d07de9ad85070d2a043c31980af03ed18ce6958d35170a03a4c1283af1f2107de65381d903ed141e47a935b2752184cba8939701561ac4319944d10d621ec67794d32b0614fc28285072dbe0ab461d8eda8c6765249d444c39a5a134426186a10c66329a261c4d11a5a34ac34a86ad0dc62464487964f0e262e246a984c31a851ab669684d10d421c745b586ad17111c769ad86a10e3a043c695872115ce32ac0ec847d255a08849008d1f19de60941d793708e434d6c489880b188e03a47cf87210d5a32a2390c6ad19491c7669c8ca30d5b4cbc23e46a1a6b634d469586ad0dc61b7c38e86a1170a353c055861326b64e5c40586951aaa1f7c86b85c31a7e5ca4bcb83b08d4334ac35686e30e3a4d6c0a0810f0d4217e41d987210bba353a390cf9b214a03a41cf8c448d430504405802d0d42) (ReplayFast.packedGroup 6 0x2b9c4a08a6116662c6cabe8585153a192496a95ca95cf2d345648b43003e2c7c55f86a115ce2cca350c217117e131c344929f149628fc58d86e50d412b9e2638ae6969b211c5a18ac90dba085c00f8b1f098e004c265873900421cac593861f0b0a2c6c5a68b330dc211dc4039153021216525a6cb430dba2c9c34085cd0e02292c948982b08ee2b92585c6d126cd1a8694f86a114952b9e73a91ad155f067c4438644950f1c4482b4a85820a201a350c6dd098e132c7b6929104621a844724a75a50e2392533c0831dd9299626384cb0dca4c1251fd2911eda1b4410b88bf2abe1adc472856909763a5a4b1c30f12c528e624295e692c70a741bd91288e2b206c7f946cb898e004c264801b0d2627b43088a3e8d93095432ac1d92689116e52a8117a6724b2200fc01f16062c7c08b8b2708b62ccc3658ac90caa2cec2e687051492292c52a921f25523db499c895325a2498c5a5819f157e1a5c7538aef150a128c1cf8ab68cab085c08b8b27098e195455b85cf1d5e037407480e716362b9430387148cab3adc55f953324c5116e58f8b03003e045c59386c9157e187c56486d708b6195459d445b9592085c00980211d6e24644f48ab716862c6c22d88bf04b2258a32acac9042e211c79c8ab71472096432a4a39908e3ce455b8ac9042e004c010935b163616144b18b431186243c5a546c9803e1a4c58f8b03022e2c9c34286c912322cec5649263035257544b9897715a64aa497c81f115de232c458895316951b2600f8b1f022e2c9c5a18ac90daa22fc30f86ef098e132c10b926312e625f44eb8a9f0a922c6c37086052b02163208bc4c7022e2ccc73a91ad033e221c40e8b431592191636e93e312fa2a7c95f4117822e2b2410b93c51686298445f8b1b12ba1704324985f14fe292c55b92911d6e55f459d46218c9a4f0208bcabf0d1e131c08b819f0c421b9c44c92d68c431a245a186cf2e5e4f9456441178d1e131c320864515921b243738887253e5aec5a1401f898e045c00f862114721b9c59d8b3316221a1cbf78a4b1eda2b2436892d1033e50ba51ccb03003e045c58f8b3316762c9c2e6951d12bf2b2c52a47fb8f1e1462310c01f022e24aa00fc1172dd22c0c58f86211676007c3fd481d898e20723fdc90f0ff5207644c91ac8ff72b2455f8b430ff62bbc458881d164e208ecc39262903b1fec577868d312e232c4c080bb15a51fee21481cd09420a144ed9897164d007e224890f12822c445648b43164e172410b86d70c3e161458d9613156e0e7c00f8655a73a2b4a00fc90f0d2a1bd412c81d92d12241448390c7003e42841aa847c8b0b22fc37785490b09188608b8b3b16062c7c5a58afb12a5045e58f8a671622045c564445b96362adc5a1865515a5045e08b845b089224642638a651635116e08b845b03d2131c31086239cea0fb48d6445b8db616fc2a489131232257c10b84f508921bbc55f826312823c84593861f099e024c51c847d13ee284450483a708b6146a310c6db1e422afc59384cf0c71045e4898116897f133cb8e411793d21fec00980210216085c27a86ef098e12fc00d8aaf16362adc5a585490b7e1b6c07493bb29d2230c4b98ad312c6283c4eb96f304b2167c31086231cd2398c411881d01662afc08b874f2a72390a3fdc87513d21ce439587fb123220323fdc9e9042e1fec4af80130042042c58d8ab70db6152437785cb277603a44b98e6513ad27a62638013099600844f44a6796222c0c58f8b330d0e171c53385490d9a52f45248a4b14aa283c7b6933927fe530408a88111592085c96893bb033e2a1c90f8ab716962a145778a7513e22b4a543d4bd14924aa446193c10ca61ada542d2dd09422b4c213842915ae2afc12a966c94eb0864a3c4a67963e2c0c5998a670b8e1a1c3838a5526724b2455b4a67963611242638ecb14cb11f4531c60f020a1c52530c6e51eb5294e31384c90d222c4a51fc0b10a7928ce12e97949427185c12e898c94070864bdd49f1891a63824f4c6e10c1616344f4858e93db131c26486930c22607a4f4c7fd0211279e08f9844938f283ccb249bf8272094a4cbc2170da2501407395d893271a048ff486d90da440c87b83291f552646a6693cc92ff3db4968496382821bbc2ac85490db64eec074810b12e639544eb495f918622fc5a6495d8b826224524985e92b720a408f8efc92a7230c40b88f892970864a8c49498df60884a9349418dbe3d6a2fcc6910bf123ce14e914691971bec0f29688914716f47638b0a912b0844a4f94f68d731af435c867c90fb1a1c781486d90da0ccc196915890db3f0c1938fb690cf3ea47da832f1f91215640d8dcc9057119436347f78dce4b5a3f8c0ef01ce2e923f4c7f70fe11f262f2997889ef13d427b895a8c5f1bbc2a489d70c5d1eb60a28ee88f2b085c34584cf01d206a4541479388821c260df93508d473db4aaf44d1ae5e1934a1c44a98dde16fc27a861f0da6133c4f98a2f0cbe281c4fa8a15095112c6344951287ef5bbc277438799de0e1c1fb83f315c2096c02e84d1053a12d483c43f799de0e1c12d848508fe12c41fb84d188562f4a258cbd11a52073453a89c1154e533c98f84d11a490fde2428d5719de0a741c388a7279a2a9c4e08407039a2f4a1c3c387075a1a8c91d825b19de0fcc220829d07ee07649a292b3188e))) (q (ReplayFast.packedGroup 6 0x1b842c74025803e2be409f8ad325422bbc08e84cb0c4e04dcaa582210df62c7c39c872b004a0bec59991532c2628cc97f935b100e15f455f8913164e19fc58888b71696187c27a882929310bee0108739063e2b9400d873325420ac457784cb0c4e552c11086fb0e56001422582fb100d112e84b908306d60d7c7f8816321510bee3078b430c4e15f422588d3169a2d2c2588abe804b047400f8af9027e2b4c0108739063e006c39992a105622bbc09b8ac909962c7c2638013004a0bec307978914ca163c59386e11666112c2e38b4d16222afc0e1957503522b5c14e9026889721dc83f909306be429217dc11d003e2be409f8ad300421ce418f8ae500361ccc95082b10996189c09b954b16862c7c263872b1676201cae0881b0fc20e042c8915522e24644304817106d6060458896e9203109963688b0b04622c9c06e8a64827f04fc55f8137023a2c7c564844b16661b4413282fa8897084426384cb0c1a1b842c780dd089625cc90f82fa8897131ccab8b272e2208aa132d21f1492567a09fc137023a007c57c8b1f2c263f045998b110d0e171c56486d10e02292490f813f16965aa495a8b3b1d962d0a09fd1cb26fa2bba09bc1371636047400f8af9163e112c59986f50d2a12fc58885bf027e2b4c0ec92ad31ee5baa09fc11d04c62c7c00f8af904ca1ce40108733003608dc09f8fef0c2e2cec41f8714897f3adc79c444b95922c7c00f8af9023a2c6c09b844b15a6084458f801f15f2047458d813708962b4c36688a30a9251e2225d8f704aa2d2c950853715dd099608a8125329e2b4a09bcb1f1636152408e801f15f21ccc00d8abf026e2ccc2e08ac9280a292490f8a0f04ca0bec56992a115de0ac422581152b2e122c29b8b4a8897131cb07960d16222cec30a957520fe0a7456b4265957e2c6c58f811d026e2ccc2e08ac9280a292490f826504b62b4c17dc1c904225492132cabf16362c7c00f8af9023a04dc59985c11592501452a93391492283c581826b04ca2bbc214972108e22b92132d2e7022a558440886a0832f10a4957413795922afc58d81371606247c59d8f39162239e4593881d122e2d0cc678b4a826f2c6c36d8abf098e132409b8b3b0c2e099459386850352065c2df8b110d2627b429e8ad700ea10b40f6896b1eda1e6c115856532bd065e55f8265164e06a400980250386185c36d84c70992065c81a8b1104ba1a4c4f6853d15a62b5c03a8211085a4b4a132c617098e46b44c6888704ba244c5698b4b103a49e45a14197957e131c0098025164e070c0d49052826f2afc58d84c7108e3ce45888e790c462c9a08ec01f15f22c7c26380130992008455b8197157e0994564811d1606112c59d85d1073e14ec09b8b1b021612fc31e80e90d262b4c7c892a115de10a47ca844705f60bf42a041378a762c7c00f8af9032e099408e8b03156e2afc009802100361b849ad8b110166020c30d8ad3026e1ada30dc4cb0c4e4a84aa5894915de2d0c4698e9f169514ee08e8b1f003e2be40cb82650896132c31382690a76552c370894911a6248a29dc197023a2adc5818b1f04ca112c59d839f0ba22b2400980211636042c07484bf0d261c4426380130992006c7e2853d0a760bfc05844bf95922adc58d80e9002600840858b1f032e09942258b3b0ba22afc00d8b110166186c533444b956e2afc56480130042006c4f486cb1636042c58880b301d217140419708823b006c0108139163e007c57c8ab704ca04740cb8abf159212fc56981c9042208e44c28a150c96112c48b8b4a8c972adc4f486cb163653bc588444b91ea2b241088197157e072455b8265163e1ce43998b3b10761744a7388170896407439e8b1a823b045408e8ad3097f0884ac64265956e2c7c08f8021003604e400f8af904ca2b4c0cb8b1f097e007c57c826515a64b9c5778b331592065c55f8b1f156e173ca028a552672192cc6f8b028c971ce439995c1122a211225fc221097e09c423f82530cf6535c5a58829202912feacb8ff30916192a132cab7032e2afc5998b1f0b9e04740e48ac90422510ca024197803e2be458f84bf04ca2b4c5998ac90da22adc2e7811d31862adc56481971022074c57786a1ae5a192e4148b4a832f1b4410885cf023a192ca51819684cb2adc25f8ad3163e047400d8021026e1ce439986a104ca2c0c5648389042253944c28a1512ae4e0458d89e9167620fc2e8881b203a659439ec60516211a8658f811d0e721ccc3508b4b108a5612350c695098e1cf431384c90e56243c5898ac91686250457782110dba2c9c44e91c51fda3fd44c086352a6912fe00f8af90042006c25f8b330272632a25fc01f15f207641108021003612fc5a5848b137d12fe58f8ab70b9e007c57c81d90df6132c31388f50d422bbcb75867f0d2e1a44383951316222c9c5258b43140e552c56484bf16351a8600f8af90042006c09c92e6803f007c23c86a08d6f047477846a1803e2c7c5648ae716761a8448f8b328d432d0c36e8217117e131c3508abf169a1adc5308b1b0e0a292452598890c9228fa35bcb430d422afc5a68217117e2c9c30f86810d6e2c6c5a188bf0dba2c9ca8e8a4b252223943ea8217098e3abc23b80dd15ca5e24cbc8ab68d43085c350929f164e292c7b68b0a969b173c2e38ab71d6e2c42573cb4315921b7410b8b1f169a) (q (ReplayFast.packedGroup 6 0xc1e3698a231a2a31ca0fbd69d2986221c1bc811507660ed418380c901a20d442af87610c6e07dc6354761975232346138c890db222e43b041f78ab21b4c31b81f716ce30b463a98530f8b1e6c68a46378da622e431b8d1518462d7c6388761a58e1f7ca7846379172288c513921f25522a64a1c88df0cba1f7c11f8c288abf15645b48c77191e327c64c85dd099e1f7c77091ab0ec21f121a8c6db06a2157c2d68ccf19c6128cba58d148abf33245cd82491bbd0d4636d855906a231842af8d15175237441248cc08abf288c514921f14f614ec6618b6d198e206473b435186a2157c9b08a588abf15640fb855f0a762dc466680e90bba3f422afc6db0ab226044c2879b12ae47345cf8bab0d0618da1a8c55917520d440fb852b849233821a8d2790abe337209ac24702da5a7475182ff095e09a4136871113d6530c4438903092e1c2c1bc8115026a0d441d983b5060e032406a94bb0a5628742d68cd6920712bc0b6824704da1c4438582690d2a3a8c4838d19120528766b08d870912370a295c52b197a37046de8b93042222e494c452b8a56335496d8ba28a5722e493c8cd1103214b21a8c877122652dc7048e0724f2334a09ac24702da5a7475182ff095e09a4136871113d6530c385813505660ed443b94b718f904d6751824702da5a74257826d0e161c4417f826913d614aca6188870d2a0d4409a87d5143a0ed48f28c55184a31e45b08c4d18fe318c63d84890d061b542f18c811952614c03a879b27325caa50ec3a3296e30d209ac135187114ae2348c3f0a9a52ea09ac4af02da091c136871104d20bfc75183a30a5604d4183806d092e313448494288a57091c0b68ea305fe12bc134826d0e2227ac385969d0192034406a94bb0a5632046128c7916c231fc63d985311721b549554307887e5b8cae18291060d0d46b4e8c6d189630cc61e854d297610fc0648c3b06a2570c18349eb8d2e27ac9408a1c9a331bdc35d9284800f16cc003845e920705b448480070a573a8c481845f121205b412387110b661aec29540219b4a3394b528dd88037006c01081349a2b1a0c99f4cbb833e55a2630cdb31b6e318465d824917212ec695d9816943b534c94985552dc527ae34b80af252516b6108962683ef325c7028ce9176237d410881f688c30fa42388307075d117e37b866b0b5a1b1a17fc87b048e05b425783b305fe118423a845f04da1c2c2578923095e05b4123826d1d461bdc4f586c70a5728742aa813485ff091c0b684af24560ed417f82fd04da14ac247826924461a5420f83d72e552876034806d0e1e1bdcc8649eb8d7619ac257816d048e09b475189090e2216ca295d1df091d0f961f2851313d6287429549b5915a26d2383d8550e0d1ed63da990a99f70d541d94ca987124b1c08d9712994b096cae64a7f8bb629fa573c38d15cd214636c885099471b74c274c4183ba65a24c9c68532bd1c5e346871687cb1d3c1f246cd8d9a264a438c35510e130ee0af96e497f31a14c05482f8aa620ba5f9cedf003d2f46771801e8ce304bcb1e435986b219c25e6cebd003d2c36586801e974b0e241bf8d2a970f49a4397925096fb20dcb4c4b6bacde5e6a5a6c5d129492c7e37796f29623170cb514ae7823e5a82028c051306d2b5e37b975c901f06fc4074a858da654fa533c6872fdd299605695b294c30c0c0fe8304949f551c96e4a3f8bb6624a4f6c6db13da1a9c35297c9277527b636d80e90ae2520450486a9153623924dfc2112edd1dce10c86cf2fe10b664f092d52ab10b4601f94d882ef00fc066817702110b061f5997e857f00d4abc961a806b00d42b3814701e50af619a83371f150a36cb9828d0582416a146c2bf057a0a32161c6e530390b061649078817b1d4c05e42b5856a0b048f182d705aa3cda160c2b51e6644bc16c9140856b0ad416182bf05823d52161c2b51e820b1c8be42b5857a0b141618f488347068c15a9895057a0b1488441a38ee6068c16482d1226d1dce87590e905ae43ba15ac2b505761dca4b2c6fb0d8e19bc126481da93a2072451c66f0d8d21462e296b6909b437c451884d10a24372451d0a91092429a40ec24f0e7b087c18d4739af2a1b849ad8e588e571b447304715a39219ec97246cba876009c4b280728d6f04143fe860f14c62204b0281888d430974306964c845b1b5c07281ad045908f6092823c8c9721ac0c44641888664c217dc7390e560bea31ec6d10422189e2a485c128f1186e2e386098da2049473043e79cea0f9c8d643efa5ae0fbc320457d905223ea2b6d96d2b2d159652487008a83122446983c70e720084bb14229a982284450386db0a921bbc267995d012608a42b642fba2a62a1417d453b842208f225fc5d128cd045e98f8117155912c600290a8863f1704366864d0cb21c04527941484cb02ac901413f902e229c47e41378f1e4eb208ec429154500960d481f0803f007c26384cb0c4e2be408e8137027e2b4caa58b4315921b74012825d04aa2ccc55f929f14963db4948831f0c1e099435488e50faa5e242c680dd0dca08ac0d48b26863f047409f8ad3004a09742658627003e2be409b954b04b624aa012c4cb0c4e007c57c8137027e2b4caa58b43023a2b2436e8b1f098e4a84577802514c6041459d95c105f62ccc2e69873169624ac245930f29ad0bee26384cb0c1a) (ReplayFast.packedGroup 6 0x60049e14efd8976246c477818f0b2a186211fc6e70c8d04d611f81349bcb379477e833921e53bf67d3832f1f653b3677e9102821345fc766833926f20c6a007c01d001e0422781ced712e53bf68c3832f22b13bb606688049dc70cdc8884ee184325eac96e432b86564464193916486570cacac84edfa34e0cac8b14edd8fd60c6a542c54915093b2e25a830a9d8f1c94a2f4ebf897612e48544c418906310275ec29d1b053ade0cf91ee9d1b4fd4b9683c70f063a32755c8b103ca1084751d96f222e0942030c061027604e410f95e731d93a866818d109d330db483d4e9794ee216a747ca9d12f608aa746c2ab055a22c4c304e8784c2027c10142d583b660ca165c2cb059e0b5488442cba2fa0b2c8874e85823e50fa3dcc74d24bd194ea1c88a1114a194c45c86f10dba084493c93d7329665344c092911462328c3dc874d066e158492f4a6d94da1fb2741d6f52799340e6508cf31a063422740c4410d223a02681ccf10d9e08640e98c3904764b74a8c819f1302487c6838f6d2522292411886cf117e506c381985f11ca221c33f856725c2340a740c3f108ee0b020d8c1d304764b744c089cf23b2064c7b6955f006622fc1088455243e292494886dd133e215cc2f9519257e23942b381b10e9a1eec4b3c7ed14e2259a734c38b1b01102635a86b308161022732c6bf318e46ec06881848ae317743ef85709cc7002c25a83a90526190a730c54d27dd397e31f892f110e067c68f4e5b9496622a72cd9372381044ea2981129cab099cbca4e4391a611b26f2c10b2216456c1968fc69b6f08ac11781ed00560854109808100fa4b126d9c0e912f6282ca3893ba9b0f128c4ec89e125524b542684d618dba177407487df0ae24eea6acc1d928a2552c2a8813900c252a26a9cd7f18a235e436893e5238d35466bf91c71af1350e6d291c71b390e661cd8399175d35066798cf1194234244a58d0683f307e48ae4d3db316662215fc339057d34de69b8d3d21ee0cc47d54d3d86720cbc7db4d379f9a446419691649a6334c466a47218e42346a699c86706620ce487a4d31885a109c5ed4d2f8886650a690c219151a128268fc6dd286934768d6931b24b9346621481f10f234be43c84d158d1627e497c94870a353386424965a99af034c09c4cd5979e33dc2148cf086a301141a84409881211b2668c74b05a646e2667c6e90b2533360028f9f212e0cb48364ca98dca500264cc6d1318208aa2b8c6a70d524f4c2b84c81842e5d9263cc48504b65ad263bc89b25bd31c6ab586810d0a304a637c19f188531b61b18369211e62947f54c63897642da630c2170dba5d04a0d446988d21ec262ad4d900165682626c455189703744db405f853a017a621c2171366605a426c7b1109930fe2ec95cf2af930f6c159683152530de4b69588986b4a34585476b8f0e108a2ddc27b0ed62664a0387408037132400f8bcd003620d42dd4c3393024712614d82f0e01308e48a8c948eb71d743ad92d697572924c324b9fa43e542a5c9cbb116d12dc613081dd30f92da63688a5a96bf1b4416cc2d9259129ce9b088e49267064c019893331cd28a670f825919bd28769f1954d23b1280e9a1820493d72324495497f83b20964126496d8dba22dc3598f6d252208bc4b688e2920725fc4ed48df8392280a431c6d10e061f163438df68ec327344ec471983ca094a369c2172f49161610b85848233230c250929d289e278207bc0bf129e03cc07b8119034a24ea331c75124621fb2139c7512c3a09ca330c8bf042e5dfc22a463792262eba2afc43b04111556336866f2c9113ae006832286070c0c0d18cee895f11c469544ab86522f4a235c4ab24f90a3e1478719062d11a63ae853c82f71abc330817b02f21c4a230c86307cb1f0441f43db82e2485a1a8c6bb0c4a1abca5d84ea866b11ec1d943078cc2198a17fc14b0ac60f9211fd7b91d7e0ca48b04135af7245fa085c10b06660cdc19490fc8217042c7d683271f79042e19583351f49001e123816d1d4612bcb4e82ff04d209b434a870b0e2227ac4818495092e07741f9810b064a0ecc1d7846910ee21ac21f9401026a001c1e383ed04125b8c17480d507b6107a09ac16d04da08fc134410b8216091c257890302da0ecc24a84751245042e12384af120605b41348ea304da1254224813505fe1c444f5870b2d3a21dc435810b280208fe0df96d482175a7406490090a9a042a0fbd6210a2e567209ac247095e240c24b849502da3a8c17f826904da1c443858695026a07dc491843b000f21ac0ee823f060e3464419800724d211ac20f430790d6077433b8a730b661554b718461041108fe435887703ba27acb4e83a308d208fc33b8a730b661554b7184612e5508fe00d969d1a32414441994bb000e482c275846b0eda0b7c20f41f7892a236c23a825e826b23b4123816d1d460bfc257826904da1c444f588871206125c38586f706f2045409a81f7047e0c1c6e985ad19bd0c1e36d830706a2157c6658ceb1a2a4edc52c455f8db60de49eb853b13021e6c68a8df686a31b6c662853b13021f146dc430786f20c1c6dd8cc91736084407485d72e150c1e36d837906a20c1c68a43518b5a333a183ca23243e14ec676423f993a08fc5d48c4318ca31bc61385d7074632a40428c36847f326c183921f255250e432e823f1855)))) (q (q (ReplayFast.packedGroup 6 0x4a7c52a93391c4a4a546e94d15889e0dd41dc829b08452d7e202841716be1b44606929f14964a4468a8d7d3056363e23b8d469afb24447154d15882e3892687ca49149627347b68d0da5220ea25afcb5f1a0b4a7c52492a91c5a34069e78e24989f389c9e78e2e9807230c45f8e2e96bf1b4437e8c0b18224f3c55592d518e21c0a20bc417080a2d7c6018c4f253e292490f88b1042e02ec6e98cdf121a07942468e2b117e610a671c74d117e085ca8491d908aa639c18a9552989f0fcc36886fd18e21c0c5248a4b139a3db4948890d0752303a601cc0d178b4a7c10b8dd3261238b25afc915181a4a7c52492a9139a487c21b80bb19be0794240891b1c5a4f0c44f8e2b083a0ee48ec450d9186543c6a34417880a37f46278c031af2143410b86d117d6302c94a8b5f13c22a345d492d5178a299c20b87049807300c606929f1492273410b86d1122211dc6718cfd9c5630f46a34ce39c4e54246a24cada5ba337a601cc0d253e29249548c031b0231b69e78d7c989f313c6bc850d1819315ea8487613079313e20286d10dfa31c43818a49255224546bc93cd1c59300e7358e2c880b10146454bf5937a4e0a5efc255254110162028d9c97731234458925903b2094c54586bf014606eca588b12970f1e8c3cf92bd310524ce0ec893133051fbe12a860f2b4a503404f81030d8a5e140c7478d90323b4452487050dfe17946c78b71175110162028dfd08de1e34499477f8fde1dfa499c9330dfa2596239892a926711cc6e98aa119be38acc7b8ba92592278496a9851314637bcc0a8e0e919b1b44683829d084e61344ec89e1137a4b549c187028f1b11bc3c6484d8d7e0be241dc2110da25d5c712478d9ba666041be875b88e2351a34dc7c106b917a673484a289ab181cb8144059916367426a8c0d080a1bf4239862303ca4b9c24385e91249106e7158b25083517a61e388d30bd1188e94f8a49243e55fc66f4565949661922abc2250206164a298d21f29c910162028c0d09aa35e42868c8d133e319228fc0fd277d14360cb8dd2860b0c241ee830489ab11bc6ce447faede1aa4bc944178b9a2fd49928c02880b10146458c0d1af24a7c52a9339082e374c26a8e24882f24347168f8f1ba50b2634484a105922242202c4051ab6315c5ef929f14924aa44888da11236533c6cd4405880a11444668dfd0dd21bf4638891b082e11fc12d8ba90a1a3224627869b306914366bc929f14924aa448d851e88ff11fc110824f12ca151c2a68c8b022a4a7c5248a0f0a6236042868d708a634a7c52492a90a3f533c712450d902e582a20bc47f119a088437486fd18e2246c5dc8bd918161b4420b825b17521794c394417849e259408a854d1806205c2e6989d0ac910164888405082e35f4647953119c5101648d8c0d191610149d18cac880b4a7c52492a9080a533c66e44ed81ce08aa228c9111c59105e4888c1085931a74bbe41cb8916234c11086790cee19ac2989460838f5c7c4ef895713ba4be41cf808305924cc40f6815d1a2a1e340e381cb034e65621f7d1db0ca50ea68ec941b27c624ccaaf42cb8f72613a164c0830a3e129a05bc5e302366064910944680df11049b7401784ce5d4434686df1caa0fbc25c82672ea21b7c48f83a91caa2474346801724aa569c0c2806f096a11dc3d8880b170e042c677921d05963d247aa82c91e5501be36f868d002e495413395a7030a5d4448f83a90f62395448e84b508ee202c181810b08de527200bc2672ea23954b6a83ed0dbe247c133891717a226343008e55123a1a34ba886250dea497496b8d1d009e1c9c396801700de11bcb6c80b71cca1b1c2ab91bb2fcd02de24095a480df1a3400b8267131a180448b86df123e3954ba88d1d0e4a1c9c41d97d10e520ea43d8891d0c4a1bd445a806f148e02dc6c08d011a1e3434682845119f902de1339751123e0ea4426401784ce263430089170dbe247c72a97511a3a1c94393868d0e5a1ca496b925d009e0ea47d38bd1123a1bd4af880b70a1a485400a8017116a155c8fa862508de5b64af643a98dbe247c1338917131a180472a868d2ea20ea425a83ef0c4613b468e87250e4e1d6c41d8ecb02d63ea4237898d0b7a105cc718c6d21413ea61d496ae89db0fbc44d84ed239d105e48b868d0c4a1bd442095a9082b105420b82f887df49241f74fa784ce5d4472a99449f434f445494f9d8d16021c09b4f9b8fc6463a7cac69504b207641024f938dc24ca222fc06d0cd61b1c22f99129f1f4a7c52a9339149226f421481cd114e623425283672dc13e2e2e995fc9a67631438148679a664584433832d22213dbe09786030b6e2974361987e9eb7007c37b95269e831a440fd871e9e730614a4e810a888b098422294b29e6f5974b2b81849e67007c2da86f7025e016a794c00b002a04422dac4cb0b69036e35886b501b5132626484cb0b66007a2dac4c90b6a007a13bc211039209dccab4f258dde5bf22dac6030b693c8630a939695e361dc5784f1f872e61d276fd87731fa007cad24ecd9dbe4612195c32b1d9915be2ea84cf0add3c6606e82bc9e2b5b349704327800a3c4419390a89e23001484b4327864e41b215ecf11057a41b41998f9e9e23417cbf98f909e1f20746f2c30f211d0b4601f82d131e1042e0858de49e170c6ca4e8f0981ae092a783c8c3061e) (q (ReplayFast.packedGroup 6 0x24743c68d9b19ba4f2c70e478d8a1a26a448e852b154237f436d8b6b196a36642ec870514924cec3c68d5a96d726a448e852b11ea2dac7a48cda96d726a4295891d2796387a4d4ce251b3a14ac5508dfd135238aa53ac29116d526a646186db25da1f7c53a452b9c5a244429549a381de1f8c1878381067a268c4d489cd14165344a87452b954237f46088ba90a56366c1248cb48a5737f4074852b19ba64e4713452b9bfa32042954c119b3a38b47128917182214345508dfd1afa11dc6564d7d8db62dc42418deb1afa0ee4706870514964a44abe8e2a9c1b388445f94e12af912f623b84bc9bd710f477c4d7d8bb217546f5450d88de1432646cc8d105220647064c8d9c2238a2286c50d123a3232682caa5155228c450a96f08e771cec41f4c8d8a1a247c6464c8f8de215244149611154a42145544c6d9d0655f49438c6c991332245494c8d9c5614347aa8d9d154237f4b9d8e249913206c58f4c118422085c65a4a3f81d228fa607c7df0bba27b2605d2911eda656a286c46f1b3a302c286891b1c55302e70f850d18e22a846fe8c0b191a3224ae58a49255224449e78c8e9817387c2868c71154237f46828c0b181e572c52492a912224f3c6084d059c3e14346be8d049fcb0f24ad14d45842e5e42286cc8b1b3a387c5508dfd1a8a245460688bf042e4a7cbe58a49139a11dc2868d489a8b31c410b8d449fc720d47b74d45917e30fcbe584771a893f7eabe970f15253f5608a96769fa32734a874fc5a9b252ea550c46f154130a671693df1af12a866ce8aa11852247c7124fc1903a00127dac45506c623e26c7c30f1dc130a66c78c8b08f230a46018e2b2f262a4c95493cf1c593eae115939502b93d5648b8e2c987b085c36e8c3c9e3722fc77ec6dd2f264d54bb74c79918664fc9e74c4b89ea0e34bb94c29922e2a862ac87ef1c3d20ee36788bf18511fbe0b28c8a882f136c63c44058faa312a14bd1eb0be253fcb15829683633c6c5244165880a37f420b8165036220ec3f78aa09bd31d842294aa19ba65fac550848d03b222c4bf086d104aa4acca1e825103be04bc00f95a52686136c6f4870514963db4968819f0876080a550cba90da23d523f7c83b07e6105c0d881d902ca07a42028dfd1f56374c77e8aa1091a22c4bf087ef1f822ea23f7cbcd0fdd2a865508efd921a1fe46e981d908923bf45d482551e1639946a34fab90760fcc20b81b103d210142248dfd1d122ea47d58fb5121a3f0696489d913b627347b69291075238aa0a8c1510e093ed62028fab1bfa112420b81b11d122ea477ec6d1259227644f092a925aa1c0c716864d278520ee0d88165082e101410b86d110763bf46e98fb503b2112412a8f0b0a4e351c7dec30f11de3c4277ec83b02ca1b446e98efd1f6b2ea47aac2d91c493bf62028325082e07a410b86d1028211ec7128e2b09ab22fc42b89cd08a6135422a48cd8da2556241dc40502ca085c41d88cd0a4e374a626c0e707265e92466c4051bfa105c0d8883b1af211243fe8fab1c5622fc74488cd1751259e3a68966919b085c36888cd25920e241d1829113b25e944e68c4c9d131ff430783a714c6041412a8efd1d123d527d5c1651ba5259e22a84530f76259cc744f558ffa183c1d38a6304aa4f6c7aa483b9af211ec48682171a8e3b2c71641b19bfa101420b81650362374c41d8cde92c34b7445f95452f25135610b838b252a0c4cbd289db1eda4b44019896131d106c60d884d48a4f351c62b8e2a89ab085c3688dd31a8e337c546983c836306c47a48fab09aa2ea46e98cdf09d7085c3688a8d0946134c1188151028a1caa269c9731eda487c52584d289ab374c66f8105074e183c0ee843b0ffa085c3688449151a128c27580ab04ca0624744962b09aa3eca275ca63074e183c3fe810513320d7421d844901b2164c35984eb1f6602a41808189061658ac29398830376599a7d9c3831a0d13aeb6484eb29853eb61d393451eab3bf47aa4fab921a3d220d8cf49089206c4486847c836335e47a48325121a374c66f81b11c553e3e7b68f0793b64b2277ec18f03165814b15888082cb10140b2891508ee244410b86d119f92a560028a9499fb33f47124d01949227348ec4cad995a38ac6a38981117e64f21d2c0dd021505966fe8405082e0e947a48165175238b4383c6d11c4a17943828a49255234020b2c6fd02ca1954716416584ae10f424092b916e23e3cafb98fd256e3b7c361816b02e20594743804f1dfa248232ac8c304ae1b446bc8e25114e553c22086551bdd0e966fe8405082e3c1c5d48f4903b2095c71688c31f52246c21e848130ee076412b82512572085c5938e2b30ce58046f786670cfe5b342f08b69084265e43838a4900d6351c3ea89cd23f60e9408384569f53246c6bc88c30da238accaa951327c611047d3c67f26053c1e6fe8405082e183c7838f491f1f10f4130848125723b7c95b86c31d0e040cc6c4f079bfa101420b8d7912363d246018f071c593d2671693cb19bd3c1e1d6891b0c1e098410b86d1279a2a947b689cf25223c1c0cf8f4911ca115411987d5061a0374198958f2f7a5e241c38f5593320d727a4c1d925662ca459598ab037606d49d04f07914e085c22284771e0e0e1a765c8a71e0d39961878f109cab115c1f84cad995a35e25afc2172edd105e20b8b5f181a) (ReplayFast.packedGroup 6 0x4f9c0f84a7387161f7c53945e992ee3db497c89db03e217a2606c2910a4d1fbe92596ca8c474a4450387df2d1e18d42b544dba9f604cc013441b90e2106c6068cdf09b64e8c4898e1e8a4f476481d93e289b7303426d841b19be55fc4c48aad16422c9443888471c5a188c3298b228837149c20d887109b630346478e1f253e292450787ef032e35e23f7ce1f0fde01bc95092e72e5a09c408a812f1022561c707441b90e2136c2938c0d191e387c5908e2d08e6106a647cb7d16462c8459286dd11723a7c6bc997d17520e24251852d13b2276c40f882525524a449e08a59309e22849c84bc58c1660e2293c4db10e201bc6068d9d0a4e31c470f8bc5121a387c6ce8e2b133e5cbc45f8d7903ca123445899748a4f149c5bec9131c592c8e48c8e2a8a4f24644618217108e38ac36e8e9f0a4e2c8c5d483890a5a5e9441480dd01d2383c6fe85ff0dc21ff4a004b239af2079436e88c3042e620470788292c222c8c5528aa91bde3db44e79291142a4f8ca0d88e529822df2646c3dd06b9322604185cb02b52fae2ff83c70a9a50a441986772eda4d625bec1a119c52c8e12e98bd26b61ad46fe824b022a323a311cc0d0c46387a438ce25013b02740378dd317d61a541c5887104b22c8c716881919122ea438e8d9d255a632c6bc8b7d022a533cba98aa91bfa255c8e64c89ac2662046fe8e0f1912367495698cb1af204544539672991315242e186db10321bc410b93cf11863412591c25903b21a546e991c9121e36747158b23175232049648dfd13b25d4c9ad8a0f1c1e37bc636c81b189f047ccb24b23917e1b7410b9613310237f45918e0e90e3374c66f88710eae38b2438c38b10e2304696d8ba890e3584c1318dfd121e38ac3ef8c0330de36746bc8489214221c48644c03a6c255f25f5ce1f0da201bc6e987ef0bb2257c3824b7d8d2a1bd40ec96eb00de50dc12c8841191a00648558e9d12460ed43718713088653f44f78d5909212cae10897a488230954b3786652e4a10fc05481dd25665e5c0da95a52b8e009c208812b00e52ca610b8230964f122c2b64b238b861c1e644957c813b389438384db013a2c8c2398d9c9647243c73d8e2c95bb5da49da979092eb1c4482247079c4a303426d8e1f0a07257c94f429793ba19744ba409d813a136c7158e25181a2c945908d79039a10a474f8f611c5a337c38382a11b3a122c28187df15ba2ea412e98812b2e0a5c7074503981a35e474f8e2d08523d8466f8b25164207341508d9d0916234c1108b27164601bc6fe86e125820e2c4ec89df141e255c53d87231752071c6f786930c0a2a842818e0e8e4709748e4866925fd0a8636e8217117e12844ec89db137a273494891d908aa506c47283bd0f761f744478a810e4622a4150840695bb5c7c9da8d608a0717c42818f9316fa3b3ca83844695b71b7423f4aa19036174408f885b0b42056453bc7d527e11eae42d8a7714f2283c94893210b4111a623487aa93fb17c4281950729fd027603797c700de5dd404e4945939e343204ec06f013a136c4a289231752122496d8cdf009b11c402641c78bc6071a4a2c4db013a01bc495997d19be3894606891b839215561c5986c825b1224bb884390cd261dc09692fe89b701bc6e9412d878e1834370972d0912234cbb884390aaa19e40f081e708320a9c2ab854d1cfe4844994812d2b4605b40b084db0526164cb7f830a8aaf4fb441f8e430a9e1f042ab409d813a367214bc11507162c4204ec09d00de0a5c71586a31c49244636d80e91f1e08c2351d57d15962a7a14bc2171ba237546e78dd72afa2a4c54e921f141e25ec9dd8ba9052e33040f2848d04ba62041288fd51b890a5e05d8bea813b3674715806f042e37f445f86dd0d46374c7128e1f1c5a337c37088b103ca12343e9891b17520e7c77e8d47013a4b244ec97a51da63b548c189d701ba244204ecba9164e2c8c71285e30ba237bc70786930be247ac9fd8837026204cc3158629013a0ed414b491b84ba6204c5e8e0f1bde1724862491199f65eb23e9c48d03ca22c437c86050e2250f4cb782510d7e1e04386867c8e0f01bc49546a380de374c7128c0d0c3307241c599668aa73e74043894513f901be0378c8a8a1b154c3e9445189723f1a21ed2291c8501be2378d9d00de246c30c843d0a1a01bc2288915154237f40ec82570d462ea410b8257075a11dc601870729ba24447658adb1a762b74c6a49119af65ae468b47079c5e5ae46a446a381d2622c7d48a4b0d4638ba30cc61900dd10f603782170c322a846fe850d00de114421e82e1175110f612b8481256e4ae436281d904a210f4c3b8f332b4a5804743865587ae5b3230cc91f1c3d1146228891b00dd11460378619196a114448f8d9888a3367c22892b51b411866037891f0c3223d47a48e1e8c3338b4228c91500df38946ce8aa11bfa01bc5d484510c3224743838e1e8c33244448e80e9042e1b6c71195d9119911465508dfd00de11445d4452bad2608ca228cc811c5501be286806f123a11442958aa11bfa2ca42ec865511ea2dc424098fd191a210430c91a49653247470f406f88a214342958aa11bfa304447a8c6d16562ca46278aab25aa01bc33f86952b963882228c451154237f423b82170db633f2608c25716d710f42408edf135306ec743478d9e06557a295c52b1352))) (q (ReplayFast.packedGroup 6 0x568c34c88ca84ff1a64b9e4023889609fc0118a7d05fa29545658c1685fb18b40d484291aa5008e3168c710046576c60942ef8dae4dcc93d899285d705f40b49596850b276c52591c7252a38c2011d263050a3db40e68a4b1aa1007624d801d06f2008c14983d0853f1c5414f810982da09c2011c01d06f2126c1e8848d03ca04243d883b5004604bcad692e282130bf41758468803b042424d801d04e2112c17788b1091a079417bceab1d460bda177c49b04e218b463884471a6209fc177909e85ef0f4c21141098936007408482f705ca11a44b2849b04e218b4638827f05de427c83a83e907aa40ac84e81a907ea2f6a234c8b1091a3a6a084c49b003a09c43168c7102120a4c38a827f05de0f4647b8a7c85df2d440d4926312ee4be40f88e6884ff35745f1811d1b49042624d801d04e21be431682ef106e112c13f85b12c560424458848d03ca10e4bf0943d083a1afc49583cb06d619f423d83270d322b943d0410989360074138844b04fe58ac1b5810884ff126c00e827104fe0bbc22588370936491424d801d04e2093c10f832307a2042619381088897126c4b242ef8ef2126c00e827105de483c4b2883f0f820c9c08488b1091a079421c893124b24742177c77909360074138883f241e1f041938b27021209fe24681e504a1042613f8eb4803b126c00e81090ebe498414982ee821300743d88109025e4b8c361844b091a1c62225c01d05df126c69887ca852722c424684ca8213112c00e810900460a4c1e8949d05dd0a4e97287150cce19dc457816702de11a2084c01d052627c414f844b093634c42238eb506fa440423e88ef02110a7e39d92e485270074011c7792b7e498200ec0230c560a7c09791e72dd20a4c1e8862b053e008c097801d05dd18ae3168c7104fa09ec5978abb0e6a06a405691c70602293421c92f903e22baa265c9eb12150a7e14f83d189360dae477892a853f0dac14f802309360f44225c49b07cb11ec49543d1824e1be4a4e950d241a4b94110866d0d8e23c4495429f86d6007c011801d05270a4417282932cca0a7a00ec49b125611ec24d892b004627c431683e509160c6c18e800d003a1cdc3e581c307a223b421283f087cb232442582210e790dae00f80230df218b41b582f7052a0a4417282932cca0a7c09581272876009c31583e511a2233c97587a12ad90f96316948307ca091c75a8005089634f21f2c90b2b4a199c33b88af267a05bc79d98592cf10a7e4f8849b125623241f2848b1d6a29f452a93392fea0a7c60b43e5921619ec33b807315150dae01182ee84ff09fc1ae42ef893624ac464847308f6520c75a810b04ff037468640238c5a0f9409782ef04fa0044011827f15762cdc0e181a907160daa177c3e5025e1de417796ff0eb217f497191eb015a132c404818902022424ad842ef8ef20f9409787a91d2a0bba3e5d2b10f953aee1428da49d2b20dc24d892b08e611ec18e47a9852a0a4414996650f5217f48f596b302220622686c6cb1eda292c53ec62d18e21b5c38187ca8d971b5c36547cb9c62304c6be8d7e8e77122c33d946085df0f9409787790c5a31c424d86d71256242448288f108e611ec76781e50872496420e842104a60f5c177820f0d864b8c3d496e90eba3434545805301ba08c47b68a4b0e06350c7188dff1d2a35321f2c7790e760f921b5cfe120820dac81f446d8916088423646cb84562ca40d48be287cb1de41f28901120a242424d892b003e1de437c847308f623c441f920f0e4e1f2c3d480ad14fa0fa41ea82e505265694a1186cb02c23aea365d3b123fa1b2a53ec01f0c5a31c436b8ecf03ca10e492c841d07920f5c05a80dd0a3e29f4193816104a6083c1188f6d14961c0c6a18e311d2a37fa53ec62d18e235346938d3f17a6353c10b85cd035229f205ac6d7021602d4769cd2717a634d431c81a91f113b3e1958eb49d773aec0138a8b0cde46ea75dc1e32cf53ad639092b11a993a7683a90a7058e3c32743c8432c563c2272ac0e904e5006e265801a979710a42138bca85030a04008802304f6070c1f84531a77614c44b94e2f8faa3952710c1d90df238842104e298946276471289da9c4f3e3c9684e25939a3db4711d2910a4d3886710948313e21af43c392689c4312340ec8783222e0ab412980710d7e2c4a70ec11506ed38462b08ce29c1b3db44e792911819373e35f824a9b8b1ad41254cdd99ba048409181cf035a4b126d1d35511c136860e989869b3f047ccb28a111432273c99c89b123b212741fa837693ff10a4b8681f0936711c41d94815861e4222158c9b32a050a7e6c081cd08520a145518da281e7240c94a4055835a069461e838b117e085c36b861f252a1b4cbaa89d913c218c4444888b139a115418a831301e6253449a893700aa075414f876f115213fc40a82b113fe3ad44848eba9b374a54bee8a729b3317a49314d7d83521a1468c4d5b825e4c526acd38b11c9352645f99749a771b5c94f8a4b0f36264c26692911eda06a424681e527162c2c11588e5041e03743ea943d04a605bc2c84d1791a2153ca4187c10b25343609785f70a9a64b45454d058d02257e4af870299fb0e2cc374cdd842208bc3228a1d12e63db490f89db251e128425181cf0736492a08ec1cd0239336e40d959a996b08f47928980995b47cc9314c8f8852) (q (ReplayFast.packedGroup 6 0x1c44cb782510b5604e22bdc399087213821ccc1a90af60e6425389db13ba3db497c926303da02046794399873e0e64685457b971a2de4931839927c10bf624d8071003a243c026848d11620794bf081a90df21b5c12e9881287a4ff4cb7921904a2007c10786bf0f025694117867d1eda1c344ed82fd2062123445881e52fc2007cad28041031e0de42538545884a13861eb841c85fb040423e404d891a0132038c01d122601c417e8be3182e00741fa88bf07162f6c55c8abd003a1b5c2518a7301e61b4c4ed8bfd00aa037494886e111ca1f54270846118091386370838b0946277c53d895713b2283c40d8aa11b3e18145fb42fd80e2305c5ed801d05fa2f1c263c5350aa90fd64878c1a85fb305c4878c1b07160bf45a9929513b607c4184c47117a50bf6245825d31021c8cacb8c0517fa04543ef8b1083e33db49488ada80e3007448982fd003a07c46579899121e01c20f8c1a90d0a478421481f10f22339a17ec01d12260bf418481a90d0a35f46cc8d5c861336041438da885fb007448781a90d0a0c2400e890f05fa0de40d48685093627fc23883f488c317cca0043f59b020de424583b31a360974c4087230fc2565c6ba85451ad90bf60d4868505fa0c2671c8d191b050bf60d48685003a05c42388d810716346c3f082fd1716039c2f4822a85fb09743919326853f11c468d417183521a146474161933a08f2014c361139a113a00ec62d18e21b5c0148379003a0582011c8b111a61224bc2401d803a008a038cceb23c2360a00ec02906f200743168c7109361b5c084807102c351946094109916212340f297850d8a50f4084825280e3126c00e8029014e014e435829e80530584029802907e62ae455e8bc71826126c135801d0c5a31c436b87031492292c5268a55243e3db44fc933900e22f8c27595db251e542c9688b2909462d4c0e781d1022a02fc0d680dd0af606140c589c500ea16f43018615086630145fb82d7275901c63168c7118261b5c3818a49243e2f1c108801d2e5a20d411e8c0480530584014405382c2008e0d4801d0c5a31c424d86d702e2008c486972d00e2250c43095d519ca1c0c5258f6d0f364a44115938b1326037447284cd0ad216446694023835218b463880532882008c97d41618c5a31c424d86d702c2122c24680a718262f8c38195db1492292c52a84251a6227347b69291267260f475a82910a4e09fe23d8c1a82c300743168c710dae0584609870304fe22c40f2890d183601346a48be284ff18b463886d702c2304c3818a552672292c9488f6d1492273400e849b04fe2f8caed983d084a34c475a82910a4e058a13fc1610c5a31c436b8c130e06295499c92b109460df4238872082c7243460d4161803a18b4638849b0dae06a40b088b103ca24340268163084a10741dc827f0e06292c7b6879b2522498c4c98daf27162394117822b0ad2083c6c9943d1a7609c213fcda5143a38d20b1c1a90dae058c3818a4b14aa3db43cd92912672498c4c98daf099a4e2c25388e504560e243ea856901ba2e34bc48d9282c7369493193b5094105860d4801d0c5a31c424d86d7014e234c11095bd02c61c0c5248a4b149a283c7b6879b25224be44c984cd02c207bc0f88aa300ea109469883090f4e0c046b483e90a2621e482741618936071432d81cd239251841388161022a04bc6ba94251ada2434bc48d830faa35620b1cc8f1afd049e4868e34814f06a431680a7039a10a409340a79aa6357200ec01d0c5a31c436b80a706f2058c609827f178d058e24d896502e1029e053801d0c5a31c436b8163091205c460982f7982e2f1c1c5827f84225fc20b8d5d50dae339465b8cad0e05058e05388b10936007413586d7099624ac239836b08f60a14aef8f6d0d96662c5e98a511a4d049e5518eba814f007401440719c6a306c90d8cea80a718b48e38d511826478467240298c5a31c402981a92882008c0148aa319c9014e6098bc72b322f6a011c4291afe486c657401d8046049c24d892b003a01c423d83b0803b01c424d80230526079424688b12fc2007437c862d087211a420e92592c761e0c1e583c900a6029c138943d12621afc8e8813904fe16ac29f84c709c2136a053c44b0936008c14980532c560794458848d08721074234878300e218b463886d7074205b4097816302e250f423086c31256333466783d71da5014e01181e51162123421c841d09360a4c23480712c76496422586d70c5a0944129827102f2060c36183a1014e24ac1b583d7050a333c0298f6d0f3613344c98be317a635145fe4071804601c4093c3dd03ca12344589660814f0794bf0825315161b0c00f88cb25c61a62038c49b0046079424688b1014e01c413882f680e3029c24d80230526079424688b100e2445c05a40718046079424688b104a601c405ac42307a611a2038c44b004622c4246849b12560a4c10f88430d861afc35a80a703ca18b463886f90f060ab4af780710cfa1a64971883f0f8211ec14280b51eda037436540a78936008c14981e5091a22c4bf0844b003a1be4316812704e2077ca1e825112621afc13f8e87093624ac21c830b24b2029c23d836b29b2009c0858ae4824f008c0f2848d1162007417e8127025e007c1e8d7e1087210747f2830a85fb008c0f2848d11625f8400e862d23a6094c10f9847015a) (ReplayFast.packedGroup 6 0x8445448f611b42067c21294b32d2d1ea66538ceb19a64a5460589da8f4309649974759899e332a038c7a100e21b5c31687a908e211ec3e086810e064ac45248a4b084a109c90f89cd1eda4a446a08759052232dc2938cea8f8333946d28e3523963d844c08425084e3db44e79291181a34223d4c6d70c5a35fc6a88caf0d022924525921f1eda519495883830eb11e8603886d70ef21a043818a49243e1cec3c8c37d28c91de66bf8ce51a9a1d7e108837d1b411d6600981e90dae084449f91cb29ee14ec11881a5035a2bb4574843303a24c4239eccb719d622fc594833711c91cee68d91cb194d19b62ed80e91d5d01c6336847b00e11a661c5991480e31a6434086d70e06295499c8a4b1eda19b403880131b0611c46d795db25a24b249ea8425033e2ecc03c8d108d3319b4038847b1c6919b603880130dae19b434086990d021b5c3818a4b1eda004c24d946525620fd421282550e421cd4968819f29665f6a39ac37d1a4d1c861be8d548d3363dc1fa94648cdb076471a8d4d06fa128c4ed8f6d08e636945af8bad04aa3c2c7de45e99716109c5bc45b18cda0df46a6407984aa52ca038c07111b6004c24d86d70c5a064419285b1094627644ed89dd13c227347b6929113364b548e38d511a862cc459686d3042e22fcbaa91d908aa4b44472888b07761eec18981ad0d3217a407487191a12109c495884704e61fb416e8a6b00f20d1a38cc443052238a234cc0710b62128c4ed8f6d0dae18b44f092d51a864b440cf9291117e23946a886d301ba471c5968b310322004c0a082552cda342414e86991c620e9c79b90748d331f7c02a45b180e20644009866d2562109434c8389087a0a442d84699a5621a0436b8703149227345258f6d25220e0c1c5842506f2004c31682550d921a6410b88bf08aa2ca496892bf0a4e0d7c06e86350522266479b907c8d3309543168d9119e636a4b368e89033e52fc6c9466d86f218b45978b3307160e0c1c48e311a122eb4744844301520a4412a86c931aa37fc18582031be2384c3c4819f09ea16fc512462b965e2ccc1c183891a122eb412a97972b491856bbb8d268b631b5c5d68b8d0d021c0c07bca491c4a292a038c4710dae004cc7b993b091615142f481d928c2126c30a80e701ee0ebc03886771f86043ca8d8c5480e3234c972883510c2482462a8071021503de15986d70c5a004c46d98f73276122c11088d32b7a15140ec94610bd21854c8f83cd01ee199c33b8905003a53642d8951b026204cc3758949004d16c636b85b101ce211c36b8b31165a384c2518fcf189a3f0c4ed882710421aa443d929111c63f2c4458889147503de24588d32f0a03da30ac5b11a9917a65d685b18d0251922a2c47107e910f61c4838316f10fd61c4837d170903de0ec848b28c24cbc46992e510ca4824530807187aa11b200ec1bb1a5d004e009801d07ea004c07b8bc7087a2f8c00e807115722af41f985450af71b5c1c58c3d1806659c59585ad2d4a337207bc013003a03dc2a2c913182d03de009843d17c601c400e890f183622fc0f2848d0dae085c55c8abd11620fcc1c58c3d09465e94baa8a7313b2276c06e888917fa26b44e68f6d25221f4c37091d925a223941dc81a5035a1f5420e84230786500421c829b137230145e780f7324110f60098545178e0844038801d1226305cb96848911620f1cbb092db071661b46028b53038a180441c977108460ab400a961f0d8610f22a2c04d00e1004e00e891300250bf65c68d911b2e0e24cb293ab1911004e00982fd003a243c172d5d519d5004e17e82df00e20bf4009854505ca1506aea8ce685cb01c421292a7038a126c13481a9003a0e2caea972d10222dbc172897712f24be453d842f1cee332c9ad8cd285cb08ac073839880270bf400982df809e25cc7b6921f13b60786abf812da52a339a027c1a90dae498c1178211196d004e17e81a900e2007436b84890a8a1094746804f12e6487c009957f19cd004e03883c705fa151421284891d1a1b5c00e81a9009e25dc5138bf9110e11c49fa972d11b60e2c00983f1052a0b9416f9047205625d4429893d2091013e115822f041e08442388541194e04b40778cd280270bf403885450716109495381e1038a0f1c24493592d9a3a34b96881103521a1400e86d70c5a070c0278041001a004c096843d041e08bc4b9897712f211c490f92f9144e29ec0f789930af616f4289853d2afe332a2bdce7110b61f7c69a443dae5a12241e38471087915160d486d70a8a07140e4977119ce2b345688ca10716129c4ed89dd1eda1e6c94892f9271608ac4c988e52f2615a46db454583521b5c9b9896b25f23db494889dd271608ac11784a711ca084419b839988e2329a17ec071003a243c02682fd1c72208c6d742fd8a8a0bf424d8071003a01340f2848d035222c41cc8425085a10741dc83cb0bd20e2450e8469091a22c40f297e1121e36a46799259054e16c423e86150af64ff481a964f0bc636422bdcaf91b521c2c387862b0bba178c2bd8d928c5736a44ba8cfb06a6500482a87df1b2518566d48d970ba22b9c40d903512ea364c543870b06a6345c41f45b183ca123438889310b6117a650e8b8c8733151417e8071009a12340d483990872412a2bdc9fd1b21151617e8071009a079424688b10a8a15ea2d8c1e5091a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6940d6928f2a16074405f80e3056610cc4e4929516722cd449d40e387160e0c68540898052016c03881210422004c02a843b03ba07a436b8b31165a37fc71882851eda4a541c592d116522774b138987033e06940d680e313f2048c327865b04ca0d1c6f88947099e175428c851b0f1e0222090c071002601549be862d1b4a350c6c98a49149a295490f89f926722434340801300aa4df457b8af3042210ec0ee83f303d21b5c6d485d9047a4b0429d94f72bf2365c0918121039e07fc0cf81ad04ca0d1c6c889c3099e1fec21941ffa97e4c346c884cd0d2e02ac2fe924080e3004c02a819926fa1b5c6698ce5196e1a04381821714963db4bc8847b194d016e01488c9002601549be86f90dd2066402d862d03ba24343a4843b1162414436b81ff04220d440388f6d1652037430d91c7151a292490f950b022a0fdc1089295047a385230dc6e91c620e2cbb096271c2604541fbc5f728021ffcc18435184224df44868d431b52292452a921f267208f46cb97f51006349a0ffc01300aa066448686d719ca3414673419983ba10ec4589051091a11a412a82511d4604bc00f8410831320d49b44161847a384a038c98114960a14a8591c7022a08f4c1d8e12805301c4009805526fa10ec0ee849b0dae187c495818902c207fc379821106a200a44b984d31c6a37fc0cc94ed0a92384a014c01300aa07749be843b0de608441a883f303d21b5c118822f033e069413283f70c3638d47038df70d021c0c690946507061b342e98a49249600a4395461b84221bcc36b861f117e186c0cc89d91526128c4728561146219844c083612a15066690f94ed0332542a30dc8bf0422004c0f486d71bfe1a043818d2121e21dcc1c187ef14910fde10886d707ee186c71a863d1c31186e30f88bf0c361a043818a49149653b494897468c3732d470943f79bfe379c30d8dfa86a31b5c316861f1b4a350c6d78d9314963db45039291046208bc0cf82651b221b342e984cf0ad6158446e8a3083ff1b5c30f8ce519d632dc66986ed0d021c0c45f82172e910626038801300aa10ec9be86d7175a2ecc5b78b8d0d021c0c2698a4914961dcc4e69291087a30341fa4161893624ac009805526fa1b5c316871904221ea40c481ff12e6058490f983b022a14ea0ffc60f0876077436b862d0462037423e87fd1f5a298a0c4c719093624ac009805508764df436b862d0f520624a8d983b022a059ca8594b127d226020c4c62d002601549be849b12561c643d482110c1e1b5c0b0823106a2037434b81ff07ee21dc3fe86b703121c8408a968c87ef183cbc4899908fa0e9c1ae818901a639241fb46b7917e1f5443b88e503122a4c08a8b9e82c3134c0b08e1286a310ec9be81dd0dae18b4118822f01ba067c104817d02ce11f40ee820904ca183c45886f914c61adc1a8890931f11ea61088d431492487c29d823d022a60ec6cb4719893624ac009805526fa10ec0ee86d70c5a33946758cb70d021c0c10b88bf1492292c4e68f6d252208c411788e501ba067c3ea82652f122664293407180aa1234009937d1162077424d86d7125601c45d68bb3171a1a0445f99750e0501c624681dd087622c48288255179a1044755405580e2243c02a448f99ce1a64c37410d8d2a098c4004055821a004c03886950dae01546c1848f17160e2496d8caf04b21e846ae84a3042e22fcbaa871913b2276c4ee97a519e227347b6929113f203a496888e51ada067c0d286350c621b849ad8f9519c61c4c6b480750b7a1e3c290448f9b06244cb098d811ada11c46ae844d917e29ca02ac10d00e20154226848f00e218dc1c487ca891f01c40868055089a004c34a86f90936211c1c5986f19d61ea42478cb70e320ed46508ec3053a5b5c89847a988e20432226c0130d2a244cb098263100211343d48ce69047109c7b0444d8dae0e2cc378ceb19a629cc45f827388e232da02ac10d064a004c03886950dae076412c87a1089a015431b8809042e0e2425186d313b603a47b692d1033e3e541038075084a110c4118273122638e2139c4a313ba266c4ed929113b2273445f845511ca1eec13982dc9047244c6854809922636a202ac44d002601c43d0825903b2043434a849b0dae211c1c584a313b63db49488055101236bc968819f1f2a081c22183b52cae344475e907490130e2c25189db25223db44ec8a0f139a211c34a849b1ac2188c10b88bf25a21b4c22a88e5033e037418687d5040e110c1da8c8c8c47364c370935b2ea61c4c6c88d970b7a116627a811f284d015636b8b8d17662ac455a80f32afa0152226c01300e21e8412c810d0d2a244cb099881100211346858da91c72380c70a93d5042e22fc79289da889b004cb0981410716128c4ec89db135a26f422c8daf1c32381c688821710363c9475e842706ea11341ff44598946276c9488f6d13b2273436b8623042e22fc968957d08b22c6402a46238dae364c6cb8d9b0b86188a400c44314e91fce27a878f291e27723e5d86f1226339a3e0cf6d139e388a3d4cf61084e342a1cdc39b19e11d7e40087f2821b01c400986d7021a346c6c1875f195e1e846ae8c3d122636023afc37d04224b6cbd28b8b01de584c6b6410d80e2244c038810d00261b5c3d087a91a9e1d7c67347a98f520fd4c378ca719d62dbc94a81f113b51ea6b0982630f52) (q (ReplayFast.packedGroup 6 0x1a04b1b9513050f11cc67540a7839e04748e38411014e130c009849b15ea2be46ae8be304aa4ac4213828719e510460e786810dae1044a32861586fa0a7a208c1cf023a471c5258f6d14924aa4340951305924a8c958938b084a109c0cf841104aa07641e68821040601e4959801f15aa4d0a208c47318350a1ebcb8614839f073c5d6811d1afe229c14388031b490a1e0e78bad1afe24dc08b811c804b0a1c01241cf823a35fc45386d702e2304c20881cf1b4a230ca7993cd253a33945528425084e09547b68d092f7e08ba0e7cd7f039e24de2398e348823229c5978b33041e1aa41088217253a33946d2842704aa0764bf283cd1a124acccc141cf823a05c46098b2f16661b5c98f93df032a4bcc5528ce51a1210947b6825503b252ccbcb92b3330904760098e37023a073c5da411d802624dc6d8811d082238da4a1c4cf1bf1104610b83f30d02004c5a48b450dae471c5248a4b14aa487c7b69339161608c41178c1d035a06942088ced2a164a3c69080bf03a264d4a32441180262d1c5a584111a260e0c251493788e623b249ad2db176923b6009979e91bb0e0c689411d802604745da81cf1c6d04760098d851c6e04746d88013050e307436b91c712964ac45258ced084a109c7b682551a265efc968411d8026361471b811d183a471c1e68013168e2d2c5248a55243e4ce48e58ced04aa08840ec92b32fca009c9ea97971a250476009811d1c6d089e113972a919703a4bd248c1aabe1584c27488da396260494889cf1eda126c79e8527084e11f41488d0290a702a4b954839904633ba3c8c38327ad1406340879087870e2446182170de21b5c30f8803259201ec38e97a5114227644ed881f105203a406f89d71eda140496889bb034a0f0a3ccc4a309fe276a3a9cf6d0cb51c660ec86fb29f6136c38c80268cb7126c9e68aa5139e4a4441c45fd808a21d42ca42f5af4a196c25142efa69215f2000c7992b16000213acbcb17ad065645c85fc804b1bc4342861f05ea07340128429114e0bbc4b4896b25f228bc2608753137a4aa43cd988d04ea0654201484ba7c24b42421c0dd2f111f2e301812f0a8e16da27fc21711721bc436b861f1eda273c9488a312abe4f8c95f8ca30ac21f2a0eac935126e075427f8a009073149c148847c8fff20a43ff857c906f0e246c348278c0604bcc1846218dae1882410c12f329d200e96492ef27851ef646187bc8fff46fc47c47fb914e545a3bbc433083d18ee57d94ce832b1ddc0ca4621894627644ed92a91eda1e6c9c586210c7501ee10b88c300f51fbe40b871c859310a416447cb834a338a3dec3f724c51ea67c792628af749e497a857b23dd1d262128e0c8e570964ba947199b9e493a26cc5910b261364a35425f989a097a366c5d1102e055474b45098be61534b0f82ad0a121e0ca14462d8be650a2219c67d0f0e2a5a174c2b305d210cc8b943c58dae18b20cac8830d0a1bc436b861f0ed222344608a8111fa25c43de83c5032a28da35bc25f0946313432dc9d90d524c2a276c4ed04bd18f60738e8f2f2518b6547943117f1186e2168081270d185624895a48bfb109c94d459fac223c94552452193f614822bdd629034a492a28cc1a906a10fde4b98f6d07c7273495489db26010d461c580212fba128a142d2532ad108f6ab3863a804b1a14012405590323602014c81911720f8a010c81907c5004e010890f00524b6c01080130d2a244c01481410dae015411e8699042e10ec0ff88b103ba0fcc6758acd15a222fcbaa8c4d094638a44458889194e27644ed8291139a3db494891d908aa4b4447283b903260f0c3dd819f083e26ec1048a5f0ede596211ec029002601549be843b004207fc090d2db196d00a60108913002601549be843b004200a434a81dd0dae0484c80826301c6081c0cf8903094504860908bb283ff1a5475381dd1162414424689ee82432ebc55a8ab1002601549be843b004200a41f981e90b5215ec5b740298d2a07745c689132c2664041318da91b2633cc103820b268a067c03a8d910f1e4a2a010c021005204840e7823c824307fc014805500264df43168d4314aa4ce409041ff8052073c009805526fa00a401081ff047b085c4888dfe83ff1b5c3168da51a86364c6d7866d149618cc07486a70d52281c9488e58804300a401081cf88b6471a090d37d2eee022623d8d268043004c02a8021121a00a49be86d71b4a0a147b68b5f00b711ec6a640218026015401486d700b60084340845b0e05008610b937d093638d445f8021091a4b24bc3936480f737a4251405b802601549be802903ba10ec458905107e61b5c3168da51a862be46d78a49149629545078f6d25224ce44ac97430f5232dc246846926ca0f2402d822d046208bc06f819f034a01ec6cb854d2a3617d4c1d961f011101ee1c484a715ee2bcc0f485cf023e056cc1086971b22548c03d92fd0865016e02a8013091a4d941e4843b08d24df44238af90ab2077445890510dae083c35386a904a62394471811500d6222402d854d2a3617d4044c13110661994013801d24d1016e57b8af31b2e18542e7859f0b420c9427d88210f7100a636b802900b62eb4340890d12be2eba038c3d50215016e014890d0052016c03881210422004c02a83f303d21b5c0448681238e134caed8a8d28ca29249688b29243e) (ReplayFast.packedGroup 6 0x4aa49898d8082d7022413186d7320259b40cf8a8902e105a67b093df084e344202ac089009e1a5409b805516de076412c8169171a230c0108baf12325de45d98ba102d62de421e81950f3105ae04486950dae110c9008207173a067cab491f725a105a6027808900aa2dbc12c813725422e2c31d8baf12322ecc2a2987080ab022434a81370026126cb09826302d6015465b849511860084673861712320a1c23e8ca1074e0e0c85040558112098cb0986950dea004c24d988103b20fdc00f80550c2e1c4c35786b512fe092c248843b2c5e1b249b78169161e105413d8b1d15aa2c5c2df82ae80ab0224c40801f0d2a098c1fb813700aa0e6421d923526de067c1a88b3680ab0224131801309360fcc248943703be01520b5c08904c6584c34a8137002605ac669827f0c2e24646758287194206541c18caf094610ec0ee923513b64d140cf879b2ad2332a143c80101520eacbcb97bd2896063213fc27f050d05ae1e6808904c61a5409b8bdf329e04ac1fb8055123205ac59f8aeb032a2b520b5c26303b24accc40801f0e690156044869504c60fdc0ec92b33102007c09b80131082038c25189db1eda01549c5819f1f2a4f6c103807502d64d0c0b487b1084a4ebc8528b37109e42aa02ac0e3051e015429643f7888602a4a5443999b0235741cc87ef1ae90a3e94d8425084e2b549b7427f91b65daa027c137009e0844aea9307051e2f8c2188ed929e60df427f827f17a50a3e09b95d504224c1c60b8089051e0b7e9eb837d06110a3e48c8c1a809f04dc044828f009e2f1c5a998811232301460d8829117214b447c838306fa2a945568bcf17a63db44e7929126720a4425084250a4e11c45f1404f851e04dc0278b6f05be2e3410b87bc85bf04dc0128b8b03ca06a404486d708e6121c9738bb311721514251852d13b620444148f6d0f364a445d3822b1326613c5f585b0809f0a3c09b82df0c2a32dc0e7804f11860fda30ac0890c2e211c09b9881123218546d787a91c31185609b88b90ad2276c55284a32c2223e41b18d97042e498caa684548ad3009436b8f6d0f364a4427f86cb1326613c06e84cd0faa15a42c88d9285bf022416f8615123233aa30ac2df026e1f2c45c85190c2a3db44ed86388f972ab499c8639823a128a30ac1a90dae08bc109822b0d0a04dc11e888b111222e40128caf15a22b349e088f90cba229440f8a3d14be287c4dd98e70c2a32842168383277118561e380890c2e211c37e83ab08e2329c1be80ef0bd645da28cc829023a14b216fc137004a0224c40891932fa35d46c1882911721854296428f826e0a3c5a98519175d0a3e09b828f05be2f8c73d8c1685bf022431c988105bd18e609b86391b5238543d4c8c324c64c5cb08463983520d4409b428f826e02241478c17178e0e2cc40997d180a55c4177428f811206a4012817132fa0d4467340259d3e00920b8c3511b0104de009813719da24d40448013026e33b4aea8c1d0d2a084436b961304c638240b88d852c5e48d4055819f050a37e20b8c08904c6004c36b8a891ec2067c21284272966344a09bc089002605c46d88217051e2ed431c8c1d0d2a096409b8e3b2ef2244470441378112004c31c8c1d04b21a540ec828f176a05c46d882170dae5dec4ed89dd1eda27e496893bb033e38247ca82070dc25d4c9ad807508861c4c70d8df91a2616f434181368c73004c1478bb502e21ea46d8461b8dde532a1ffc5470b190a3e00981711b62085c5a38b4b01121b5c30f825d3102386c377828f183a1a54b09936f1c1210942a484a113b2276c4eb8f6d117e4e2c71f819f0dc63e5410e8712851f004c36b868524c618e47b684cd13b64a54251983d1c760e0c6ab8d1314c655d44a18e0882e3004c04486d7089205c45da83890c3630740ec869504b2632c95681151b0a128c4ec89db13ba277c4d689bd141e3db44cd89570f96067c0d681a51f2a081c03a84250886054c68980df01ce0a7416e83ff051e0dca3e5c22f04561a9c0748e092ea64d6c70d94571bf1186e0098171176a0e2436b81a90d0a27fc6c283c7090e4b9c08a861b1a2610e423893592d9a355c073822b12ee25e45138957132605640a984cd0b7a144c03a853d1bf105c61108013168e2d2c044825d32fa36140b88c1d079a0764bf292b30e6b4d0c01381bb1f2916c62b48ba0873735540738bb287330e6c6c0411d86fa0e62044c11d011258fc47684730d021b5c283d46508f61cd2261ccb7256a36ba0e7c211042e32da044c1cf175a047404483f309860f0c6d244c3839e2eb426192db19c9130e04483c7039e047424d84732542121c71a827108764fcc44f862b269250e20e7c11d039e339410884c31b4a230c76c8431139e11541b188f906c22aac912950a898704740e78ce508224f5c49b441186fa0da62388d4c839f047400980a71b4a230c10b86f10dae187c0108e31039e128c38e89d9102220a44eb87cb1c25073e08e8da51186085c2d88c1324c625cc4e692a91f69029e24d967481130da405381cf023a471c52a93390822471c52492a90d021b5ca8993cd28ca36bc5c68393011110469648b8a86d3029c0e786810dae1514a3240a7839e04748e38a4925521a0405383692c6e4f342088cb686d3029c0e7811d238e292434086d7195e141c8f6836928c9104605381cf023a))) (q (ReplayFast.packedGroup 6 0x10a40be816d00b638c41c5849d13b63db44ec89cd135a004c43886e7042e2cbc599849b2a1e0c3c56e938b1bfe067c11f92df09ca199433386691516132c039881105360dd242bc4d70b21213e46488990dce18948bc83df08f60f741b592df1a9a0cac33387cd099520067188b2d1662097c71a47ef91860e623e5c9d523b11efe10b83e2859b482c16687408f7b098cb8047b787d60d723d7c6d109a64b423ccc79917511ea6443925a82a31b4410891cb13023db4118921f14920544c37479985c20592301c01f0c0613223b4ca4b0d0e1c0a2b9c7e701de5f2cabb86a70ae506f60de82c286e722fc10b86d10dda0dcc25047538d96360239ac19f0acb24fc11d8f6d0c9e1592365c4291ec11adec4b8f0687c7625c1f197d68c7365ec94a4621910e51fa30ac4d11b0116c645384292ff915eec6491d28ad75cfc11545698f1e21722aec6dd252d14ee36e8217189a230c1c4880325920084baa871d2f4a229445089db103e03a43dc87ae882b10542514539910e0e24baa45278d12519228cc88725c114261c486d289ff482c74944ed823e4e1226ac165071228fa268c0e90ae25d92260c6d111866554968441593b214e44ed432991721b44687995509a2251455242758da20fcc37888b930e24bcc94b931f2a26655413a8aa5255219249688b29042e26444e7929110ae28c4019845519461574194896687ff0df4a4643ef8d6a083c9cd43c3aff64a74250865d0c9a4e221ccc8290b02584218fcbd9104235c4414831f2be90e3e9c6938286e7576c4ed93390c923db494886ab2e8e557a18bc42d26d90bce7b68a0725220a3a174c55d14690ace45f85c112ba1c143248a4928ca2734bce8b1e855f085c62b84d4851f5a3c44387df051e2392150c5c331a50a3e2b5938b099a48b2143c38f18165fa2142c92f155e18fa12fc0130852073415041958f86201a0c8c6d7050905ae26683fe82bb25cc6a24145a79e364a09bcdc50e250226ca693d7028a0e7c1f7853a809f178c0ae4013809e4b6c0094025893614ca009c04f026e02240b58191002633ac65b83c307e60a3a009c04f02d6064400983f3032a0224012869504b20e2491a819f0dae128c4818286832b04dc1e18dae80270094044819102d6013c0a080130dae126c24882af12fe083c23d825e832304dc0b5804f032232dc0ca83c2832300940b58191064a04dc45c88db01121a54027814100261b5c12c82af246a067c1c484a30a5a18844ec89db11124aa47b6929128724b44115984f114a2bdc57980e90f6e00843dc42af84b2076434a86f509361244b75943712fe1ad449187130bfe21fc00c90a113de110c21e428f996e32bc9e68aad12324ce4bbd8ce6832b05ac65b88db026e4bcc98f8195084a2a943a98ca082d711c40b5427f833e08aa0b5c025009e050409b80890dae0fd40b586b708e633ac9568d8282d7013c0a083f50112128c4ed92911eda27649548449004a07a409b86d7117261c4a1c984f11c614b444f88a511421edc445881102d610ec1e392ad03ba107c5668ad10a32329c52f802119b2039c60589cb1376339c2ff822b19a62914a14819f0a120ba4a58416b8112013c0a083f5026e61c445c8695195e346c12c802118163604bbc8d6c822f1b845e24025804a4b6c0274025809e04dc08b802504fe00940b58117026e06a402783c3050f022409b8351123236a210ac14105da13b49da9776804b045c0278137114e00944018be282d7045c0278137042a05ac13fc3c317c505ae08b8215009e04dc13f816b0786211c09b88b9009e02241c484a30a5a276c41485690bfe365a13fc685026e1b5c6d78b3d1682085c4619263151e25cc4bb89cd2552289c22a8453278223e43df8883114a1da210ac13709360fcc4538025042a50e45f192f3154a10943a98d30842b306c0128d82822f11cc08b42138bae0bca08bc04f028204dc044849b022e09a45e38ceb035222e41c484a30a3214b44ed8cd910223db4b20822b01d2334a08bc1170426013c0a0808902d6079424392e7042a306c0d483890946276c7b6847109d9085608a83c70892013c09b80890dae22e413f8ab9157a0e2429684a3102220a440f882513b2276c60289ad25523db49488beb2872613c4718bfd113e22843a693bb1816108c52f82150536268418b837284ff013c0a0854508e206a402783c5111204dc45c88470dae14b4251881f104a276c7b6879b252208ac4c9984f01d2039c2608adf0f71084e02781370dae2f6c6c18aed15d206a434283c511720e2444588890a5a128c40f882513b2276c4ee92a91eda4be4a1c822f0cba0854109953903dd045e0278137004a045c60d416b80265daa0b4c49b195e36042238d3104ba620440c8841218101566578d8104ba62041c58819108242aa027c137009e01540b4816b087a10c49eb8b8d08e62eca0b5c04f00aa05a4044813704224c1c5d7816b1716077434a81e90566007413f8b8d118610c42bd83f508f62eca13fc04f00aa05a4044813704224c1c5d78ab715660f342a287d12c4e20444148115174e17fcad7416ba7be24645d94169826e084404486950dae584c131816b0c2e2464143816904fe48d40cf9961045e25cc90f97591da109fe67887911b0505ae0448263026e084434a816b01c661bccb089870946067c32e89d9246a) (q (ReplayFast.packedGroup 6 0x6c5e38c050422189c304856517fa171c0cf892f17ed006e01e80010212006c24d826b024e004c20d929f1492295490f93392afe0c5c6508acf2e5a2184432802311a622c41e38439110a5f0c238889b052a329c3b683f1057a0c9c2718eec832f36bc05d8cea8213126c000803d0212079424688b1024e1be4009841b0c4a065c141827132de24c41288835027201b4035867d08d219fc21295da850724340f2848d11620fcc36886f90026106c312828317c6306c1f28d0f23b21c0c1dc867f0d0e10742118bf7084a10cca95837317f90a0e368929f121a295499c831714963db452489cd179a22c40f2848d2fc20a0c6888daf0872128c5948469083a1c8406e82a707720f2c14887e9136e113a141c90d14aa4ce418b8bcd1162079424697e1093635246798439083a49641e583c9035e0bdcb99847c835f22c40f2848d2fc22e1a0cbc04d0003049c01e849b000209ac1d2833505e20eac5ed8bc710462f3a000c127007a126c0008283032e0e243688013083606bca3282170d121a1c17097a5189a2fdc5fe80dd17a6181c3fe8856832f2d4c0cb8b8a850709c4469848b044215b438a91c9050656f441a81e320f6335c1af908e8003049c36886ed0026106c01e8001035e0a7c10b84a328ca5e944ed89e10c921a243438f6d25aa2fdc9688705033e499c497841117fa22fc174429f853e2434208429f835e0df41c1829f17b633c468d929f255e1d24525429f880a0d7c1be838306f21b444cf8bcf17a60a4414f84250f82292c381868717ee02b4b98429f89420e3caed4001807a049c368849b11a6122c02982212b7a0a7c89894650282211c344868717b62fdc14e8bcf015a1e9c7a1800123090a7e1be8309032e0a7a225cc1b0852360a19ac3350749104660d81971b05101610b88bf08aa0f9645f86d10026106c4e989cd25aa25ec549929f0e061c1459493e3257e239433f8567033e221c9708bfc874b0bc45ed8bc702a22d4a1b5cc1b274633aa19ac6d105e22f6c5e388230422472c5e78981243e3db452482310e061c1434380dd0b7a5d9c5fb42f1a746065c65741af97c6065c6ae419399b213d46654127824e3394609957f243e27642518c13024e33941be8d4d2afe260494889cf1eda0cd42388da4824f049c1c482f11759049e01e8127121a38d424d8109091a0fcc42381af1b4a3b1476088bf042e1b7425197552f4a27644ed89cd13ae3db494891d927c623940c98e1085e3126c093803d02120df46a683831a1200f40f2848d11622cbc5998439052215d420e83c905e20bdea0b92b32b450bc618588650f3e520a0d7c04d024f35fc60981cd0852004c20d803d0936049c1388bad071206bc2528df113b63db41418da5042e4eec6ff82dd925e0fb431f42838916014c85041279afe304c214803d05e2369425089d913b627347b69291066a049c21484a113ba266c4ed92911eda27644e68217165a2cc401e80130dba315c45f91d927c64afc6a6845511ca0eec1de81a7074e0bdc189874d111e0a0c1488a811a120d1c03e82dc866b00f41bc838306fa34246a68291024e0bde10b86dd117e557c22a840511c90bc66bf8c13085200f424d88d30916088402995bd0916112420882d9a2f244c41f083dd07a60f7c14e918b220645d482198ff0b161d52157cb2f166607649598691278a06fc71a820523b24d0c1dc98a082e310540b8423fb0e261bc67541e180262ed41948bb2830722c40ee848d2fc218943488b131d4e06fc21d82091c4202bc3c08bb882c314646ff40f382c2339201ec01310e200f424d93c5125501ce320829101525e6201ec03d00e603cc36882f681e74a7c5248a55243e4ce40f04073807a38c4609891b19c900f624d8929007a01cc36880f316a60b6460b40f380e600f434c88f7253d01ce24d801310e200f413880730d32304c5d68da5042e4b244ed8f6d277637fc0798d7f091a428419a892a81e7004c43881cd10021d0c44c863f1be101ce37d862504422c9c4698715239224ac0f186e70d8e03542d78138807b126c494974300e600f424d80f3052612340f288c9002621c444c86e70da21bec3128183182e0e2c94a946513b619fc3438f6d07de1fdc5fb825309ae516a0c1d29f14aa4ce4281817db07a11ec6a740f38da236045ed838b0a4d01ce01e8141089601cc009887111321b9c368801310e2065c60b8be3071603cca32819f0cfe4b7a039c6d10026065c60d8c1717c61134157403d8896369401e8e311cf638da01ec44b1b4a00f46bf849b0526204424688b103ca38c41c5929513b226b44e68d15061e0f946a6403d88963694718838b182610a424e89db1eda27644e68801002621c424d803d00e503661878d4c80e72264373847b1b4a3534a87830f2716067c96f86691e160dac788403d807a112c6d28c131002232400988710dce1bec312824704861b1c06c801310e2304c40086e7085238c424d924500e6060c02d838b093a276c7b689d9139a085ca87830f15ba4e2c6ff819f125e2b5c6f88e13103617248b540739c620e2c02d849d13b2273410b849b2a1e0c3c34e91572f4a0dac1ee83a4807b304c2258da5100210a41f98e3107162cbc59986fb002621c424d884f00e642dcad2844705e200341b5847b20ca0c6c864803d1a9901ce00988711826112c6d288011132) (ReplayFast.packedGroup 6 0x4640b3848d15f22bd40ec86fb0d22189421d818326ca11a4a4183cb0f0e1acc468817f98ee1d020a8c16702320544246800103b222c4bf086911d4e1bec312843b030611a4a4187870d6631dc9754167837e00020a8c00105060fcc34880a703d207840b3821705c21b440a88e3f1c1214e49704167800207a41f98283014e0784368819f1c4d054610b86d12612654c401405b8c0e016cc924119814e008c08c8167196e35740a88b8c82cf04640118283039e000434880a70da206fc0b38b6f19d60b8466992e1125e221c66592bf23e2296a0b3c023014e1b4469084eb084a2e2c4468bb2824f24bc3e241198936029c13689e30001029e3688023000200f40098167014e36746bc812702fe337c12a81d9121a04620bfcd9d0f4a243471640a782ce0004053825503b21a440df86410e124f6c21284a12bb62764327864d0d0e26f467f936b1ad1029e0b38283014d059e0118001002607740b38d9d02fe337c12a81990233004c0b28559042e1b4471693090232130469984251f4d05fe011801302ce36741f986d1000207a401e87a51c5a243471587af3302343c0cf8fb32e5e19fc429416780020abc00086910046059c65b99810aca0e0c137416780021a4414181671162008c0e781dd07e61b440f4801302fe2b3c6758d0f2e5e1a1c66596bd28b233641598cd282ff008c00086910506073c0ee83f30da207a4009843b037e19041328a8d09460e0c3688cff1a221a1c687870282cf008c0e7800103ba0fcc36881e902ce05fc3d28a8d0f5e128c0cf864111b90a0e9e2800084df067c4298cf282ff004c675832919d9059e2618db0814f029c0b380230da200040f480131a42134c0bf8ea1084e360c68787030c9e4a3c4a2898082ff1b440118167014e34842128001037e1a4401e82830c820714947921f14921c0c3438d69111a37da053c16700022b3c6578ceb02fe328421395db06e61a1c0538cd282ff33ac01186d1000200f4141844319961a1c381946514963db494887c10e7a0a44653416780461b44000803d1aba32dc6d791cb1046487c6818a4905061c0c3438d90824f085c00981650ab238ac45f83732f9610942138d471a0e0a4496587c11bde292c7c5407380e62eb2079c60f247901ce01e80010046004c70f8da500e60abc0ee82170d2218945978b3304de4f140df89e30876190471a8127041238dc04f816702fe22c43bb83b9079247644e99225302603ca157c25513c501ce0118da5042e004c70f8001007a35fc1578ce52396260490f89cf13b24f5468483ab00e64f1471a4073aa1201cc6a642af9afe000412a81d9004636940098e1f0d2206fc1578641139e34244ed93d4853f05042cc85cf023e04ec7f7887f1fd10a5618c850c850f1bdc459981082c71b6c077837d2f49029ea2c8cca80b7154449784d70c0e06dcc6d40238002126c01188f5014e016a093cce51c6a1e44684405b8026016c0118e1f19be4ad42398e2a8047058c0008127037e1a4402d802319da0a1ccc0837906fa0e0c6ab8d1301525cac0394287926a33b2011c1630002049c02d937d08e2008a13ac383194101ce0df8691088601ca0cbd7990c81008e00081bf278a00f424d8275125e008cb31828304d9008e0cb837d004666046574023b0de33ac650802319a5065e0cb8d1a850702ac0df8691088652c453242758da209d41be84a328ca2764343921f1996472c6b442758e7634b490f86871755065e41c8ca682c738dc02d800126fa11c43bc412780b6000401e80131c3e337c71681650da24df46bc91cb243e276452485591a661c14c45867f0d0e17045d48def1c1e02acae893d51a0d016e000849b00b623d4053805b024e0004009816502c62ea4c458a5526725ddc3ad416383d22f7c410831f0a6e383a093c0010026387c9e2849b2f1a016e02d80010026126c0b1812682eb076412a92b31405058e238800131ee4df4245803d0442234c48681d928c204540b181bf0d221b44224849b2b7a0fd4251946513b6277c4f0868712ae4b540ba819701ce054c03a89e504120ebc21282d905824ddc678419797662e74605892f174105d65c28d2d311605d20b1c01309aa2ea2093ce2d014f4f14492405b9c6e0004c7b8bad0916004c70f93c51c6a06fc31584a313b60da494886dd0002004c70f8691189a302c3548dff0a32238a011c427050d0006000805b0046304c5e38c1d0da24ad449687a506d62f8c251847506fa2f4a02dc0010046304c60e805b0da22f8c4619955165213040cf82170026106c05386e711324b7c33f870328ca29244e6845508f612aa053c6d117c6230ccaa8119084a004c60d83290cb609d202dc0231826000460e803d0442029c02d847517a5016e3688abf1576004c20d837d094651944ec89db0c9a4aa47b682ef27823014354808b2f222ff2011c0a70002016c09393dd0046029c02d86890da2141a093d29f14aa4ce4c1e847b1aad016e0538023000238dc6d288c300b60426c1e87612a1d029e000979e80470004053401ba5223db4704995b1aad0006084800107e6049c368803d0036073c0118be3178e2a3425181630da2134c009840507ca0ea41b08b9f1525008e94f8a491496295490f93392afe0c5c65b8ca1307a10e4653847b05221f040cb401b8212000409386d10026106c01e972d106a)))) (q (q (ReplayFast.packedGroup 6 0x1b6c0b18e3f1c7222c41c592150396060c6d78bb3042e232a0b1c6db0232006c0f2800900021b7c37a8163071203a42688e3b116248540e586d31b51058e08c801b03ca000436f80230936248c458921502c6060e24681e504ba62f4cb7878104a1046600d8009004600044898e3f02323822044c0891aad046636e800102320e2407484a302c30584bd241199426078200dc0090002008c00d8ceb1c0e38fc10881191c7209245d981278716261cbb081c91c321ef460d41199226000200dc001003604647018cd30aaa084496d81c92ec22e845fe87bd1bf5046600d86dd024e060c2688118830700040b1c1fb175d049e00d800104de08440b181fb1a9e060c60b87bd024e385409285ac83070004abf8981312e060a137c01b0002339c0fdc38b0dba29cc25186a913b63db4948822f229a5a3a00dc0090002006c0fd92db122633b20fdc00103c3244c5da401b8002185c4c6826312263074676957f1302006cc4b808988e236c2004c009004602240fd88b903c2008470141fb99d61d5c71c41e18db6000445c8a73166a2ce4673865304222a940b198971a9e060e2388da8811300240118001108e02240db8617131a098c0c18e0716322c546698bfd0ca6476cabf4183800200244238023011206dc30b898d04c61b6c0c188b903f60df410a81e12522625c919819f152209cc65341e1801200044238023011206dc30b898d04c61b6c0c1821503f60df41bc88b91302276c4b58aa52afe1284a1c961111f209d465384250cba193466c881106c607840cf92331526273423881cf08aa32da0f0c291159e2b4c34681ef00ea5a2c18595d1054e21bc3d18d1d110e225c322874103c232da10ac001157a2ae45e38653154a625c16f8be283f722e436d801309464f5c29689d913b62b34568881f104a4aa4948943911c6613c45087e524d5060e0008ceb183608440e4957f02c6261c4c0898905da273c556818308e236ba0c1c8c31f6902260c18e0716322c5466986dd011106de011800117662dbc5588ab50ca64f5c55298970a8a2e320c1c6db00020e2407492db09465e94675816193b6051635481338dba0582004c8f50046126c49180230002284c0048e07162e2c6458a8b1b17421b7445c853b07124b246c9852d13b64b9c41492911bf6238c0998131007b221cafd4009804600f40008a130306079436f868d0db605140cf8e7524ba31dc266888700122ecc45c928914b2227c326865915262a7454f92a913f64ce4b0884a309422e9c1bc843d084a07acb5e8b9d0a3a5862004c6db071203a400492c92f4a27644ed89e10d524aa49488db32782238c2eb889f1c325af46fb4145804600f40008a13030607941e18425085a05145d98ab3156e2de445c81b713b625ac55284a32c2250e447c837907ea2e9c44f865d0c9a204414896912d7a07bc03a830b10de1e8c68e8887112e19143a08b8d03c3235c14a41b78002625c6058b8d08e22e120c1cbfd18362d4c0bec8b90db6000407492c913b605867b6929104fe48ca01ec00104b2278a011c0010026008c48c8870804700f4000816100462464000890f183a33b448d8e3a8047058400088db121e008c7048a33176a5f640cf818280471b6c0b08001121e11ccbec8db1033e4b440118f6d1c76276c94a4161807a058400089192fb2067c1a88ce7182e0844932921f13b205f20b0c00102c2246451988db2fb2067c1a88baf030711ec10a4161807a0584000818302ce0d420c1c0011232380c6738c170db62a440b3c19f2fb1058600097d902c2067c01180010dc60d447018baf0ce262f4cbe8e151be61fbc6d441618046067c1a88e03028b03a47c7822a807b0004bec8145007a008c0008161121e38ec6768bb504225d843de8e1a82c3051401e8001121e4b6c6764151921e33b20a2c03d0046067c000812706a265846734119a5b6339a01ec00100461a343718259121e1c4c00092ad04b2049c0db819f0d1a00f42f986050c1a046471d8bb51c3637e4bbd811f1036271c4ec41198002049c0cf81dd0d1a189437a849b0232128c461871d00f627641dc92a92782227c17c841f087e07ec3d883b510323a74685403d814e00f46d88bb5168e38245a586db283e1094425403d823200f425141278d326404071403d93b2276c9548f6d007a1b6c968411986a236a2053c389014e36c4704821701d21b6cbd240a7894627644ed92a91eda08ac074803d828a380a011c919000300f40098e1f00024f1401140739052313a011c03d00e60e24053803d1c6a1b740118da5042e00040098e1f0d2201ccbd2975501d20582053c023007a369471a86dd033e4b447b689db007a4b24039403d8046004c053803d1b3a085c3cc403d80024f14011803d014e2e34368811907124b24a3289e10d0e4b546c8988b125e364a08cc023007a36bc0538b8d033e18cc6c986d107124b24a3289db0d0e347cae48d90807b0a0c00080a7023207640a881670306085c17086d103d200f4423801307120784a3281271c0d078610b86d1189a0b841c492c92f4a27644ed80e5139a3db494886d125a2085c45f975512ce23920c1c2170d221b445d98c57170a060c5d08373084a17a4c118291173a1f043b44183a5c224bc4438b9d257e1a1cb604151814e008c14181511b5e2e340c188371b61060e01181510002) (q (ReplayFast.packedGroup 6 0x88424595bd09361a644d982d88037000436f86250dea126c5198a130ce262f412e898d0b7a248c00d8151032636a471c8c17312e276cc6f4193a52a27644ed8a0f0326381c70c8df703f7206ca6041938dba00043468f6d140e4a44c4b828f1b2505461108e8a8037000434680091b02360c6b68d750716206c00d40e381c64f14004800101c6054448c81930a6a472c4c189c1121e07ec71d8c17114e1fec214840706ce4d3a0fdc0010012038c0a88193121e472c4c48aad0a6a0844ba694cf085230720c9c0090422000448c8d8117b60e2ca20898682a324646578ce7178e10a496089d92552533c0a840e3801200040c980e3108e09fc5c58b6f17664f7c31b8bb481c7064c00481fb01c62e2c67e8bae81c7000413187bd0422002410a986f0122038a10acd812ec235d20fdc19300022dbc6738ceb2c2607ec66941938002064c489811283270854675827503262dba10ac26f098e00245ed94410aa9064e004800115a62b3c5668ad1195e339c6758bc704be1b7421484a1196e07ec4ec89db13ba234c6698a0f25224be408e824910360a0c0cf892f246608540c986a530110a0ec828d1f2b92088a13fc2630d59044e004800104e6044c13ac009195e2f1c74f8cec8227044c6c286cb183909ce0048d8319d61b2c60d426f8012339c3a98c16849300246ba8cd90d963012111cbf7042b00246b486cb1995079e0e082c28397336466581930b92168a098c27f2fb104b663085c50c41046609989da811303a42ee86db2e3e276c4f08f6d0111044e36e821124f222e4443925d033e263a044cdb3291208aa03dcf6d252208bc8a688e080471b7407797052f21002600086fd00260024438841b0d2a008c6fe97792c263044514402380f6002400980010dfa106c5148cdf254236740118e2b164a2c840448ba90b5214ec71640898026002400086fd083628a466f92a11b3a21c4c4089133202383c7168fb310521c7203dc0130012084403d8531175101ee0118013001238ac20d88710002244cc808e2d1f664f5a004c0010012022451981e50dbe008c37a807b022604646d7822125ce5dac45888d308be485208cc023000200240448a3302262ecc03d8e390d32079436f868d252a27644ef8a0f2552255c53d93cf1c7e1f4c458848d0b522a8490a8c1b1c325af42858df70bc6020ca298f588227000400480891466079436f86f5023222c490a811304424b9c469845e822702240f28001023222c490a84f3001228cc2d4848d0fa601ec2ac81270d6e36a45f181131b2e047c40d85d10b460bf472f8a1082272bdc5798be30002485436f868d00265af42858d91038e178c041842502261072093c001175e18e45c6411980465dac03dc0010012022451981e50046244c4f48119167e2ecc71f807b04424b9c04581151c320426414838925920bbc29689d90cb21a94b7b407b800228cc5d983890d1a5de459f89e90dbe36bc4618803021201ec38e889f05da0ee44088829242a1ff470c94b70a1654a409884e504824d74ad5411981120004004868d2ef2096451989e90c16244c42381e50ab21b7c08c848704424b9c08a8127071204b45a38c1d0116386c0b184a7062e109468983c727ea4fcc153806b115a568409c877f2479058e4ed89df12ae322472f8df8825b1b7430586df0dea22e496489d913b64aa494881332872613c06e889f0faa164c90a86c108bd049e04480090ab2000451988471226046411089e915662ed404588b9174e20a42a2852c8233000408c81270d6e36c2093c3890dba000445c92c90a5a27644ed881f104a4aa49489897026650e452c984f15e62bdc07388a10f7104660008bb5171a22e43df4089804604646758089024e4b6c5d941278422008c71c81270001046636e80890012000436f868d0c4a008c096821125b65dac45881630d322ebc5598ab730da5e942519761038a03744ed8ba7242a625c4b6854d0be6142c7c981191719058e011800100120224096976b11620844b0982fb0396122446981630aaa5d840e281c9180a5f8408e41638002008c00482fb166e058a0e5c00103960e2c2aa84a30392276c0f0d89717c5072e0008c171b52060eabf921f2fad04b6044800900021b7c3468ce7005233b40c18b6f02425cb49be812c836f3e4c2858224825b2dbc1c58001093609a438997532696336408f8fe908e26422090c001024265ec09641838306276c0964183801200045678ad3312e32dc0b1c8d3023a122430686df0d1a189437a816303ce060c74683e709ca484a0c1c3c72e5a122421c93f5054e155a0b1c3c7091222c4bb884330845047630686df0c4a15347c997070446147c08cd7b70449022600480010dbe008c48980891c7e33ac108800125b62eccb098c1b039255fc4c3898513121c8450a8aad0ffa0414c138e19024a1ffa044c0090002244c08c92db023a2ed4b098c1d039255fcc36898106fa625c044411d8002002408c92db0dba211c93c81b7110e584c92e8215033e2a4208cc0090002244c6768119023a00044898ced11721b7436f84a30a5a276c414929102663364c2780dd0faa609a08cc8b90002073c1f18cb680371f7c36e885b05e629e2004c00900021b7c01186f50036079408c81631c0e382470188b1242a072c31c8d9282c70004011801b0232079400486df0dea) (ReplayFast.packedGroup 6 0x3aaa114c49b1a6100c601882fe844702fc15f421587d20b0201ac339006907ee2418dea83e3234c23641e1888226a20e5c02f19a1071e36b8992837b01bc63241b78d2206f20c9c5fb105d05f6418882d106a007c3a0417187ee53f20b3c4c509ed058e36c970482c3183439c41598b7e08a201ac0bf0069017613e805c82a301d4c9341498dba26fa0a2c267097904b6aae991102921eb2093d36307c21c2208cc0e90259008e3f38022814f0f1c21c8419054e0a9411284fe81132354bda40558cee22b4a31402581161b14110811d04d1006e16688b30ed5004e0ee855e8013119c41540018026000400d88711646006c0098001001200946fe8d7910e2029c6ce821700aa2ea49dd89732552022202ac0a700aa0004009801b08361a540048d7910e2126c48986171c5a1c4c98f86b5155648948e58cdf01c712444bf40a78036004c0008009004a37f46bc8871122638b498f88b9154a4a44b91875a81134c7c5be40558036004c0008009004a37f46bc841b0dfa28a413183571751009620d869510e21bf448c89132ef238ac6148a288037009400089190936002407180550922006c09381190282000434681450d32022412c81d9286e263405390a107b6067cc8e4119801235b408c8d5c828b049c0718025003600040a88167073e2264bec91ad033e133420a814482a300246b68d5d1b021b6c0748217073e5e92093c0e3004a006c0a080010d1a002424d89190d320154248812702a2022412c81d9286e2634ba990a1126204e4c9483b3068201ac8658e99211d049e02a801b0282000401289190d32002444c97d90c7e067c0b881271b0905466c28d5d1b02230c1cf852d0862205c657872b1ae905167048e3b183a03a42ee842928e65fa2071c4730049022634c986f091e18ec676405581c6009600d8025011201547038daf02331b6c074850880ab009402a80010dbe1a3424d81510232076412c81448233054404480250036000435b811917c5054636e808900360504000891302a21a6407484d10da620220a8c089004a006c00086b71b250226012805500021b7c346849b0112076412c87a1028b5a9c4c689230c220542044c0250036000436f868d001205146c18e0708961b6c0748089071238e417a89131c7d0516012801b028a04645fe817d1839046608c86dd0036000474f84291c121284074838902c1046600d8009000235b46c280e91172046496441458dba009400d8001122605145fe84d1182d0516004801b004a0004489815902821a6421484a713b63db40b18e0301d205149dd41638036002401280011226056421481410d32129c4ed86dd09a207c42388d3482b31b7430a8d6c82270f5c1ec925c804b156402a801b028200043468025022609644c6977926b65d4c2de8699094627644ed8a0f02b2625c71c8df708b238620acc6231b51044e00d8389004a044c00d84a313b6056460d81cd0e860b746fb41598002078400d80010852073425389db13ba625c97c93311cbe3642012c05500021a3424d802504b21e84baf402580aa0884089801b0282000436f86250012064c012844b1c7e4a6c1c488a7116e0bbc9948e18804b000400d814100aa044c0c982210c4a00940ac89e902c63e4c04588b7157622445a341638036058c2148c05024230720b1c01b25e6128460e8e1b0712047c0b1419384421b7c31288d309164ca42bd86f50dbe189411088d30d8e153c2a8848b323e252434681e72876009ca30806d242a57ac0b4c89b2e9d056660b8e9f1c75044e00d80010012360c08986b71ab9044e0048d830dba015400d8001044205646c08029022636143d08bda82b32bbc5758913011636146ba8121823e0422089c3890dbe189437a80291b0a234c36393290a8e35d408f881b0ba21eac2d087d514322564a1981591ad2037426b86050b21015600d80550242064c0b4811283270e7cc37819319d5048609080550226006c0b4c1410002123c48992db00021b7c6758ced0bce1572090c01b073e211c02a986f19d6048402a801b073e61bc11f8ced159e00043468113037a250436f86250dea234c94a89d913be283c4ab8a7b02d217cc0db8f93285248441128905250505a666c811f10362a8430281ca8227006c02a80010282126c134898d02d2071c089891304dd071e1cf827330de064e36e84d119a505a6000860b04de0e7c0008141093609a49ad85590026088cc378acd15a22f1c21481c680ab006c00492db195d006e02a801b02d24f145a9416980aa05a45da80091716006c00097d9033e16c20b4c01b01c7243c000405580364f1400d800101c6243c36f98bd0ce2284c519823700aa05a471d8e031c2a37cc45388290b0215f20b4c01b0002038c4878a3314261b7c33898bd046e015494a89d9141e18ec7048e1b03f637e202ac009000236046b68d751ad23614978805502d228441cc83a11eda1aa4bc88d1a82cf305c71d8e7d1b51049e0008c1d1bf21a2c0b38c8e8037038c000868d0012126c00d8259131a064c5c58bb3024e248c5da97790c2217fc45c88a717422e74a4b8ba6824f038c00d819300022ecc3d08913024d064e00082590dbe0764b53868d2c2662f40a8c1bf2855006e07180010012006c5c58bb316a63a7c5da8913000200245c58b531d3e2ed421484a113b6625c5c688d301c6))) (q (ReplayFast.packedGroup 6 0x50c5cc4057a2de0b4c87f402fa04240747c29003029e0b4c5b9402b864a211c015856d173100ae1b78b990056406c0a78f8080571dc4015838d1ff900ae28b814f1ef63e0c169874b0a3a072a001c34f06820d4c1d3832510fe21ec43b886b108e1bf40008003005645bc87f82d3044500ae05f80c3028600ac89091b10a4e3f5a015c05700563ebc7ec802f05a6145cb4081ca8057030c015850d12a229c451080f1236a44943a885670f761fb2078c5170a4e17bc2b39126817f408480e8f85200603040a785268007000443f887b10ee21ac37e800306de000443f887b10ee21ac48988470dfa02fc0a580f11ef63e04169851716f620a409d40f180560304078894d12a248bc5388a2103ee407c7ff87510ace63aa0fbc1cb0a2e40042b385ee82973dfc7fe901b0182149a05fc87b10ee211c05f814f1ef63e047c182d30e8a1dc40fb40bf90fe21ec4238ffd20361dc41c64003908e15b400180bf0b36052c7d28fbb05a6145c09d414b805614344a88a210bda17ac28b856722d902fe87c9169017e3ee2001d00f201a402c7be85670005050e0a581431fad088e8b890111f7e45ac11190fe8adb15b47dc814b1ef915b60a1814f201504ee5ba936916ed035609d95c301aa16ca05fc0bf0a4d157e6ed855d800232520afc15f31a1155e00a95428aab1c9439396870559104e00584128a8b2d8c0008b968a7b1dbc1c6453b8d6649da29cc001177514de35a94c48a6b00fcb58453185560aa4392800b053114ae15482ab002a19d21c6c74b05a619cc0e540f9871a03e21a1c34307120e0c5ac434398620e145ae42498df665aa07ccb630712319a07ac3432a59000e3a2824901f229bc001894f01e9149e0179645039514764ca8a41109258ca07cc0f9247263aa28cc6932e2a5ec429e450d817e050c07844a98d0612a21c6c38d07162d72284c509023604945ca450996da047c65f43c1973236e41e08dc88a0f334c3ac8cde8a0708646d040d981b2369227fc6d9309d13de2758c4518f61f9c64b44eb89d60bb43f18c7e89d71f84a8044d783ca1064c3b91fb00d609421a4d6df07d20fac192880b09ae0d241df8325101606a41ed91a90c6a467a26bc3251016135c192880b03520f6c5fe80ef1fba18d47e943339172073c199823312fa2a7cabb97931c050cce0778e030fc2461c199911889af135c81c83372055070e00b846f064a0fa40e181e130f62074a25810a8387077c19281c3008e0034272c31b0215138e07380ef1745135e7c38f990c6a3e8a26ac3eb07d2601209fc6d71172613c5498a9d255225ec11981a9180a2f6c09f8c16889722e436b861f180a073c5fb8c17102e172422544b78b2e16342c9804b09de1c9c25b44d397c6305c3e582c280331a5400c9753003d130e26191ac80331a544f7987b2ea60062265cb5317c62f1c073878c898f0e5c13344c59cea130e2bf898c89831ca439b8806897b11bc40e44ab84ba079478544a591f2230c6c4449d800a438a247c0011b7e376c6dc8e791b9111d69e68d6288db098c05586132f8111a698f8cc5255a358a1dfc00520710a0e0cf8bd31a4e584c10b81911a6904a64618f25154a254a06dc6b12b2604a401380fb05060d0406d4369874e298c9ad87fd020a045c1b4899906ba153cc52400f842e00b434581e905da067c04193e312ee27e400783bf00de1e5469a43bf8dbe0efa007c97713f200b434581e905da1b841df806f08b2003cbe743bf805a143c346898d235a0efc2de95b8863f020c34589f925f20c7a0b5c61f038e05ac35542ff8dba1f7c07482fe877f1e241df44598c3e1b744b9897712fa275c5138a9f0a8e071ca7588e4885f4aa437881cd114e28bc0f7842f11fa1dd403f858888a30004aaf89731dae3312226c4f511723a1220fc695083d112e3788a3114222a94c14859c887f1b74ca3443d800237846c483611989108e73a868d0dbe633220fc1d9258510560778e8f2aed06562c8858f0d860652208d68519c91016be8819487ef0ccc77143f5a50e4c7a1b3c36702910f9e2fb854d2faa4ca21f2c7e307c7039c1cb845087b70f6c60c87e717f50f6e3f087e317fd06de0db87e10fc637020dbcddd0fce36f202dc1b700b50f463f18a84878712e42c18f9082c71f9c0b143a9ac0209421d2c1c932460e3e34e8a9086e70004548957f0d3a262455688f91032376a1b5c0011bc10da61d381052f010d9e963897286c33b5cbeb435f8dc20d541a9846086af12fc40b9503169a197450a8aa928ed0d4619a8b73010e2e4219ac083010233d2194c8191052371a193c0831b710c7ea2e842e863322e445f8db0861717ec02a96bc861320a42e2811f266d0bfe2ee85710a550bf60008dd885ef376c3ef8dbe816b079424688b101690bd61d1892a85e724ec462417d8f3e1e8c0be890a844f10fc348822726a50bc600f812f0b6a2fca177c1b50792508a174c56314350b7e1e9942282ff23443598a530d2206fc0bf42cd918e0c5422a42c391725e4a160c0ef0fc60cf215fc3a7020a5e9a0d7c3cb035e49640f283d10616505c95942b38dca600a157c0dd061a1eda14ac4cd2e290a3e063816685075e2c0c6427584b25e82139c7e11b460522137c7a11245099e25d9970817b1a64c8b403b807602f212fc4c92b5d03ce07e80f284931d14670423f891a) (q (ReplayFast.packedGroup 6 0x140a7950d08ce11947bc86c70dc2043a004c00307460eac43f886b06f2244c48f8919000211f464d8b65193a22e400498cb005730ac00dd2c713b24b22004c001193a2ef4448852d18a200bc973826900ad000e01880011232247c489886b10ee21ec43f8003001200ac3878c390dea0ebc1a0834f010e16e433c86770cd610cc00d40878002021a015c009075e0d4c015405780ae16e2043cb65193a256c642402b80023c5c7788ee9028e2d9200dcedb0056006c77d4031923e00c467b4035973236e42eb8dbe8063246448f891310d621dc43d887f000600241d7834100623dcc77d836f1e7d00c648f8919122621ac43b887b10fe000c00483af069e0d041a983790dea00c401a870f0e162e646f08de31b7231a477b86f1117211c424a8d890922079412c821717de021c6e986252fae27349548455094a4f041b6836f113e10cc77a40878dba084c0d48dbf08b208ba01ac98d173236e46348dd31dee11c424a849103ca092c09b85370d2a36fc1098bee80631bd434985430cf219dc33584331db6006c015c36f06e23cba00dcef505763bca004c3a700120fac1f49237041a14fc23e83d50062006c000802b0a22326c6238f651ece1f9c0178e9118f9006e695801b19ed00c67b88f051ec63dd47a8874f0ac6066a004c3a70012021c01a8030810f0e9c7b88f2b1ee63da477d859b010e05e405f83391ddd021e0008087190900d600083a706f200d4061825d04c631cc6158bbd094610b434581c927d5030e0008c9b193a311c45c8087190a00bcb088f771e5a2aa415d832f135e0dd2043ca5d00af16dc33286b10e2500d600086f523d21a4cac186790cee19ac2198edb005f32744148c84801311f46958cf70012006e00d825d04c637846f18c69198a2fbc45c86dd2baa55fc5488dd31302067c94892328037061c4c68de118d2006cc4092e7319613c42238d6317de10ac7ab401b9ba636e466295d517de584c34a962f299236fc24b956480131bd48f486932b0619e433b866b086613c476d400390fe21ec48f8003003600241d792370a7e0fa4000803107ba00d4131802e806b0004101802f98e6021c5de402b800231ca004c003123e0ebc00d8031005e000c43f887b10ee21ac48f891900123b6c89291b120420b3c8ce91b508fa11241ef83d307c241648c991b731fe26e44b8894f131600d4c7a8fd922de05e409d4009805600bc00d800310fe21ec43b886b123e246437a847d00ae05e43858009017f00046234057830e015c80d815102760dbc8b440578002015c07a8c4680af2634000836f0b3631cc64283710a263a4407894c922cd00ae017801b0002000c43f887b10ee21ac48f89190dea1a4cac1847d0cf219dc33584331db600ac0bc870b0012311a015c6f52b0619e433586930cee10cc76d911f0a1e061c01680f50b3600aa017c01b005e00c60008c38805f000c48f83af05a60b6c43d886b1226247c0178edb2226446c2058e73286e111a017c2d305b6000c43f887b005e05447fe910d06de43e488a840b0a5500be16982db058e006c0018517005e247c37a81431fee3fe434a844708163fea017c87f06f2244c48f89190dea0dbc017825d0e1602fc23e402f805a061c06e833b134a5fa2015c00123d2321200dc00310fe21ec43b891f003600ac91b853f005e2e6467b80851b7100be91b853f108e1bf40a08cf7005e00c480d836f06e245a419f914e806348dc1f58031203e408c80b874d05d100c691b836f06e200c419f834508ba4512018d16d0062459a017d237058e0b6c6dc80870a2e14545f79149232e10ec298402b8036000c48f8d2b10fe21ec43b886b123200bc02b817902f6263467b80c301ea0dbc01591692342117472940f59ffe407c15c832f200e04ec806402b82f233dc0bd80f506de0dc416780f10b3645b4896915f006200ac8b394c92a523722078c179027603c48a88031229503d68918031223a03c41b790fa81e3012c0bc80f52a1a1c9c0b0927081870b4c06181511ffa04ec1b790f881870b6c16382d30a2e03c47fb8ff90276030a078c2c705a634ac1b7905b02763c4202bc02f0036000c48f8d2b10fe21ec43b891312321bd40c3825d0e1e1c2c23e8cf701e20026004836f00ae3ffa004c14b03960ce48b68ee50011072e73380091f75052e75690fb0013543400440f18dea0b4c16382db01e2050e7378ff71ff25b5c207840d086503c637a836f017f02fca86845d08ce119475486c6817f43d48738e7321ed015e7c08339203d006e001891f1a5621fc43d887710d600bc00d83eb00ae1f1c0bc872701ea127202bd2370a7e0fa492e81870b22098c1ee80bf00ae46d47ec91b720b246bc13c919c80af145c6dc401b805e000c43f887b10ee21ac48f8919003605e40bd8cf71db603c402b813b819a54342aa8a4302c20442078cd2b01e246d4197912481e30c3476d82d305b644848898517018736e4015c6f524321a4c23e84092dad006e0178003123e34ac435887f099221ec43b89190dea061c387870b08fa00ac67b801b236a449419c8fd880373b6c16982db04fa3ac487f91132dae155422e846708ca118c1f0840d28d2006a015c02b065e0cb47ed40bfa362466c16d8cf6805f000c48f83ae8057449c1988fae800721fc43d887710d6247c1d3835306820d3c001802b005e) (ReplayFast.packedGroup 6 0x316c000957d043253945b0422380022ef20a7c001184a1a8c61040258426157446d8001093607a4134802508e213dc405817b029d0096000849b01f208344ed92910446009462d4223984a55f461042138aba01340fb820d8002126c07c84a283ef000462d81cb93b64a44000957d18f906f61ef84e0833731240c9c7e1072a5fd44c3869f2df105ee0008395073e2d6a0bcc1c907161b6453986a9130d05ae131962e82c73364283940282c31f7c3f08d3482a7178c04183b31e8d05467b58cfb1e8d053e1d990a88297205c2e888e6828f10c462d4143993a000400d8b648283365c6c992f11b2104ee6bd8d6f1ad60f446bb4035800600d448784730002008664e802118b504ce99c92c08043230c24d80210abd01562398c5a806b000464d40258392659a001c919123e244c0018de11bc631a40128695001233149ef8d631d6e004a012cde118d21b746f188b9004a36fc02a811908e234ac3f380ef02c655dc54e8a0b0266284c5cc89ed10a215cc01a82951b9104ce63497e31989046634686251b7e2fbc6348de116062bfc6c482170186284c5cc80e927760464beb8c6112ee37249548887279a49748d68d63033e13340f28287026636e401a831e8267137418540c3887a31a202acdbf17de31a46f188b91ba606a402a80739b1211c420a8d2a80ab06a430f86dd042e4f8c0c8897312ee36e430d8a271b920a540e3403d895e3622012cbef18d2378c6f088b916062bfc305810105ba26346dc810914262e6401e8471004a34ac6e480e700e604cc508403d94262e6430582dd1b7205a434681e70c4a31a46f08b0315fe11f46c487fd0186085cbeb943b141e4aa49e68d6300e63724654828700aa0374124843f0a1600f2084c60b131a2fbc6f088b918d22c0c57f8cc5087a0724012883d1b910406370860b18d2378c3788de11172374c30f868501ea331408084710212378c12e988132fa48646e48d6309e254f46dc41099a5631a445c86f101ea331411086850dba06a411e88891116187c2ac8afd16062bfc5cc80e7045625cc4bb897d25f2289c54f81c711ca13343ea87db264616442178d6318aa4b9a080cc691ba606a4370860b1bc21b7423e8d890ffa085c04093e281eb06a436e8211045e25dc4be8a27153e56040b5406d80da34aa061c55101fe045a040c97712fa289c0b5406d8ae6058c2b540038102002404086950002246464d8913193a22e45628ac90006247c61580c316ca185cb09826304fe1c4c63e818f031a322c06481d701ea040407d80db00da3214b3c839918e503d60008c7d188e0444790962f06fa012c63984972301030e489800100363272040c0011232326c4898c9d1172000c48f8bbd0102185c0618c2b04ba6204509818f031a321408a802f2c222a945549291142a03d463e854907325c8c2d28c73188e13cc34997a881eb00045098c8b0d0a187cc408c8504ba326c9ad82bf18e611f427a92a1010e3142061c001193622e40618c7d01aa311c2388c5b01e308642188ed93136273cbce40d5ae460df49b040c38392000464d88b9107a32142a680c3188e0df43e884a310222764748921f022a6122061c105022d02060008bbd122632740018b65018604841c48c851e1a020c0408c7318721a4cae840c3923e000448c8913193a030c5b28bbd00061c4438780d518fa03c463980830bae0e247a340f18002326c45c8b65112231440f28ac515921bd40908c852ba2556c0c9971518720d0c3ae89b50f3a15e40408e4681ab1c3c38880011232326c4898c9d01862ef45b288b9000603546398083024232141c4852d1e8620441238e9081ab00040908c852ab6153443294d2818700040158b64810f1bc4453947b263d00c61658e50800f1d8c44040039226247c48c886b10f621fc0018115006237846f188b9000e021c34a800918d23314108962f1ac64a8c0e9980e810f26346e98bef010e03541d583a7310233dc278847d2542358cb2e84470856030a06ac98d1ba604541bc8b9918d203d407380e91a5636fc1d1835f26b60d442788f1c810f3314aea8c68800f00c448f89131bc624646f0800310fe21ec43b886b000e05b4387870b010e09646348cc527be358c009843b07ae10649ac80d4810f05b45cc80071bc2378c45c84c9108e2fbc078824118d21b74043832507460d4c1a7847119ee362404082171ebe3d7479384011dd64b4c40f8e54810f31a45cc8de115fe04541bc847d1a56039c07a8dd3026625540a98081010633dc0438db881eb06a4115897712f2289c4ab81c702a61334041853f1b7103c60b68268810f1bd4a71853f0a0a117c26e920a8063000c43d887710d60de4489891f1232000464d8c9d00622d941d5816d074e30e423e8c47010e6204004997d005e59741148c51088e030e14e9142810f000461c81151856021c5de81c9085a4d32043cc392c261a54b178c7d2cba125c62887e711e500c6000811506f2006c6158009177a04249648c8513be5a6c4ab8c730106056c0a985d701ba31f437098268013096434a8f9507be52a2001c87f10ee21ac489891f1232000c1d583a3001234ac23e8b991bc2378c634803131960d9c66240319a562e6463480e711722fbc01892e71ac64c7c5528f6d026608ac0d48dd280af106c0de40319a5609a402b85090dea3fc47788fef1cda))))) (q (q (q (ReplayFast.packedGroup 6 0x88c6dc82bb02cf178c0e982110de62bf436e86e10ab222fc96e8a4f1302260c90f8f6d139e4a444fc97d7045e08c422988e510e218c431a80dd01be0ef43ea87dd0fae187c2308a311b92059cc8d98fa8447084436e86e10c0a0b74438861f04460aee6c484711a565dbcaca89728447084437986dd117e4b744c08f6d252228c41188a7711c9004e9be801318de3622102c0251732040c01a81e9040a09a4662935b1b720f042f180830be63c5a102c27711b6000c4918103006a00941028db90bc6020c1118d63039a4cc44b5896f1eda4a444ab82bb1b1211c4695839732650aee15d93e32836453443842238106178c37a88b10fa602d40f282231e2e393421c870f08650816370860505ba21c415c8471009a34ac6b180e7039a081215cc8db08fa362445f82a50cae0ae215fc1c90de603d40d49373259a4e2a15dc1a90dba085c15c92d3039a020c6af42b9835256d49b942a5842e1b740d493e301020d6c22c4277804a31a2111c5e301063d4a081c0350dc200940018c951bb62cdc59d84ad08de11dc25d84b9096a245c6d68da91a9e4d6c71d8df30de2088c5d780172c2618340378c17031e03d408195a519cd088e00180e70f1a339c0049333182d08160d495e126e502060409366806b236c0018223006a12b423b84bb096a202ca048d350fc2465201ac0350446236c01280031b7e31a417b86d9181e08445cc827717de1a54131816b054234ac40580ef0536110c1f083dd07be4974102887103b60a942b7939f1b710a966958cf70722358c50689ab05820a7415483b122710a6e13182030536067c8fc42a19b7e303c5cc816b1ac608442388d8905ce55f214dc2630d2a36fc101819f037e06ec438846d2ad236e213bc211004a000c14a8d2b01de008c13b8870852b00942388fdf1b110916be58d2a8447236c01280031bb6380c2568477096a202c6a787e7232900d60128003006a091413e846f08ee12ec25a89170446005c03795630c3e0a1c5e38ced19a632dc0b58e83195d0a1e0049881177a2ff45f185851809088e46d880b04460a1c004820316de334c0cf82fe850f2d4c5fe85dd2da509f6662800917dd091601a88db000607a4122827d095a11bc23b84bb097212d448b8017101601bcab18287035202346768ca706920cca046c477052a34d43f0808c852b620400b806f08ee1f7c85f81c3005a39e469f428788ee202c61584f7011a311a13ec8db004a000c6df8cc512460bdcc40825d1b9209f424584712b2e34ac08a8381162109f62e18c690db6362445f82170e0d091646d80250006043423b84bb097212d4405810f044609145d08d350fc20f8a122c7df265a42fc8bf8fc9170a0fa41fb422390162d9463e84f70bba4662086cdbf18d2303c5cc403591b600940018ce70012305c01a825d1bb6380c2568477097212d44058d4f0fce02360e190be806b000c0128c951bb6380c5d78477097612d4bd14025848a02340128035000230ac08680012c262ef40e48187000205e630c8c5a821b00040468c2b02f231440e98245006a0094086818788e2064c623410d800231f446d849b08fa316c1098fdf153e2ef499c810d274e30e20bcc00118fa02346158245004a00d4000816b02f22ef20b5c69502d50236012803511b6126c0018923011a091207dd881003e0974cbe80b503ca1234cb7847d04fa1e0c75182a527da077c41f83a1052203ec34d408d84ba620446d800109363214046860d0e464d6c23e8c73020a172427a818f030e0de41d08115103615a461c408d800231f40468c5100b2088c004842917790166c408001190a097424580592b2d088e0008133842604cc54f408db1020004642825d03ca12341288059822a0a82012c025006a236c24d80031246023414384710aba00046238c2b00b231440bdc1d3032501660008c2b16ca05ec24d937d2e5a627c111881126b631cc2f18153010617cc02c8c84850f023413cc00116ca316cb528c2a848b000c2ae408d804a1b8401a88db0936000c49180090aba0914469804d091608844a4991f08e205ec370800116ca311c5de8c510fc2073421484a713b2276c4ee89df141e4a4497c895714f62384998888718e60f3c349860505ba322c342808d187227f45508c8483ef09f43e984c903ed091624d803511b611f40018923004a157400486e100021bd45b28c5b177a0e7c45f824901f231444ec89df039a283c4ab8a7b0e8631cc9ad8605154232141af85f12d3647acb8a8873120a091429142498002316c5628ac9116202d40f2848d037a07dc480827f041a27644d689cd04f209242128253083a083cbc7427fa8d20f2c1f0841c84f300045628ac9016a22c424681e5037a07dc3e986f5049209e4387825084f32b1405a878315921d7c24681e51162092412986bf0a6e10cc1a9843922f10926408829b1c3907de0f287d30dc21bd4cb7948313e21c3c35e86c10d8a233c468806b0f0e50b43af87410a7616342739670804b00d446d849b0006248c2ae802503ee08a4238817b00022d946238c7d1856314407586d90ae23682114c00116ca316c6158c51073e140a109cc7d2afa316a0fbc55d11b600040a7848b08e213dc405817b09360ecc8c3414f83ee03e6000977b16c900962ae80010936084c012822301f2128c4ec89db243e4a449be8001029e) (q (ReplayFast.packedGroup 6 0x1c3c38580b708e20134245822111a6647c7ad8d2b072e039c36e84d10dea2bf413e8d631b7e054c2158db919ee0b7417f88711b921a141e281a90ba2222c444863d1f5608ac35486a5117a01fc4b98a830b12283c40984fb0b3902de0018025006a003c00988db1246376c36e800909a21c2c3878711084a11f4083848d03ca522c45881bd022621c411b86f504fa36246df81a9117e0a9437786571c8a39046e480b727f20cd2083cddb0dba134411b84250dea2bf413e8d891ac636fc10b88bf039a10ac67b8291016e21c4beb82dd139a36e434580830bc6393c7258f4f13ae02f41fc83bd059a054422a87c113e61f7414740b7917e2bfc581812d054a020c3778db91b9247ac12082fe8013002421280b708e2013424587152b2e0ecc904823503e20f54180828d19a902de6ed88db08fa109405b996f091a50f40f2823f291622c4c3b925903be087c12881bd05220f2c09c86dd09a22c0c6df802729fe041c9bd40b7846e02dc43881318d1a1b742688d891b7e5f5c16e9753141e36e46368dc8816f1b74268827d1b12358c6df81cd26b60c9c0964013804a003c634800f004a2e6400980b7001e00940018de1198a243c239847b1bc6362469595d51dae039c4388973026102de00780251732003c0128cc50026003c0f48269004a000c05b412d8d0a06a415193e2816f157c086935b016e36e2009c00f004a004c5cc80250006378448782048027003c0128b99001e04b4134870f002509ce1b38d2a80271b7446d8035004a000c2af8afd1602331449184d10422004c6df8d63044636e42f181671b1211c46958efd04ee09cc45d88bd0e8e1e2c3c78a5f139610d2158c2cf1a6d09de0a4973910bd04b60078025000604b44878b99040b09dc6f1412d801e00946f0800f006a109401280030dba2fbc2af8cc51732303c1588dbe819b1a54a54400f923a003c64d8003097612e448b80cd001e32540048bbd08ee11bc5b28c9d18b6022462387e11f42084cc1588e126b61b544438c7300de130c0418f4a801f11dc23780cd0012247448b84b9097612b401a8003064204b436e800f1aae2ed46d88e3b30564d545af412d85da38e45d9839b072e3c347c88083021e4d6c6fb400f88ee11bc21286dd0632003c102812d1a9e36a45d78b5f12fa2a7c7e088e4825b11dc2378425065a044c36e847708de134419c812d1a4d0ce634682172fae3bf49548ae51a6a4f340f384d71a35003e36e847708de01bc0078d4f1b522ebc5af897d153e239411ec4bd0009003e0d486dd0d0a08f444386f108ee11bc007832d970a31e45c6400f88ee11bc31e802d1a4e020c77f83e9001d0c8660b8c1d17c631e45e940cd923a12b40018477019a03461768e39098e2eca066c003019a11dc23784ad01a10b9610b8f1a825b1f841cb8ebe81a3034464a808904cd034648b80d11c7636a41b08ce681a30c64068812d06c2355c1978bb4825b349c1978b8c81a32dbc1978ca6819b12ec001806f019a11bc06880d3992a150460b40d1923a245c34a85871b02034471e8ce929e636aa068c917192a38ec9ef8ce6819b01bc48e8917097212ec2568035000611bc23b80cd1016034423b810f08de109434a81d70406082c0dd83e9038a076c17282ed02160c84069812d16ce2e8c27197171f990b962128203033e043c17287e101d63f32172cc47170a329c44a8d34819b11dc237806f123a245c25c84bb095a00d400180cd01a3034460d82e51935034636a8319063e1f8406888e515260cb41978c9d18b63b5c615432f839e3bf2196cb652baa2dba18fcc47194e355c2948bd281a32ef42658c1c819b1a542c39753019a326c70c8d83176633ac71f84bf2395033634a8425041619bc10183e92ea61b84389847708de16f437086f5063e1f84068946d0b06033419540d181a2432426087c30aee3cd218fc02d170a355c2268d3e81a3631c06880d7025a21b45c2430b998a36e446f8dc885ff27f42a686292da10ba6194885485a73c3485382d320bd05368508f97029a3c4a173c62508090ac610886950406082cba9819f038a0ac46e442db993a31f46398c8519066572167c5970fd60c82165cc7919710b1e63c8b8e840b202c26283ed098500d601a8025000608146f0855f18d2243c15fc473057711ec6f18d8918f234aa13bc47b1a56039c2398d89042e09f45f78ed7278a25cc43886d70461081601a8003095a11e423b84bb097212d464d8b43167e38e417682051766005c0378277183606a4aea8ceb2b4a0ae4703880b0fc6070c82642b98c1a62b213bc2ed1c72584c703880b0fc64652102c4771e3e0bb2081c1cf19da329c11993550585029e5de8abb183a2f8c5e995a50586134c5e38a930772487cb6698a917b50226623839716c900d601a84b5095a318a01ac103006a236c012800304ee248c102961317de0aec6dc860d15fe2c0c37080891ac6073405388d30e46331410882bf10e20474bdd8dc8814f584c5f7860d0dc20ae44388a3305823312044d61317de0aec6dc868b0c1a2bfc58186e111b61bd407d8cc503920afc43886250d1a05a40f382c111a6122404483e7014e372467b85c90aa50b06b098bef0306362215dd61317de183437098bd05ba331415f8870840b236c001892304ee1b740818035004a2e64102827d17de084434a80131ac6) (ReplayFast.packedGroup 6 0x12e425a891d123e11bc23b8009006a000c9ad800f00de020662388b90daa1f844728fa118b500d601a804b901613ac6238047821e02240758fc6806b1a54ba98c470fc202245b286cd1909002623b891f123a12e425d80091016043c01a82ed09c656dc5d197171f3d00d623b8009123e247425d80350fc2043c40580eb1f3d00d6004847708de349c5c28c811a69004e34a86df037e31dc211400988ee11bc48f891d096a12e425d800326b600242ab800f271e004c17682c7072e039c7c8401380de247c48b88b90dc21bc419081a9006a0b0c31e8a93153a28ac00981c70be61534a8f40358352349c10b845927c5002623b891f123a12b400480d0804b0f0c0bb84b0801312ec34a9753096a12b400c847708de073c01282c3152600241618a9b14f62a744bd814902963362012cca7170a0d5c69f4013a9f22e9a007c0b90dea1894346816903ce02cc03196e729420fac1f4925c80132dbc76b8b8c800700940078c69001e002401a8003095a12ec25c8917123a005c0378013177a11dc02584f710165b140cf8047031e180430982da80972f4430692ff031e063408284250102326c64a8c9d188e314436a87e107ea613a009c01700de1094b098145011e11dc4058c9b188e31ccab28c7c801f00240128003001e012c046825d0026243c239847b1a5604ec23d8d2b08e6040c0d480f48277330c6648c791965040e43897d9033e03d61b98d8d071e5a12009c009011a0974025800f004a000c07a80131bc2040c662821108e234ac0db813b10e2008c6df413b8d0a06a41b2855f1b7e25e407797cb0322282454194d11b7213342e197151b91040e17d8de1198a1b7446995d510e2376c2388d2b0fc20b7457f8db9023a372440d85c9070204943d54013801e00946f08003004a0024007804b011a1c44385801308fa0024046825d0096003c0018102802709746f08cc508fa0b0410886f310e2004c45f8d8881eb003c0018922819b06a41d2408d8096003c0048035004a000c066890f01ea0234391822109161c54acb84711a56202c90481b72d8a0f5c721408d9bc211c4695808d101606dcb628d2b03d233146df821101de008c0238f9e811b5e54046887081eb0024007804b019a243c0f48035084a009400186f508fa03d4c4080fb020e33541d082910602190c14581e304a2063412589070e1a184c42641078856358a07ac00f0012012c066890f08fa00940018de11b1203d4081c55f004a331414a8dbe81eb1834082935b031e0d7c185855e819b0094001892311de23c4239847b1a5603d40818de3310234ac90c810709560332083cd89042e11d45528f6d091e21c4bec819f297236fa081cd890206332463c8cc28207378c6df8ed702b903d669592190c1a5e5425b8871011a620407a8d8d1b763734420830f1bbe1724174916a81eb5e54438808d31020336194884109390236aea8cc48097003c0048035084a0094025825d019a2fba025c00f001200d401280030096243c2128de117de023436e84711a56584c6628dbf042203bc14d408dac26378423e855f05423312025c00f001200d421280250006248c46d88ef11d223c4239847b05da012c1318bee80971bd45f7869502d6584c0eb820304160fa40dd866f03b6601c24982b0801f002401a8425000612b425d84b9122e247400b8bd108ee003c0f4804b014e569415c880b01ea35540468d4e81eb0ae400b806f035211dc23781c3103a0efa053c72d0e7e2274140404b801e07a448b847708de002400b806f123a12e425d84ad006a000c069804b014e0bb440581e91c0e0d243f196c5008e3ce2053c04b101606a40f480a70193202c18f834902a1029e0f4850f0c2600b40c787e1008e5b12025c1a90dae1b84306818f01ba01245488cea809306a436b831902061bcc07a400f8012245c001891d097212ec2568035084a003c0668c17019a005c03786d70c3e11dc2378049050e306a024c0cd17a24bfc15c86a12b4a04540538ac0801f245c23b846f0012005c037891d097212ec2568035084a000c007804901a611dc405846f0406067c1f481071c721b5c1998e3a8093000c48e891708ee00d42128009095a12ec25c846f001e005c037804902d604a4309818f031a0324a25804b0a3104a660d8c1d17ee2f4c1ed82c3153a282c5fe80ef0add01260018035084a002425684bb0972245c2378477001e005c03786d70c3e247409d818f031a3ca4a2581e1009601242879715005a04fc5e48bff17ca307c6038211025104fe09f8be718021614604413f85862a4c954931f17b501260c7804908ee202c2378e631ca60aa43d8832b060504ee01a8425000616f438686010c2604ec60d8c1d1016112c3538bd30fc20d2478c813e8277202c101820b033e0fa40e2810702a204ec71f8df7114e381c2548e1882a31b5c1998df9039e06447044107850600b2007c01700de245c5e8891d0c1a4bfcb0982b9031a045400780d2810319a433398772d9a10841e4806b0a3d003e0538c1a80130024012800f18d1004e30f86d703520204117835b12e625dc4eb8a270a8e547c0e34009801e00940048013016f11cc6f040138012003c012801300ff243c6f04013801e0094001892308f634ac2af8d8918f2378a004c00f004a2e64007800311b6248c0098237006a00946ed80090e22))) (q (ReplayFast.packedGroup 6 0x5c0048bee8047008c0008025009e01ec0e48187010102264ed89dd25224be447081f503da221c342819f24ba322a040c023000205e403dc0230002005c5de4045801200a642388db12450096012802900460004022847300f50116022802480f71d5c64f40298392008c000804508e200a40cd404580460004022861918bd01163ab8022804b008c00080170eae2f02011c0170012000c03a8023121e31a45f78de304220724239804b1b12106ca098ed72fb219344b4935e804700246348009008a11c46958237002e211c00180750dea084401a88d300fe2fbc5818aff0fc20724012804b0836189403d86df004627dc6df860d05ba05a4bca811d1b7205cc6e4868b032a13d42e494a680f71b7403d4025801201fc36e801708e234ac1348b99021a0094bb7935b2e5a25e46dc881114f6178c473404b8d0a0d940d482a2808f067c34592ce808b002463480030012005c03a803500fe2fbc6c481c9025a060c20d4035801214ca00bc0170d2a000c0228001006a02a4055961304c6013c42380090006248c61c87b118e631f447788f108f61e3c38982ed03023e6a01ac017008a0004027804b005a076412c8695108e00240018075124632745628ac916ca322c47788f108e611ec3898c5b05da0b44461803518fa05c43f183b7008d00d638985bd108e5d4c9ad8c83190a31cc47c815509ea1a0c55489f50a3628542668034809f243c64d404b808a00240008847124632746158b6508e60e7c0a340458012005c05b8847002e0024634807f0576248a016c1d904b21b7c09340178012000c03a8017015202acb09801328aa00b4238884711b6202c3d8804b000205846458c3918e6011463e404b908e1ec46df82f719ee36e46e980458f1e3b9a016c2632c2600b40008213191630e46398c7d153a133c34185d50f1e1482016c8470f6236fc67b8db91ba61e3cb6e401384c6584c05586df1e82004a00bc8db108e002400b826f002e11c446d88470012248c9be8025000230ac628817b188d00960048847000601d46348d631a562e64662810d072e039c0a4822312f236e44ab804e802f236c4238009004a10ec00b81ff1245005e13c8695004a002446d8847124611f40018c69173233146c4810d0dba1b8463792350e2200b40578cf7073a005c48485f1076a0c446e4811b2025005e04d80a503ba10ec45890511d4e4d9421083c90796009c2a880ff002e164c292875f0d721e0cc41402d973201d46dc85e32a2a4884c0b4025805a1b7c9b181bf07c2107c012402d804a000c016800116ca3144645839f008a31f41098a9d153e28ac99c93a7093e30e42128049815e107c65d8c72808b1b541cf800115922b1412c869500ea1b849ad97530e2631cc64285bd0d06011420f819f008206d408f881b18961eaccb2878f0faa284450c8c390f36256404c93bd02ae009c26680dd29bd011600084250886127c3f98c38806b4b642ce402d801200946348dd31ac62e646c486dd005a13446df402d8c3e2e6412c8695108e4d6cba98db91b921a0c37784f5017a047c40d99651422286450a89cf136247641bb83fb07fa197a012c847001208a46348d63173233140868223108e31a46dc8d63173233140b38d88802f16341ad858e801f33040008c26801b2db40008b568013002448f8c9508ee11bc004891f123a245c25d84ad000638ec71c8da91a9e0c6436e8217001a005c037861f001e380cabb8a93153a4aa430d897b279a3854a5c8d813102067cb1880d2801f005c037891f166e2cecb09801901a50036004846f123e36a448e8e390dba245c23b8d4f1c7612ec2568baf01ce1e346738b5f12fa2a7c11e984e8013245c0068c9d001a11dc2378009002e01bc48b891d1c7e0c646d88d572f26085c3f08a9d12f6282c0078e0901de52e42b781a91bf2051460e400fac260d9460e400d88ee11bc004891d001a005c03780811935003623b846f123a00341768c791b5d003648f891d08ee000c25684bb096a245c004846f001e202c00b806f0dae2f4425c802d014e003418f80350fc20d24056833303525b0c5e7400db1025694012800d008600fc2724035825206a4064402d923e247423b8003095a12ec25a8917001211bc007880b002e01bc25c80a9015600b4c40841f03860092016c02d0f6200d43f091a3234e21648c340358f624874863402d8dae16f430080250fc20b0c5498a9d141e282c0a08ed702c6334a012c02d1a7e633c69a400f802e01bc5e886e10c1a584c97f80a70032003c1768c1b019a0b2a00cd2ff0cd2183437098810d425694126815f008a04f2007c8b90dae1bc430f81cf063e0b0c5498a9d2552275c5158547001e2f8c26993cd07725b345ed400f838e54840244009922e002464e800908ee247c48e8917001e0bb45db80191016043c1f28e0a803311dc00782ed122e24740048bb701ce0e5c25c84bb00064d6c00c8557271e3e4200cc6e108ee003c1768917123a00245db80e7072e247c25c84bb00061a5438980252b6d003e004847708de247c48e89170976003c405810f00321f843f88f9e803334a45c48c811a71003e004847708de247c48b84b5097212ec256800326b60064007806f1aae2ed460e8319035218f200cc0191aae2ed418c832e8013247401a8009193500d60048477123e247425c804b0976) (q (ReplayFast.packedGroup 6 0xf1c21d93430eee0e6433b8e7f1909005e45c8001263e2a9494884712e46311a009c025122600640008c9d00122d940098c51255a00aa009c019000200945b289191936244c64e8009263e2ab499c80012eee11c46234009804a246400c800119360024012891908fa244c00c80010006327418c8013177a00b400b825d3102284c1b48c85005e31f41cc88f918e62ab40569339062e30e200bc0350006002400c8025123211f4009802d03ca00045de8c5b1226327418c8ac5002e01d437a8b650062189434686df24aa044c0108711005210941c481210a5a32144088023048e090c12f81b9285900a69ec802880431a344c69779004100c60008ac715860c9403a8c8b0daa1a14014842d18720e8c148838925920484296975513b63214412881f1112222c94885ff14be28ec0188995309e0a243ea852f22125814882402d80022ef462d8913193a0c640788c2a8027009400c80011226327418c8ac9158a00d448c800900061bd434a81dd0876004c016825904ea0bbc9b7841f191631f45b2819f00820f5c01f8aa50f360114ab48c730c221c4c09b86af09b61ddc642889f061100fe5648ac52872584444f87191909004e34a802512260c6400c800118b62b2456280350012246423e80031856086401f8617013e02acb098263002631cc63e92350e26322cab1819f036a036c30f9569190a186c511403f8002050c61540358032000400480251226246423e800300ea2b0c5638c9d18b60c6462892a3154a4a4401f804704ba62045098369190a322cab18c7d1e4a5d6cc27820f11161f6407180351779011e00c80251226000464e92a3155a4ce4552879b16ca613461c804511222ef2022c0251226246400c80010012000c0168275191631f42218048807f0004a798c2a806b10a445381cd263e2a9c4e08403077a0eec97c8aa51172187c3428f25010e07cc10d84fb09fa06aca104019802e002400c855f1232378200cc009003231a2011c4c908321074c3b80650f0e22b405880b30fd20e8cb8140218dbe1354346800324aa184443f887900450066004801700421b7400c88db006a2fbc0128de3117201146df803f0836284c08c8b9908e203a4036403f917200240018075035201cc01f812d154a19749e140458012005c01080251bc622e401a8bef0032236c00186e102021a34509925505ba2e646dc80b328fa019c9088dc90b9613d474240358012005c0108019046e000c01680351bc6374c6df80451b1211c4695846918162a92022c8b916062bfc12c8695042e00fc55293cd1ac60bbc91a80412786167c44f87191b9100fe10b88b90de21b747b692911182024a01ac01911b6002413a40238e2e02e41ef94a0803300246348009002e008446d800300ea00d40018009002e008c00c86dd00422fbc6628de30d2a10ec0ee80ab2c26098c00986f3042222e41038db91b7e374c0cf8683099e187c9de8a23145a289c4eb897d153208cc2b084fe8033008400c40238012005c01088db000601d4011803583d200946628de30422072445c804b083604240618dbf08e20912011c009002e008400c8025198a2e646f180230012005c0108de3117233145f781dd08761a5458186dd11b61bd423e8d89087a47bc76b84512c96067c54980dd01d20ee491a8a5911ca36fc38888870faa045c1f8853b0b221aec2a794690b75009600480170abd008e23882728043244c2af4019998a358c9ef8de2802f009400080230042005c478890f18563274c5e8c730002620464284f50b92211c641847308f6316c62388c312a62a9455489cf142a167435396ac802f008401280010046211c0048035009e30ac00c80fb002d0066000872300b231f200bc0250002005c01a8bbd18a210a401080231856013c004800308fa04cc0008bbd18a210a4c408c8504ba2b24562860d00324d6c4848c730b920e2c40d918d23360e84223402989420a5c94e4021804a00044238029121e11cc0104029804a00040118017000601d401a804f18562ef45b2802908e201346238c510fc210a40e680892d2900a60128001006a2d941cf8017177a013c004800300ea11f401f8c51029e00a43cb8685008731cc16e8c8a807f0094000804f18b622fc5b2839f004630ac423824903960832014c00118a203e421481cd27d500960048c69004a002403f82bf00123784012c00918d2236c01188470012000c0238471004a00a46958aff198a2c0c12e822109161c8c38a95a505d6093c4059209008600fc08540258012011c01180250052013466240258012011c2388d2b0fc2009446d8023002e211c00180750dea01144698cc5173204346b18221072e039c37081cd00c6106c4d9868d2bae0b9c7e340638352012c354863c808f018c00488db004a008c00b8847008e011407d8cc4808f1b74004800300ea33146c48d6304ba085c0e6812d08361a3436f8a332ea21c7c0238db880c7002446d847d0046005c0018063008a22c457f8cc5160604340f280b5091a1b843e98065037a07dc480878304fe1d7ca3a82ad01662a2c34989fd2b421362031c00911b611f40128023002e000c03a86f5008a2bfc6628b031b122e640868d63042e1b840e6804b08361894346925502620a140b480b328fa1c4403180670cfa241c47f8905115e22acaf582530ebe61641a58536804b) (ReplayFast.packedGroup 6 0x11c1308b712cda1ec40208d10808f1f245d9401584c20eb42208477088a02a41f4828b0c8606340c280150c1e2012020c4b9312100b6014846f000600b462d8c9118461b3c5648ac508825a7c54e92d50dfe31cc34b955916ca078413080ab1126075cc5f802700de5acca8e85cd190900b648a802908de000c0168af515f236a46d28031171a07841308ca5196e12e401f932b2cda364467987b10722643a01fc19f037e24fc946806e80631b74018402d8052011c01681e10092010401f8b37167632946734041917e085cbe5804b1b02380c0e98a4f04765464020404b842e22fcbe586dd2d3e2a4c54e921f25aa4b748e386ff15d635b403794591ad10126130844116e207ec4f183d707aa01bc25c966d0f62471cc488a4b30ba342a016c0470dba00a42208049009600b40278baf15662adc5b7969f090a28e40ec8251153a580496a86970dfe2e72027c7c9009e2cdc59d8ce70d2e121451c81d90751012e12b802d19ce1f245b7402d805a2ebc5c597192d3d012602380290882120c0fd8c4103ba61dc1eb83c90976278c103820300de1a5c032804b009e2adc0248b6e809f1f24c2d997880971b748e38a4b1eda4a440a4982b175d011e01480031c622ccc5978047175a07846528ce5009625846bf404b800609842208b7103f60f5c1ea84b92cda34243d89890808f000c0234049926608fa023c2e51c610106443819f268e01ba017c30f06f647548ab82b7225100b645f821102923bf44b995111b0100a623b8029188e00a40168047185a2454242846f18ba11dc64b804104b620740174041992e12142378c5d08ee2d9c1cb84bb09720102023c029177a2454014804708de316a023c02d0052000c5628ac9192a30ac648969f0d121b3c54e8c3f25aa31f48de87010dfe2d942e68c73194a105c642402f861e0e0425c9088805b00a45de8029005a24542378c5d192e5f140018c932d56299c8e38c7f18ea0b74037402d805211bc62d802b843264bc05d4029805600a423b8bd28053245423b802b1aaa00a4237802f005a1a2494f8a4b1eda4a445728ae11a9e349c6538ca5187e085c9f1941b1a6a2c2c0cf8887056601ba016c02b005900be01593a3005900ae0158c1b122a00ba01fc8bf007e5a7a017c02b08de2f8c61e8c16805700a4017891508ee11bc25d802b095a12e471c8daf19d60e04020c81d102900ae25d80410df2486c03786250392084434486d108ee11bc25c929f288a29245258115243e3db449f97910462067c06e818b008e1b9401585970f9e3b72015c6e501ba662c3da857f0055011e05d8d94808b0fac1f483d51e2901060018e34805f010448a86dd08ee11bc37c84ad097612e494f8a4b1eda4a4460580451b52364c3f0979311c21aa445b938b110e2c2c118819f00de189437292e1005e199c48587cd127a662a022d29f14964a447b684ad0dba22fcaaf88e5066e099a020c91508de000c6d28003187a38c201fcfd1152500ae1f58646805311dc2378029005635545e98915000600fc344929f14964a440208b832afa2dfa020c6db09a229fc692403f9702348c6408d4a805700a436d846f000603bc0208be31826306c5a98a7f042e22fc37685db0fce00fc32486872f2218bc5fb897300563012020c915005211bc0018041176638e471a8daf0bba265a020c02908de000c01f8baf175a2e343448c3e807f00a43f384770ab2202c08784bb265900d68f98d4480532454014402f8dca5e0a015c0210a8e29a2014c477005200ac6aa8d4f08ee2f4c23b8b850dba11dc2378003005a1bb434485e5237a29245258a4d1eda27e45718adf1a4e085c45f883b2abe4f8c58587d50fae037406f80e5034201bc16e86e51a5a187404184cd0ef6146c32884f9295e275a016c47700063532015c4bb005200ac60b8baf000611dc23780e7005a36ac7198997042e1b442e785e10462385c6fa802f12f100b6073847708de1b740168da9132e2d7c2e785e112f238546f9802f934e17c4aef830f06fe001419e402d800638c2015c4bb005a2d4c2378003005e00ac60a402f8dba00bc018c8cd14963db4948847e805f000c23782e517c100b6237802d17661b74017802d00062eb2017d29f14964a44c158b8c805b039c1cb84b9096a61d4016802f0bca4a7c64c8a5503d64e4a017c0e71f2211dc23780031b4e394cae9402d872e039c25c8f9108ee11bc00187e11d7e0f0c1a690a52112179406c402b8f922f92014c4771016043c23780031a6a00a470187e107c62e82014ce01174638143e48d94804b31442138c38804322fc010402393a625ec5af4021842e275a00dc5bf0c36281450b40198836322a00bc36b1935004e64380011b95002698f8d62800f230c22a4003801200944898919003200040018075158a2b2464d8c9d1172004c5de80170c2e006c628997d18560724014842d08e230e462383ab012e0284056822501aa20f41be8c7d190a1f44370932301162044b02800709dd006e0008bbd1d3e327200bc025003200040098bbd1232326c4898c9d117222446288009000601d45b2801b1856121c23883c7188e0e4c090802901aa14b4642842518fa20449ac862c8027006400080251232326c4898c9d1172002400186f50d2a004c30b961304c631f438986af002e31440ee8ac9158a02ac63980a9079a)))) (q (q (ReplayFast.packedGroup 6 0x4acc03f80471b924d0c6dc8dd31d12291c30f8dbf1e6e133c06e801a806f358c0148025088633dc2128de1117e085c020801907be017c1de829d03b2112469580031cba00f45cc8385006e08040fe803b2f66241c898403b804a110c67b83e107be1be400197b3207e3acc89d8f310efa02142bc803b226500f60ec8b0315fe09541d38fe3256601fc0238dc91b7259fc6e98e89064636fc27484cf02b244cc1b1912a80671a046da4029803200f2012c0290006376403e8003004a01045f78c6900c63622012cbef1bc21b3c020844908fa1bb463480251ba6187c043897312ee3db40108a271496071ca0284cd0ab636fc531805317310096634802500634e8c66240258c4a31a410b88bf0d9e010403e88b100661be4001848d03ca02d4751843304e21a3c03b8a4b1eda4a4447292bf0faa221c01889f1004a20c4b2c4089842e22fc5248a4b139a4a448ec82cd257e23941de87b880fb00cc00c8cf71a5611c46c48de1117e31a410b8bef000637640838d63039a1a243678b0115fa4dfc94f81a7034229245258a4d137a27347b6929125f20a7402f8455059a557ca0d88e503ea101c1de80c10e9a01f44549420806700a40194083810e0592019c0191a560a4423880031bb200cc21c82f5003237845f78d891a56020c6344033805200cc0018dd8806700a40194087842e2c2a019c033003234aa041c8bf042e1b4494f8a49149627347b6929127c6557ca0d88e5033e03744438e2e806711dc63484771bc211c423b80331b11020607b91c68067085c5f78c35006501de94f972f0d0e2fa2019c217117e1b441488afd16022fbc6b18689253e07345248a4b149a27347b692910f824be422984552abe4f8ca0d88e5084a0eec1de830d0626037401987d50e9a07d41ae888f07422a045cc8077068d01fe9ed83df0d9101ee34b923480e710ec24688b124b24d941e581d902fa0e8cc23835d08ae028c45b8a8b2c56520a033c8b103b21be434b972705aa10cc15686bd0f06520a027c1bf0d220a440548227032d0076246843b30ee22c40ec86f90c4a1a442fc8433101e0a9c2469365079622c40ec86f90c4a1a440bf8b1305f20074a4187810b4e56c2026c1af2915011e12a81d90d2206fc38482df02e900c6095816d02de445cb29888105250096367823101ba000c01882530cd219ec61b80248063000c36283ef0cce0096485892b10d2192a00cc02d002e013c012804700320c94016800308fa1124245804d265e1c54acb8c51177a08d449584290061013e00c802d18d1012e45f92dd1dc226041868a94804b011c00c8325005a000c23e8c69192230ac0338b6500e63144a248bbd0096322c0488025009d01ce63484892e5a24ac435837d2141019e00180731921014ea078a5b0b9e019a023c053003200b40018c691922011c12a8b6500e701cc63e845b0087000c64891c730a2010a023c019005a014c192847d009a3144110848b11a611240018c69177a10a402395bd00630df40184073b11647c4c4585db1496281cba2406d8c3e1b54518405380320c94016800308fa31a4136826b192230ac9be86cf18a2074c0c9855f0096322c0df8691009e109401280a9296229941ff8c72809f074c56295572df61a1c63e945918e5012e634800319221b3c280403180a60b6200cc325005a000c00086dd08fa00646ec804b198a63dc5cc8b2701ce00c408a855f009e36fc5d295e900d3173c2f080679b9260546dc404f9816396a025c001005a0c9423e801926fa358c5818aff0006376446981d3009e2e640338dbf2b32374c312869105ba079c3728db907ce1a1c0258dc880cf08446058c32809f0844000803102920b842af89731b7e487c11c950300930454c1d8dc8803300b4192847d11a6000437c80031bb22bfc5818bef0092011c0318d6300ce3314029848b044256f494f8a491496283c6058dbf0c1e01a400c862501161b9416e8dc90d8e013c6dc4069a53e293497c8a4b0f363db40e68689000206a40e3937f03de08ac2668cf700ea0374ab7830480cf00040168003064a11f45f7804700c6358ca988dd880c700046ec8689009a5cdc6628dc90392012e0929444809300046ec8bef064a2e6413880310abe012c6b181cd00c6012466240638062157c0008211029225cc7b6921f1496511ca818b69022a372402cc1891b71012e6ec804d2e6e012c6e4404f8a8e171cacd95ff2c1d012e5d2829e80932c9c0298715239201a441a88612412568469e4047805a0106001892a805b11dc014802d1aaa311c23b844108de000c36e80411a9a2b945708d27194e085c45f84851472095c0ec891504a21ad43629601024e353c333867f0d2e01bc61f890b1a5a34d437f85df1492292c507929111ca1f54024804717090126408811532ca3abc69f80dd0b5614da020c91508ee000c6a6803f08de349c36e84411a9e01045c28261265659b41018d2d0f62487403a86870dfe177c86a8c3f149a34d44fc85f710fa34fa020c46f08ee349c0018d4d17622332016c02908de000c0168c9b1c6a36bc59f8b43008233ac48a8e390f922ecc023c1e11949010601680411b06326c2378daf000638d4368802925ba074c4c0921f04763db4524819f16be2ecc9958862808300b42378daf000638d464d80290882120c0fd88b103ba06f448a83d51c72) (q (ReplayFast.packedGroup 6 0x32c06782ad0e5e1cc43c288d9037a0c1c103406b864a5274934944b00b1009ec3b81dd0c1e01ac2da818b031a03f404a9659004e1e14b11407184c21104c3586552cd901ae0358449064a5274c3b911724d2180c3928785053210741e4851f10d901b6015844108921b3c0ec8257005201bc8e38a4b25220016002984e80c31b0c35a81bb00c217f4101406383b20b44a36820280c31b0c35a81d90376080c168940a80bf52ec43a85951332042a008c86f0345002e25695e70d861afc35a825703be0764128844100520c940128019001617d4419805f00221cfc79194bb116a60fa02fc5f50d86076426d96010376199410185b310c251d2005c4ad2bce1b0c35a825703b224c412884b9088200a41928c55027201840058893040652ec1f488750215016619287250e5e1e144068071083901262fa883324d25e5caaa8fc4808f106421083d7298d007e00f813900d6011a015c05f0d9e22fc024801900b2018c344972f14964a444728a49139a00ac10b8ded06621152015c02b185d018e024801900c501a640e908e80b3112402c832508f90166024801900c612ec36788bf0d125cbc525929111ca112402c406784b60166256805880c722fc5e082172f96543c60089d3139a4b544bd8a932e5e471c9f1941b0cfe1ea4037405f864a506202dc4bb000901261928449009211f202cc3251f81013e1be8d86809301240278bbd0d125cbc52492a9279a3142029c25b064a11242568f0e800b0c94002404f809222fc02695713281012625d804f00921b3c3d28c2a809f01249e488bf178e013694f8fd114910126240832508923c3a01ec6810079011ec3b96550841009600c8024800b3c2c00240438a722fb201ec1a9007901068f8984e807b62dcb97403b8a9628f201cccaf2796314201bcca72796311a016c1d90f2500a60ec8708804b000c490401b8d3e1a74b5640198032006c00080218006324200cc01b000200645b2845b0086622c63e40198036126c00b80010032311c2388c5b117e1b3c0108003004a30ac3b982191a420de41c184251872013c64581b1238d009623886cf00022b24562849b04aa01fc0238c7319161a1c0128a491496293452a8a0f140e27e499c92950abe3a241d38fe318fa321426784b2804b1a1c38086ff0ba6157c7448c7c8043006c24d800100322ef400b8ac51592311c34484712e5e316c5248a55133e487c99c8c51017622c4615848d062e128494a92c9187210942af8b6505220e8c026401b805a006a00eca570579006e0018dd9004a000c00d8de100521b3c634801d198a00845cc826d1726310c6dc819f00f5008600e8cc518d21cd4012801b005200746628c691602378457e81dd08760fcc0f482651b721a1c10b88bf0dda1594c3298571492292c687921f139a01b40d681a529ee11548ec80c731ce07449d2401d804a010400d8029003234ac6348217160637840ee843b116241449be8021033202d4a458b9907b20f5400e80671ba636e417091c70bc236fc5248eaf00921ff44e680dd00e633da00dcde11ac600a4634801b198a1b3c10b92dd13023db4118921f14924a440e9823b033e22fcc328a4f0e0a471c472867f110e374c2b392e11b7d006e00d8029089200646958d631bc2010401281d9004200dc01c8b99007a33dc14e838500a600ec1a9835500b636fc07484ed14fe3e347d88dc90d0e11ac02c405b96062bfc37c80491b721a5c30398152406016c2c88dc92d921d9c29285cf267a3ae2024c38516d217840428a5512b2056c4f3804880a7595c15582090d223b1a01ec217117e1b3c1d198231b721a1c5b48a7f1492292c6df89cd1eda1ff422a82af046100e603c80388043085c45f8449037e374c01e8b990cda00840348dbe807b06fc6e9861f033e09547f1807f1d1237246dc8dbf3112635a01bc1d9042e112401b8cf700722e6401e834f07e20ee48ec89d113a6255c96a897b16d24eec6dc8dbf302a480c6e480750b9e279a01eccf7070a358c14e803b2cae0aac154820924061c9400586911b7213bc6e980851e8a3c047a6403b889241d4898846b200a047c6e48189307636e46df868714fd00e66b18cf7053a2c0c57f82551fc601fc02382031b9236e46e98e89043a595c2e38dbf011e658a01bc1d9052201e4c1183f1173236e41dc8d0116d100860cf81bf27c6374c7b68e56803700a46f08d63004a10942218cf70036331496e8983243e2704524829d27065cba00dc3e1004a110c67b83df07ba109401482171bc222fc22486cf003234ac6b18b0115fa010442386f903b20a7402f83bb077a00dc00d8b99070a00ec1a0835306aa014c6df80210cce018a010cd63084a33dc14e8b9900a61be442383850076085c03b8021007a416c8139073210600e418a86628043109414e8053117e085c02f83bd07762c0457e8691004101de6b1842519ee0a745cc80531b7e22fc10b805f077a0eec5808afd108e0804031d2e10043374c340861f042e22fc36786ed0e06615c5248a4b149a022444589cd00423db4948871b11521154063822d11ca07545364053842e4eec53f8bf512e500f65cc86f908661abc31286bb1ba6485c33685931b7d00ee01d90752cae0b4a01dc20103fa291cb6b82ab1d92391c29e8ea480370f4c1ef942303b2110c67b83dd16062bfc12a83a71fc6) (ReplayFast.packedGroup 6 0x2e3c6ca837f3175002618780eb1f6d001e002800700022efc164800918a5001e0048005000e2fc4635800b2746331a005c0050012001c6b288a717e200940058d8b08e208846aa8c6b160a2c1c94f8a4914964aa47b693c111f61aa441483652f22004c6ea808b1b81002e0028009000e35945f88e6b18d5001e002846f1b5e001423784771aaa002c00888c3000e5a146754007985a0c3c003401197ca2f245ee88c31b1d002e00284771aaa11bc012800b1b5e326c7358d8280172f945ee8bbf1186229ca8786d113a6273c4bd8aa5325623f460388111a8a2d7c5ff882716a9001e10c926527ee001a004c005002e306c64d846f08ee1b446d78d5511860c3ca87968513a633ac4bd848116be01a412d8bb2800b002400c8003000a38da004c01d000a002423b80031a9a11bc0018da50006324436e88b90006002c5d6400988ee00140018d4d000a11bc0018da5004a0014011800908ee11bc001801100de0054648401188de00640018261088200941d684770d2206fc4f18091317e085499584991a06595c02c8010802b085c36e88b90de2000c30f8b31165a03646728661000e6504b5c89d3139e273432e88a5244a2a94549823911f25844a0d80c5103e00ea004c26108de000c5b58015004200246d2402388ee00140018d4d004611bc00280031922000c6d288b900061044609402388ee00140018d4d08de0014001802300a63162011c46f000a000c6d28025000a008c12d800991720022011c47704b611bc00181e509023c2c6f28da48017008ca8740098006085ca878ecb139e2a94b0888f91ae620447b740058032001400480011939002600c8005001211bc6f1400980120016005847108de001405f8d2a800b013c005846f18d24ad4027800b08de0014662400b800a002c65b92b518b50016002846f0039001600280098032002c6d84005800a126c00e40058032000c004801d000a009c12b802c804f002c62d800b004e2f8c34495131ab9009e0058477004e349c367929f14964a44c2781e500b5009e0058be2800b00640018005001311bc49240058012002c6c4800b0d9e11dc037802703b2095c8e38a4b252200146934027a38e292c7b68be318b6349caf181a9045500263678025005211c42378d2b004e01fc5ef88210066002455592d50e0236e42e38dc8804f1b3c02b91c714962fbc6348f6d0f364a44605984f1b7e1f54013402980163624005847700de1b3c69391c700ce0102013c1a9038e08ac2668842803b006400189248017006400189250976002c23b8019003a355c23b8036803b007423b800b004a00646ab8441005201bc3408477002a009ca898d1a804f0764220847709024ae4c3b8077041e0b446238ae5170a47d417080611a69005623b8b6b002a0e1c68d401d801611dc00c801d006e31245ea93a31955007600584770032355c00584770056002c01392b9041e120423b801d00de10dc6238bd3170a0b8494f8d35149601143e04027801611dc013802b988e2f4c7358d1a804f11dc21b84812bee63f476f92b7022a007403781c109be311c5e98d3f1a5a4a7c41485c712710076623803d17a5002e224832508fa12ec013801d0d9e0064005804b19d9002e0158441005212b4af386c30d6a0c9401781d91262018c25c802508923c2c00597972402017c0d9400b889200ac0ec83251e1600bc25c8027003a00640d98b4b001500be25c8027003a00ac22084490032000c0178039088a4cac1018d03064a1124367965700b200fc025c04b1b09016618e83452cfe068a01fc963196100be0f084b9095a11041928449004a0064178881d002a569402e827b005e2b6201ccc9d007e33b2013c02b13c601bc00e86cf0032009c8e38a4b1eda32745af8bb4804f00ac2568071088201dc0ee804700ca00e4013801d07e6006457884b9064a11244759659063a1ccc3da851f00e500e60ee81b5079262ca013c1dd07d20f54c59401d897601b4015801d095a009c01c88a71d96650410c8c2a804f11040ee804713c601dc03782e30d9e1e940408c2a803b12b425c844900da000c015802700d6340c220832500b201e4b2b8075003a21b203ac325068a590cb32876500e901e60a68b6527922dba02cc441064a009400c8e530826043cb6d82a900b200449c783590f8e249cc7787250e4e47ac3038845110101ae220832508920774023806b00ee23acb2c831d0e4a590c25c87b480ef0774a5581bd040501ae22081dd008e104c1568785037a48d410186970a69009e2568025075a00ac0f0826100da110419284490006009c00a8d0300d63c8403b80791e6e062c3d9887503460d1403ac075026901e6012801504c211041d681e1064a00640018e5302223ca406580cf055200441f583e907aa1f1c493967d1d025b64b3598b480ef00541308441075a0784192949d2cba016400882992cca1d940fc80759d9a0b1416b913080d70c9401280190c1e01ac2da818b031a394c04a9657002209ec1f483d506b21f1c49392370a3e1c943938881033a211435a8e6080230044195406b864a5274b2e8059187621b491b82990fea5e2202cc203056a0fa4437832a804f00941d6802b03c209842208325089207740238071004e01ac039818511d6596418e805880e709844f180030dd601c422081dd008e078400c81111e52))) (q (ReplayFast.packedGroup 5 0x11ec006c37d188d002e003800508f6128c4ec89cd00022ef4623868900365192004c9e125aa471c6454007800a11e4634800b002e0014486800500124f140078217000e1b4423c847b1a561e648e38a4b1eda2d7c00693cb1735003e00b8007000a11e423d8d2b002a00449e2800f279624346eb801d1b85003e65e801d001d004600a8017000e001423c847b1a5600449e58012802332f40088bc2802b085c00b80070da2001423c847b1a561bb423985590dd21fe4586860f01e600549e281650c3e471c5248a4b243e3db4118822f01ba067c99a97890a6e151c2cb89d7118624346648b0925ba359c028942d0876219c0859343075621ec24a840119f1005600b80050ff2085c00386d108f211ec6958473000609ac00a8a4b1eda08c406e93350b2e399200bc00b002e001400493c508f211ec69580191b7a374400ed28d1a890066002847908f634ac00493c5002e02748e38a4b1eda35146df4017800a11e423d8d2b00124f142ac8165238e292490f89cd042e1b445258f6d046203b4070822f034a005c96e8afd16020c3ca85950f089e048c1794017800a001c23c8cc4802b4a7c5f74011806a4a7a004c005000e11e40188bee800f001423984791b1200440028479000e4f1403f803304aa002410b86d108f634ac239870314963db46a28231045e03740cf966d1b7e1ba43fc860f2f1212dc91b8ccc80130024008c217000e00149e286d108f211ec6958799238e292c7b68b5f000a11e45cc4009800e09540044007800a11e42398d89000e00440028479002724346f140119186001423c847b1a5601345f74007800e002e002847908e63622003c00b0da2001423c847b1a5611cc001801304e20ecc008929f14963db45af854517360c3c1c080072111004e00284791bb6004c10b86d1000a11e423d8bef253e292c7b6822f033e34ac6a280830dce226496f86651492283c4e68dbf1ab63724a8786a519b5004e10b86d1000a11e423d8bef253e292c7b6822f033e34ac6a2808324ce36e2008cb4f0f92010a005c00508f211cc6c4800508f211ec0058d2a8013001423c847b1a56000c0ec892900fe1b442af8db900121bfc6df8a49139a283ca8786a519b6372409785f70a9a5fdc128400b98f2376a004c5d91345001e46486fb0b2e3c2c18d80d711e2228a002c005000638d400c8007000a38fa003c0050012001c0028c9b1b5e4f2c6754007800a001c004c46f002d001e0028007002e00146d7800508ee355464d82171d96360a003c005002e001c21d81d9000a009423b825709024ae46aa89e300ee3c2c5b58047256e24c412886c305a2007c08a80490012) (q (ReplayFast.packedGroup 1 0x46488003000a11e417e80018012001c000805500090026003800508f60024000800c8013001400593c5000e000400484a28017002c0038001000a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42640 : (runProg 6 (evenMask 217) (s42640,get4 s42640 0) p42640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6371 := (m.poolC false [18, 30] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6391 := (m.poolC false [18, 54] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h31 h60 h64 h78 h87 h90 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2779,Z7078,(R u1 Z3 1)⟩,⟨Z610,Z3668,Z610,Z610⟩,⟨(R Z1382 u31 31),Z5035,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2084,Z5830,Z2084,Z2084⟩⟩,⟨⟨Z158,Z2889,(R Z7315 u16 16),Z158⟩,⟨(R u113 (R u65 Z876 65) 113),Z3842,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,(R Z5171 u78 78),Z1604,Z1604⟩,⟨(R u43 Z2243 43),(R Z6233 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z285,(R u128 Z3239 128),Z7424,Z285⟩,⟨Z1036,(R (R Z4579 u60 60) u124 124),Z1036,Z1036⟩,⟨Z1807,Z5393,Z1807,Z1807⟩,⟨(R Z2457 u16 16),Z6752,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z398,Z3462,(R Z7660 u31 31),Z398⟩,⟨(R u23 Z1205 23),Z4808,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1982,(R (R Z5702 u60 60) u124 124),Z1982,Z1982⟩,⟨(R u113 Z2613 113),Z6896,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u23 Z2803 23),Z7164,(R u65 Z30 65)⟩,⟨(R u109 Z660 109),Z3696,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1411,(R Z5062 u78 78),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5855,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z179,(R u43 Z3011 43),(R (R Z7335 u16 16) u31 31),Z179⟩,⟨(R u23 Z954 23),Z3880,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z5205 u60 60) u124 124),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u45 Z2305 45),(R Z6288 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u23 Z314 23),(R u128 (R Z3311 u124 124) 128),Z7476,(R u23 Z314 23)⟩,⟨Z1093,(R (R Z4681 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1863,Z5456,Z1863,Z1863⟩,⟨(R u49 Z2502 49),Z6779,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z460,Z3525,(R Z7803 u31 31),Z460⟩,⟨Z1239,(R (R Z4880 u60 60) u124 124),Z1239,Z1239⟩,⟨Z2020,Z5742,Z2020,Z2020⟩,⟨Z2664,(R Z6929 u16 16),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2837 u87 87),Z7215,(R u65 Z63 65)⟩,⟨Z752,Z3738,Z752,Z752⟩,⟨(R u90 Z1451 90),(R Z5095 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2203,Z5887,Z2203,Z2203⟩⟩,⟨⟨(R u1 Z200 1),(R u45 Z3119 45),(R Z7359 u16 16),(R u1 Z200 1)⟩,⟨Z996,Z4114,Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5271,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2325 109),(R Z6461 u31 31),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z353,Z3328,Z7526,Z353⟩,⟨(R u94 Z1123 94),(R (R Z4723 u60 60) u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1887,Z5492,Z1887,Z1887⟩,⟨(R u113 Z2521 113),Z6819,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3575,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1275 u26 26),(R Z4920 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2051,Z5766,Z2051,Z2051⟩,⟨(R u113 Z2708 113),Z6972,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z2868 128),(R Z7296 u16 16),(R u65 Z115 65)⟩,⟨Z820,Z3793,Z820,Z820⟩,⟨(R u94 Z1496 94),(R Z5148 u78 78),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2226 107),(R Z6072 u31 31),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z255,(R (R Z3180 u30 30) u64 64),(R Z7390 u16 16),Z255⟩,⟨Z1017,(R (R Z4358 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1773,Z5301,Z1773,Z1773⟩,⟨(R u109 Z2357 109),Z6630,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z381,Z3415,Z7593,Z381⟩,⟨(R u23 Z1151 23),(R Z4760 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1953,Z5664,Z1953,Z1953⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3618,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5007,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2067,(R (R Z5786 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2749,Z7041,Z2749,Z2749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2783,Z7092,(R u1 Z18 1)⟩,⟨Z615,Z3675,Z615,Z615⟩,⟨Z1388,Z5041,Z1388,Z1388⟩,⟨Z2088,(R (R Z5836 u60 60) u124 124),Z2088,Z2088⟩⟩,⟨⟨Z162,Z2952,(R Z7320 u16 16),Z162⟩,⟨(R Z905 u26 26),Z3849,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1611,(R Z5179 u78 78),Z1611,Z1611⟩,⟨(R u43 Z2249 43),(R Z6238 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z294 u78 78),(R u128 Z3246 128),Z7429,(R Z294 u78 78)⟩,⟨Z1040,Z4586,Z1040,Z1040⟩,⟨(R u107 Z1827 107),(R (R Z5409 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u128 Z2475 128),(R Z6765 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z402,Z3467,(R Z7664 u31 31),Z402⟩,⟨(R u23 Z1209 23),Z4812,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1988,(R (R Z5714 u60 60) u124 124),Z1988,Z1988⟩,⟨Z2628,(R Z6909 u31 31),Z2628,Z2628⟩⟩⟩,⟨⟨⟨Z35,(R u23 Z2807 23),(R Z7175 u16 16),Z35⟩,⟨Z676,Z3712,Z676,Z676⟩,⟨Z1419,(R Z5069 u78 78),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5859,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z184,(R u43 Z3019 43),(R Z7339 u16 16),Z184⟩,⟨(R Z983 u87 87),Z3884,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u94 Z1653 94),Z5220,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 Z2311 45),(R Z6318 u31 31),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z330,(R u128 (R Z3315 u124 124) 128),Z7489,Z330⟩,⟨Z1098,Z4686,Z1098,Z1098⟩,⟨Z1873,Z5463,Z1873,Z1873⟩,⟨(R u113 Z2508 113),Z6787,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z472,Z3533,(R Z7813 u31 31),Z472⟩,⟨Z1244,(R (R Z4891 u60 60) u124 124),Z1244,Z1244⟩,⟨Z2029,(R (R Z5747 u60 60) u124 124),Z2029,Z2029⟩,⟨(R Z2675 u124 124),Z6936,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2841,Z7234,(R u65 Z67 65)⟩,⟨Z764,Z3758,Z764,Z764⟩,⟨Z1466,(R Z5101 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2210 43),(R Z6000 u31 31),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z3134 109),(R (R Z7373 u16 16) u31 31),(R u65 Z221 65)⟩,⟨Z1000,(R (R (R Z4180 u60 60) u78 78) u124 124),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5276,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2329,Z6474,Z2329,Z2329⟩⟩,⟨⟨Z359,Z3357,Z7546,Z359⟩,⟨Z1127,(R (R Z4727 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u45 Z1892 45),Z5498,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3586,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1283 90),Z4935,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2055,(R (R Z5771 u60 60) u124 124),Z2055,Z2055⟩,⟨(R u113 Z2718 113),Z6997,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z2874 128),(R Z7301 u16 16),(R u65 Z125 65)⟩,⟨(R Z824 u78 78),Z3800,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1503,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2230 107),Z6085,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z262,(R u128 (R u94 Z3188 94) 128),Z7399,Z262⟩,⟨Z1021,(R (R Z4501 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1778,Z5308,Z1778,Z1778⟩,⟨(R u109 Z2363 109),(R Z6715 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z385,Z3432,Z7618,Z385⟩,⟨(R u23 Z1158 23),(R Z4767 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1962,(R (R Z5677 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z565,Z3633,Z565,Z565⟩,⟨(R u94 (R u90 Z1350 90) 94),Z5012,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2072,Z5796,Z2072,Z2072⟩,⟨Z2755,(R Z7056 u16 16),Z2755,Z2755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2787,Z7104,(R u65 Z22 65)⟩,⟨(R u45 Z622 45),Z3682,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1397,Z5046,Z1397,Z1397⟩,⟨Z2092,Z5842,Z2092,Z2092⟩⟩,⟨⟨Z166,(R Z2971 u26 26),(R Z7325 u16 16),Z166⟩,⟨(R u90 Z920 90),Z3868,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1620 u87 87),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u107 Z2272 107),(R Z6246 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z298 u78 78),(R u128 Z3294 128),Z7449,(R Z298 u78 78)⟩,⟨(R u23 Z1045 23),(R (R Z4612 u60 60) u124 124),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1849,(R (R Z5415 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u128 Z2481 128),(R Z6769 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z406,Z3493,Z7682,Z406⟩,⟨Z1214,Z4859,Z1214,Z1214⟩,⟨Z1992,(R (R Z5722 u60 60) u124 124),Z1992,Z1992⟩,⟨(R Z2649 u60 60),(R Z6920 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2818,(R (R Z7180 u16 16) u31 31),(R u1 Z39 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z3718,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5078 u78 78),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2171,(R (R Z5863 u60 60) u124 124),Z2171,Z2171⟩⟩,⟨⟨Z188,(R u107 Z3044 107),(R Z7346 u16 16),Z188⟩,⟨(R Z988 u87 87),(R (R Z4037 u60 60) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u128 Z1660 128),Z5257,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2315 109),Z6338,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z341,Z3319,(R Z7504 u31 31),Z341⟩,⟨Z1105,(R (R Z4699 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1878,Z5482,Z1878,Z1878⟩,⟨(R u113 Z2512 113),Z6794,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3543,Z7834,(R Z483 u26 26)⟩,⟨(R Z1249 u87 87),Z4899,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2041,(R (R Z5751 u60 60) u124 124),Z2041,Z2041⟩,⟨(R Z2679 u124 124),(R Z6951 u31 31),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2847,(R Z7268 u31 31),(R u65 Z71 65)⟩,⟨Z775,Z3762,Z775,Z775⟩,⟨(R (R Z1488 u30 30) u31 31),(R (R (R Z5135 u60 60) u78 78) u124 124),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u43 Z2216 43),Z6008,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z3145 109),(R Z7379 u16 16),(R u65 Z231 65)⟩,⟨Z1004,(R (R Z4243 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1754,Z5288,Z1754,Z1754⟩,⟨(R u45 Z2333 45),(R Z6540 u31 31),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z369,Z3380,Z7557,Z369⟩,⟨Z1133,Z4747,Z1133,Z1133⟩,⟨(R u109 Z1925 109),Z5504,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2529 49),Z6834,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3594,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1306,Z4955,Z1306,Z1306⟩,⟨Z2059,Z5775,Z2059,Z2059⟩,⟨(R u113 Z2726 113),Z7016,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2878,(R Z7305 u16 16),(R u65 Z130 65)⟩,⟨(R Z829 u78 78),Z3817,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u94 (R u90 Z1550 90) 94),(R Z5161 u78 78),(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,⟨(R u107 Z2235 107),Z6112,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z268,(R u128 (R u94 Z3200 94) 128),Z7408,Z268⟩,⟨Z1026,Z4510,Z1026,Z1026⟩,⟨Z1782,(R (R Z5360 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z389,Z3439,Z7627,Z389⟩,⟨(R u23 Z1167 23),Z4782,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1967,Z5687,Z1967,Z1967⟩,⟨(R u49 Z2576 49),Z6874,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3641,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1357 90),Z5019,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2076,(R (R Z5808 u60 60) u124 124),Z2076,Z2076⟩,⟨Z2764,(R Z7064 u16 16),Z2764,Z2764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u23 Z2796 23),Z7155,(R u65 Z26 65)⟩,⟨(R u45 Z634 45),Z3688,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1407,Z5052,Z1407,Z1407⟩,⟨Z2096,(R (R Z5850 u60 60) u124 124),Z2096,Z2096⟩⟩,⟨⟨Z175,(R u90 Z2991 90),(R Z7329 u16 16),Z175⟩,⟨Z932,Z3876,Z932,Z932⟩,⟨(R Z1624 u87 87),(R Z5189 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2294 u124 124),(R Z6278 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z307,(R u128 Z3304 128),(R Z7464 u31 31),Z307⟩,⟨Z1077,(R (R Z4639 u60 60) u124 124),Z1077,Z1077⟩,⟨Z1858,Z5450,Z1858,Z1858⟩,⟨(R u49 Z2492 49),(R Z6774 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3500,Z7755,(R u65 Z434 65)⟩,⟨Z1218,(R (R Z4865 u60 60) u124 124),Z1218,Z1218⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨(R Z2653 u60 60),(R Z6925 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2830,(R Z7184 u16 16),(R u1 Z43 1)⟩,⟨(R Z746 u16 16),Z3724,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u90 Z1441 90),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2177,(R (R Z5869 u60 60) u124 124),Z2177,Z2177⟩⟩,⟨⟨Z192,(R u45 Z3108 45),(R Z7355 u16 16),Z192⟩,⟨Z992,(R (R Z4109 u60 60) u124 124),Z992,Z992⟩,⟨(R u128 (R u94 Z1666 94) 128),Z5266,(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3324,Z7508,(R Z349 u87 87)⟩,⟨Z1114,(R (R Z4711 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1883,Z5487,Z1883,Z1883⟩,⟨(R u113 Z2516 113),Z6803,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3560,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1254,(R Z4915 u78 78),Z1254,Z1254⟩,⟨Z2047,(R (R Z5758 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u49 Z2687 49),Z6965,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2859,Z7284,(R u1 Z90 1)⟩,⟨Z810,Z3767,Z810,Z810⟩,⟨(R Z1492 u31 31),(R Z5143 u78 78),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u43 Z2222 43),Z6044,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3153,(R Z7385 u16 16),(R u65 Z239 65)⟩,⟨Z1008,Z4310,Z1008,Z1008⟩,⟨Z1769,(R (R Z5295 u60 60) u124 124),Z1769,Z1769⟩,⟨(R u45 Z2337 45),(R Z6612 u31 31),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3399,(R Z7570 u31 31),(R Z377 u16 16)⟩,⟨Z1140,(R Z4752 u78 78),Z1140,Z1140⟩,⟨Z1943,Z5508,Z1943,Z1943⟩,⟨(R u113 Z2549 113),(R Z6857 u31 31),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3614,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z4996,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z2063,(R (R Z5780 u60 60) u124 124),Z2063,Z2063⟩,⟨Z2742,Z7028,Z2742,Z2742⟩⟩⟩,⟨⟨⟨Z147,(R u128 Z2883 128),(R Z7310 u16 16),Z147⟩,⟨(R u49 (R u1 Z850 1) 49),Z3827,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 (R u90 Z1558 90) 94),(R Z5166 u78 78),(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u107 Z2239 107),Z6156,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z273,(R (R Z3235 u31 31) u64 64),Z7417,Z273⟩,⟨Z1031,(R (R Z4544 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u43 Z1793 43),Z5381,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6742,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z393,Z3455,(R Z7644 u31 31),Z393⟩,⟨Z1201,(R (R Z4796 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1975,(R (R Z5695 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2602 113),(R Z6885 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z593,Z3654,Z593,Z593⟩,⟨Z1364,Z5030,Z1364,Z1364⟩,⟨Z2080,(R (R Z5815 u60 60) u124 124),Z2080,Z2080⟩,⟨Z2774,Z7072,Z2774,Z2774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2780,Z7079,(R u1 Z4 1)⟩,⟨Z612,Z3670,Z612,Z612⟩,⟨(R Z1383 u31 31),Z5036,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2085,(R (R Z5832 u60 60) u124 124),Z2085,Z2085⟩⟩,⟨⟨Z159,(R u49 Z2902 49),(R Z7316 u16 16),Z159⟩,⟨Z883,Z3843,Z883,Z883⟩,⟨Z1605,(R Z5174 u78 78),Z1605,Z1605⟩,⟨(R u43 Z2244 43),(R Z6234 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z286,(R u128 Z3241 128),(R Z7426 u31 31),Z286⟩,⟨Z1037,(R (R Z4580 u60 60) u124 124),Z1037,Z1037⟩,⟨(R u107 Z1815 107),(R (R Z5394 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6758,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z399,Z3463,(R Z7661 u31 31),Z399⟩,⟨(R u23 Z1206 23),Z4809,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1985,(R (R Z5705 u60 60) u124 124),Z1985,Z1985⟩,⟨(R u113 Z2614 113),Z6897,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2804,Z7165,(R u65 Z31 65)⟩,⟨(R u109 Z663 109),Z3707,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,(R Z5064 u78 78),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5856,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z181,(R u43 Z3015 43),(R Z7336 u16 16),Z181⟩,⟨Z960,Z3881,Z960,Z960⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z5214,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u45 Z2307 45),Z6300,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u23 Z317 23),(R u128 (R Z3312 u124 124) 128),Z7479,(R u23 Z317 23)⟩,⟨(R Z1094 u87 87),(R (R Z4682 u60 60) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1866,Z5459,Z1866,Z1866⟩,⟨(R u49 Z2505 49),Z6781,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z463,Z3527,(R Z7804 u31 31),Z463⟩,⟨Z1240,Z4881,Z1240,Z1240⟩,⟨Z2021,Z5743,Z2021,Z2021⟩,⟨Z2667,(R Z6930 u16 16),Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2838 u87 87),(R Z7230 u31 31),(R u65 Z64 65)⟩,⟨Z753,Z3739,Z753,Z753⟩,⟨(R u90 Z1453 90),(R Z5096 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2204,Z5953,Z2204,Z2204⟩⟩,⟨⟨(R u1 Z206 1),(R u45 Z3121 45),(R Z7360 u16 16),(R u1 Z206 1)⟩,⟨Z997,(R (R (R Z4177 u60 60) u78 78) u124 124),Z997,Z997⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5273,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2326 109),(R Z6462 u31 31),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z354,Z3337,Z7528,Z354⟩,⟨Z1124,(R (R Z4724 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1888,Z5493,Z1888,Z1888⟩,⟨Z2522,(R Z6821 u31 31),Z2522,Z2522⟩⟩,⟨⟨(R Z507 u78 78),Z3581,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1278 u26 26),Z4927,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2052,Z5767,Z2052,Z2052⟩,⟨(R u113 Z2712 113),(R Z6974 u31 31),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2870,(R Z7297 u16 16),(R u65 Z116 65)⟩,⟨Z821,Z3794,Z821,Z821⟩,⟨(R u94 Z1497 94),(R Z5149 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2227 107),Z6073,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z256,(R (R Z3181 u30 30) u64 64),(R Z7392 u16 16),Z256⟩,⟨Z1018,(R (R Z4359 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1774,Z5302,Z1774,Z1774⟩,⟨(R u109 Z2358 109),Z6648,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z382,Z3417,(R Z7607 u31 31),Z382⟩,⟨(R u23 Z1152 23),(R Z4764 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1955,(R (R Z5669 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2554 113),Z6864,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3619,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1347 90),(R (R Z5009 u60 60) u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2068,(R (R Z5787 u60 60) u124 124),Z2068,Z2068⟩,⟨Z2750,(R Z7053 u16 16),Z2750,Z2750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2784,Z7101,(R u65 Z19 65)⟩,⟨Z616,Z3677,Z616,Z616⟩,⟨Z1391,Z5043,Z1391,Z1391⟩,⟨Z2089,Z5837,Z2089,Z2089⟩⟩,⟨⟨Z163,Z2963,(R Z7321 u16 16),Z163⟩,⟨Z906,Z3854,Z906,Z906⟩,⟨Z1614,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1614,Z1614⟩,⟨(R u43 Z2251 43),(R Z6240 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3263,Z7430,(R Z295 u78 78)⟩,⟨Z1041,Z4592,Z1041,Z1041⟩,⟨(R u107 Z1828 107),(R (R Z5412 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u128 Z2477 128),(R Z6766 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z403,Z3488,(R Z7665 u31 31),Z403⟩,⟨(R u23 Z1210 23),(R (R Z4846 u60 60) u124 124),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1989,Z5715,Z1989,Z1989⟩,⟨Z2634,(R Z6917 u16 16),Z2634,Z2634⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2808,(R Z7176 u16 16),(R u1 Z36 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z3713,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1421,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5860 u60 60) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z185,(R u107 Z3037 107),(R Z7340 u16 16),Z185⟩,⟨(R Z984 u87 87),Z3885,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u94 Z1654 94),Z5221,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 Z2312 45),(R Z6320 u31 31),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z331,(R u128 (R Z3316 u124 124) 128),Z7494,Z331⟩,⟨Z1099,Z4688,Z1099,Z1099⟩,⟨Z1875,(R (R Z5470 u60 60) u124 124),Z1875,Z1875⟩,⟨(R u113 Z2509 113),Z6788,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z474,Z3534,Z7819,Z474⟩,⟨Z1246,Z4892,Z1246,Z1246⟩,⟨Z2032,Z5748,Z2032,Z2032⟩,⟨(R Z2676 u124 124),(R Z6938 u31 31),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2843,(R Z7249 u31 31),(R u65 Z68 65)⟩,⟨Z772,Z3759,Z772,Z772⟩,⟨Z1483,(R Z5129 u78 78),Z1483,Z1483⟩,⟨(R u43 Z2212 43),Z6005,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z3137 109),(R (R Z7374 u16 16) u31 31),(R u65 Z225 65)⟩,⟨Z1001,Z4239,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5282 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2330 45),Z6480,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z360,Z3359,Z7547,Z360⟩,⟨(R u94 Z1129 94),(R (R Z4728 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1913,Z5499,Z1913,Z1913⟩,⟨(R u49 Z2526 49),Z6825,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3587,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1284 90),Z4941,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2056,Z5772,Z2056,Z2056⟩,⟨(R u113 Z2719 113),(R Z7011 u31 31),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z2875 128),(R Z7302 u16 16),(R u65 Z126 65)⟩,⟨(R Z826 u78 78),Z3810,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1505,(R Z5155 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2232 107),Z6088,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z263,(R u94 Z3193 94),Z7401,Z263⟩,⟨Z1022,(R (R Z4502 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1779,(R (R Z5310 u60 60) u124 124),Z1779,Z1779⟩,⟨(R Z2381 u78 78),(R Z6723 u31 31),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z386,Z3433,Z7620,Z386⟩,⟨(R u23 Z1160 23),Z4769,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1964,Z5678,Z1964,Z1964⟩,⟨(R u113 Z2558 113),Z6870,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z579,Z3635,Z579,Z579⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5015,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2073,Z5802,Z2073,Z2073⟩,⟨Z2756,(R (R Z7060 u16 16) u31 31),Z2756,Z2756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2793,Z7115,(R u65 Z23 65)⟩,⟨(R u45 Z625 45),Z3683,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1398,(R (R Z5048 u60 60) u124 124),Z1398,Z1398⟩,⟨Z2093,(R (R Z5844 u60 60) u124 124),Z2093,Z2093⟩⟩,⟨⟨Z167,(R (R Z2972 u26 26) u60 60),(R Z7326 u16 16),Z167⟩,⟨(R u90 Z923 90),Z3873,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1621,(R Z5185 u78 78),Z1621,Z1621⟩,⟨(R u107 Z2273 107),(R Z6248 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z299 u78 78),(R u128 Z3298 128),Z7450,(R Z299 u78 78)⟩,⟨(R u23 Z1056 23),Z4624,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1850,(R (R Z5416 u60 60) u124 124),Z1850,Z1850⟩,⟨Z2483,(R (R Z6771 u16 16) u31 31),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z414 1),Z3495,Z7724,(R u1 Z414 1)⟩,⟨Z1215,Z4860,Z1215,Z1215⟩,⟨Z1993,(R (R Z5729 u60 60) u124 124),Z1993,Z1993⟩,⟨(R Z2650 u60 60),(R Z6921 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2819,(R Z7181 u16 16),(R u1 Z40 1)⟩,⟨(R Z696 u30 30),Z3719,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5079 u78 78),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2174,Z5864,Z2174,Z2174⟩⟩,⟨⟨Z189,(R u107 Z3045 107),(R Z7347 u16 16),Z189⟩,⟨Z989,(R (R Z4038 u60 60) u124 124),Z989,Z989⟩,⟨(R u94 Z1662 94),Z5258,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 Z2316 109),Z6354,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z344,Z3320,Z7505,Z344⟩,⟨Z1107,(R (R Z4700 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1879,Z5484,Z1879,Z1879⟩,⟨(R u113 Z2513 113),Z6796,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3553,Z7837,(R Z484 u26 26)⟩,⟨(R Z1251 u87 87),(R (R Z4901 u60 60) u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2043,Z5753,Z2043,Z2043⟩,⟨(R Z2680 u124 124),Z6959,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z2852,Z7272,Z87⟩,⟨Z776,Z3763,Z776,Z776⟩,⟨(R (R Z1489 u30 30) u31 31),(R Z5136 u78 78),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u43 Z2217 43),Z6032,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z3147 109),(R Z7381 u16 16),(R u65 Z232 65)⟩,⟨Z1005,(R (R Z4244 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1755,(R (R Z5289 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u45 Z2334 45),(R Z6605 u31 31),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3392,Z7558,(R Z374 u16 16)⟩,⟨(R u94 Z1135 94),(R (R Z4748 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u109 Z1930 109),Z5505,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3595,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z4963 u60 60) u124 124),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2060,(R (R Z5776 u60 60) u124 124),Z2060,Z2060⟩,⟨Z2731,Z7018,Z2731,Z2731⟩⟩⟩,⟨⟨⟨Z139,Z2879,(R Z7307 u16 16),Z139⟩,⟨(R u49 (R u1 Z840 1) 49),Z3818,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u94 (R u90 Z1552 90) 94),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,⟨(R u107 Z2236 107),Z6120,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z270,(R u94 Z3204 94),Z7411,Z270⟩,⟨Z1027,(R (R Z4541 u60 60) u124 124),Z1027,Z1027⟩,⟨Z1784,(R (R Z5370 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6733,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z390,Z3451,Z7633,Z390⟩,⟨(R (R u23 Z1169 23) u31 31),Z4789,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨Z1968,Z5688,Z1968,Z1968⟩,⟨(R u49 Z2579 49),Z6875,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z589,Z3649,Z589,Z589⟩,⟨Z1360,Z5021,Z1360,Z1360⟩,⟨Z2077,(R (R Z5811 u60 60) u124 124),Z2077,Z2077⟩,⟨Z2770,(R Z7065 u16 16),Z2770,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u23 Z2797 23),Z7158,(R u65 Z27 65)⟩,⟨(R u45 Z638 45),Z3690,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1408,(R (R Z5054 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2098,(R (R Z5851 u60 60) u124 124),Z2098,Z2098⟩⟩,⟨⟨Z176,(R u90 Z2992 90),(R Z7330 u16 16),Z176⟩,⟨Z936,Z3877,Z936,Z936⟩,⟨Z1625,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1625,Z1625⟩,⟨(R u45 Z2299 45),(R Z6280 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u23 Z308 23),(R u128 Z3305 128),(R Z7465 u31 31),(R u23 Z308 23)⟩,⟨(R Z1089 u87 87),(R (R Z4640 u60 60) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1859,(R (R Z5451 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2495 49),(R Z6775 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3510,Z7756,(R u65 Z437 65)⟩,⟨Z1219,Z4867,Z1219,Z1219⟩,⟨Z2006,Z5739,Z2006,Z2006⟩,⟨(R Z2654 u60 60),(R Z6926 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2834,(R Z7185 u16 16),(R u1 Z44 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z3733,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u90 Z1442 90),(R Z5090 u78 78),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2178,(R (R Z5870 u60 60) u124 124),Z2178,Z2178⟩⟩,⟨⟨Z193,(R u45 Z3111 45),(R Z7356 u16 16),Z193⟩,⟨Z993,(R (R Z4110 u60 60) u124 124),Z993,Z993⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5268,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 Z2322 109),Z6391,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3325,Z7510,(R Z350 u87 87)⟩,⟨(R Z1116 u30 30),(R (R Z4712 u60 60) u124 124),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1884,Z5488,Z1884,Z1884⟩,⟨(R u113 Z2517 113),(R Z6810 u31 31),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3561,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1266,(R Z4917 u78 78),Z1266,Z1266⟩,⟨Z2048,Z5760,Z2048,Z2048⟩,⟨(R u49 Z2688 49),Z6966,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2864 u64 64),(R Z7293 u16 16),(R u1 Z91 1)⟩,⟨Z811,Z3769,Z811,Z811⟩,⟨(R u94 Z1493 94),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2223 43),Z6052,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z244,Z3158,(R Z7386 u16 16),Z244⟩,⟨Z1009,Z4346,Z1009,Z1009⟩,⟨Z1770,Z5298,Z1770,Z1770⟩,⟨(R u45 Z2338 45),(R Z6616 u31 31),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3401,Z7574,(R Z378 u16 16)⟩,⟨(R u94 Z1141 94),(R Z4753 u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1944,Z5657,Z1944,Z1944⟩,⟨(R u113 Z2550 113),(R Z6858 u31 31),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3615,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1342 90),(R (R Z4999 u60 60) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2064,(R (R Z5783 u60 60) u124 124),Z2064,Z2064⟩,⟨Z2743,Z7031,Z2743,Z2743⟩⟩⟩,⟨⟨⟨Z148,(R u128 Z2884 128),(R (R Z7312 u16 16) u31 31),Z148⟩,⟨(R u113 (R u65 Z866 65) 113),Z3829,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 (R u90 Z1563 90) 94),(R Z5168 u78 78),(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,⟨(R u107 Z2240 107),(R Z6170 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z276,(R (R Z3236 u31 31) u64 64),Z7418,Z276⟩,⟨Z1032,Z4575,Z1032,Z1032⟩,⟨(R u43 Z1801 43),Z5382,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6743,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z395,Z3456,Z7646,Z395⟩,⟨(R u23 Z1202 23),Z4798,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1976,Z5696,Z1976,Z1976⟩,⟨(R u113 Z2603 113),Z6886,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z605,Z3658,Z605,Z605⟩,⟨Z1374,Z5032,Z1374,Z1374⟩,⟨Z2081,(R (R Z5820 u60 60) u124 124),Z2081,Z2081⟩,⟨Z2775,(R Z7074 u31 31),Z2775,Z2775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2781,Z7083,(R u1 Z5 1)⟩,⟨Z613,Z3671,Z613,Z613⟩,⟨Z1384,(R (R Z5039 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2086,Z5833,Z2086,Z2086⟩⟩,⟨⟨Z160,Z2942,(R Z7317 u16 16),Z160⟩,⟨Z895,Z3847,Z895,Z895⟩,⟨Z1608,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1608,Z1608⟩,⟨(R u43 Z2246 43),(R Z6235 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z289,(R u128 Z3242 128),Z7427,Z289⟩,⟨Z1038,Z4582,Z1038,Z1038⟩,⟨(R u107 Z1818 107),Z5399,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6759,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z400,Z3464,(R Z7662 u31 31),Z400⟩,⟨(R u23 Z1207 23),(R (R Z4810 u60 60) u124 124),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1986,(R (R Z5706 u60 60) u124 124),Z1986,Z1986⟩,⟨(R u113 Z2616 113),Z6898,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u23 Z2805 23),(R Z7173 u16 16),(R u65 Z32 65)⟩,⟨(R u109 Z664 109),Z3708,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1413,(R Z5065 u78 78),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5857 u60 60) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z182,(R u43 Z3016 43),(R Z7337 u16 16),Z182⟩,⟨Z970,Z3882,Z970,Z970⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5218,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2309 45),Z6302,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u23 Z320 23),(R u128 (R Z3313 u124 124) 128),Z7480,(R u23 Z320 23)⟩,⟨Z1095,(R (R Z4683 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1867,Z5460,Z1867,Z1867⟩,⟨(R u113 Z2506 113),Z6783,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z466,Z3528,(R Z7805 u31 31),Z466⟩,⟨Z1242,Z4882,Z1242,Z1242⟩,⟨Z2022,(R (R Z5744 u60 60) u124 124),Z2022,Z2022⟩,⟨Z2670,Z6933,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2839 u87 87),Z7232,(R u65 Z65 65)⟩,⟨Z755,Z3741,Z755,Z755⟩,⟨Z1456,(R Z5098 u78 78),Z1456,Z1456⟩,⟨Z2205,Z5963,Z2205,Z2205⟩⟩,⟨⟨(R u1 Z207 1),(R u45 Z3124 45),(R (R Z7371 u16 16) u31 31),(R u1 Z207 1)⟩,⟨Z998,(R (R (R Z4178 u60 60) u78 78) u124 124),Z998,Z998⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2327 109),(R Z6463 u31 31),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z356,Z3339,(R Z7541 u31 31),Z356⟩,⟨Z1125,(R (R Z4725 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1889,Z5495,Z1889,Z1889⟩,⟨(R u49 Z2523 49),Z6822,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z512,Z3582,Z512,Z512⟩,⟨(R Z1279 u26 26),Z4931,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2053,Z5768,Z2053,Z2053⟩,⟨(R u113 Z2713 113),Z6976,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z2871 128),(R (R Z7299 u16 16) u31 31),(R u65 Z117 65)⟩,⟨Z822,Z3797,Z822,Z822⟩,⟨(R u94 Z1500 94),(R Z5151 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2228 107),Z6077,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z258,(R (R Z3182 u30 30) u64 64),(R Z7393 u16 16),Z258⟩,⟨Z1019,(R (R Z4360 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1775,(R (R Z5304 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u109 Z2360 109),Z6674,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z383,Z3418,(R Z7608 u31 31),Z383⟩,⟨(R u23 Z1154 23),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1956,Z5670,Z1956,Z1956⟩,⟨(R u113 Z2555 113),Z6865,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3620,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1348 90),Z5010,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2069,Z5792,Z2069,Z2069⟩,⟨Z2751,(R Z7054 u16 16),Z2751,Z2751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2785,Z7102,(R u65 Z20 65)⟩,⟨Z617,Z3679,Z617,Z617⟩,⟨Z1394,(R (R Z5044 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2090,Z5839,Z2090,Z2090⟩⟩,⟨⟨Z164,(R (R Z2968 u26 26) u60 60),(R Z7322 u16 16),Z164⟩,⟨(R Z907 u26 26),Z3861,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1617,(R Z5181 u78 78),Z1617,Z1617⟩,⟨(R u107 Z2269 107),(R Z6242 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z296,(R u128 Z3292 128),Z7447,Z296⟩,⟨Z1042,Z4596,Z1042,Z1042⟩,⟨Z1833,Z5413,Z1833,Z1833⟩,⟨(R u128 Z2478 128),(R Z6767 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z404,Z3489,Z7675,Z404⟩,⟨(R u23 Z1211 23),(R (R Z4856 u60 60) u124 124),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z1990,Z5716,Z1990,Z1990⟩,⟨Z2640,(R Z6918 u16 16),Z2640,Z2640⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2815,(R Z7177 u16 16),(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z3715,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,(R Z5071 u78 78),Z1430,Z1430⟩,⟨Z2155,(R (R Z5861 u60 60) u124 124),Z2155,Z2155⟩⟩,⟨⟨Z186,(R u107 Z3041 107),(R Z7341 u16 16),Z186⟩,⟨(R Z985 u87 87),Z3886,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5252,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 Z2313 109),Z6330,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z333,Z3317,Z7496,Z333⟩,⟨Z1101,(R (R Z4697 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1876,(R (R Z5478 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2510 113),Z6790,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z477,Z3536,Z7823,Z477⟩,⟨Z1247,(R (R Z4895 u60 60) u124 124),Z1247,Z1247⟩,⟨Z2035,Z5749,Z2035,Z2035⟩,⟨Z2677,Z6942,Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2844,Z7253,(R u65 Z69 65)⟩,⟨Z773,Z3760,Z773,Z773⟩,⟨Z1484,(R Z5130 u78 78),Z1484,Z1484⟩,⟨(R u43 Z2213 43),Z6006,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z3141 109),(R Z7377 u16 16),(R u65 Z226 65)⟩,⟨Z1002,(R (R Z4241 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1731,Z5283,Z1731,Z1731⟩,⟨(R u45 Z2331 45),(R Z6504 u31 31),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z365,Z3375,Z7549,Z365⟩,⟨Z1131,Z4732,Z1131,Z1131⟩,⟨(R u109 Z1918 109),(R (R Z5500 u60 60) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2527 49),Z6827,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3589,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1286 90),Z4943,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2057,Z5773,Z2057,Z2057⟩,⟨(R u113 Z2720 113),(R Z7012 u31 31),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2876,(R Z7303 u16 16),(R u65 Z127 65)⟩,⟨(R Z827 u78 78),Z3813,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1518,(R Z5157 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2233 107),(R Z6106 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z264,(R u128 (R u94 Z3197 94) 128),Z7405,Z264⟩,⟨Z1024,(R (R Z4503 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1780,(R (R Z5311 u60 60) u124 124),Z1780,Z1780⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6725,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z387,Z3434,Z7623,Z387⟩,⟨(R u23 Z1161 23),Z4774,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1965,(R (R Z5684 u60 60) u124 124),Z1965,Z1965⟩,⟨Z2574,Z6871,Z2574,Z2574⟩⟩,⟨⟨(R Z586 u16 16),Z3637,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5017,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨Z2074,Z5803,Z2074,Z2074⟩,⟨Z2757,(R Z7061 u16 16),Z2757,Z2757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u23 Z2794 23),(R Z7149 u31 31),(R u65 Z24 65)⟩,⟨(R u45 Z627 45),Z3684,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1403,Z5049,Z1403,Z1403⟩,⟨Z2094,(R (R Z5847 u60 60) u124 124),Z2094,Z2094⟩⟩,⟨⟨Z172,(R u90 Z2979 90),(R Z7327 u16 16),Z172⟩,⟨(R u90 Z924 90),Z3874,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1622 u87 87),(R (R (R Z5187 u60 60) u78 78) u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u107 Z2275 107),(R (R Z6264 u16 16) u31 31),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z300,(R u128 Z3299 128),(R Z7462 u31 31),Z300⟩,⟨(R u23 Z1057 23),(R (R Z4637 u60 60) u124 124),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1853,Z5446,Z1853,Z1853⟩,⟨(R u49 Z2490 49),(R Z6772 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3496,(R Z7744 u31 31),(R u1 Z423 1)⟩,⟨Z1216,Z4861,Z1216,Z1216⟩,⟨Z1994,Z5730,Z1994,Z1994⟩,⟨Z2651,(R Z6922 u16 16),Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2821,(R Z7182 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z3721,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z5080 u78 78),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨Z2175,(R (R Z5866 u60 60) u124 124),Z2175,Z2175⟩⟩,⟨⟨Z190,(R Z3047 u124 124),(R Z7348 u16 16),Z190⟩,⟨Z990,(R (R Z4039 u60 60) u124 124),Z990,Z990⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5262,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u109 Z2317 109),(R Z6371 u31 31),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3321,Z7506,(R Z347 u87 87)⟩,⟨Z1108,(R (R Z4709 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1880,(R (R Z5485 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u113 Z2514 113),Z6800,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3555,Z7843,(R u90 Z488 90)⟩,⟨(R Z1252 u87 87),(R (R Z4902 u60 60) u124 124),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2044,Z5755,Z2044,Z2044⟩,⟨Z2681,Z6961,Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z88,Z2853,Z7279,Z88⟩,⟨Z808,Z3764,Z808,Z808⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z5140 u78 78),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u43 Z2218 43),(R Z6037 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u65 Z233 65),(R u109 Z3150 109),(R Z7383 u16 16),(R u65 Z233 65)⟩,⟨Z1006,(R (R Z4302 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1756,Z5290,Z1756,Z1756⟩,⟨(R u45 Z2335 45),(R Z6607 u31 31),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3393,Z7561,(R Z375 u16 16)⟩,⟨(R u94 Z1136 94),Z4749,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u109 Z1931 109),(R (R Z5506 u60 60) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3596,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z4965,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2061,Z5777,Z2061,Z2061⟩,⟨Z2734,Z7023,Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z2880 128),(R Z7308 u16 16),Z141⟩,⟨(R u49 (R u1 Z846 1) 49),Z3823,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 Z1554 94),(R Z5163 u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2237 107),Z6124,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z271,Z3211,Z7413,Z271⟩,⟨Z1028,(R (R Z4542 u60 60) u124 124),Z1028,Z1028⟩,⟨(R u43 Z1789 43),Z5373,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6734,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z391,Z3452,(R Z7635 u31 31),Z391⟩,⟨(R (R u23 Z1170 23) u31 31),Z4790,(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨Z1969,(R (R Z5690 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u49 Z2587 49),Z6876,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3652,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1362,Z5023,Z1362,Z1362⟩,⟨Z2078,Z5812,Z2078,Z2078⟩,⟨Z2772,(R Z7066 u16 16),Z2772,Z2772⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2801,Z7160,(R u65 Z28 65)⟩,⟨(R u109 Z657 109),Z3691,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1409,(R (R Z5055 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2100,Z5853,Z2100,Z2100⟩⟩,⟨⟨Z177,(R Z2993 u124 124),(R Z7332 u16 16),Z177⟩,⟨(R u23 Z941 23),Z3878,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z5191 u60 60) u78 78) u124 124),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u45 Z2300 45),(R Z6282 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z309,(R u128 Z3306 128),Z7469,Z309⟩,⟨(R Z1090 u87 87),(R (R Z4662 u60 60) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1861,Z5452,Z1861,Z1861⟩,⟨(R u49 Z2496 49),(R Z6776 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z455,Z3517,Z7760,Z455⟩,⟨Z1220,(R (R Z4873 u60 60) u124 124),Z1220,Z1220⟩,⟨Z2017,(R (R Z5740 u60 60) u124 124),Z2017,Z2017⟩,⟨Z2660,(R Z6927 u16 16),Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2835 u87 87),(R Z7186 u16 16),(R u1 Z45 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z3735,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1445,(R Z5093 u78 78),Z1445,Z1445⟩,⟨Z2201,Z5871,Z2201,Z2201⟩⟩,⟨⟨Z194,(R u45 Z3113 45),(R Z7357 u16 16),Z194⟩,⟨Z994,(R (R Z4111 u60 60) u124 124),Z994,Z994⟩,⟨(R u128 Z1669 128),Z5269,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 Z2323 109),Z6404,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3326,(R Z7523 u31 31),(R Z351 u87 87)⟩,⟨(R Z1119 u30 30),(R (R Z4721 u60 60) u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1885,Z5490,Z1885,Z1885⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z500,Z3572,Z500,Z500⟩,⟨Z1267,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1267,Z1267⟩,⟨Z2049,Z5764,Z2049,Z2049⟩,⟨(R u49 Z2693 49),Z6967,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2865 u64 64),(R Z7294 u16 16),(R u1 Z92 1)⟩,⟨Z812,Z3773,Z812,Z812⟩,⟨(R u94 Z1494 94),(R Z5146 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2224 43),Z6056,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z247,Z3163,(R Z7388 u16 16),Z247⟩,⟨Z1010,Z4348,Z1010,Z1010⟩,⟨Z1771,Z5299,Z1771,Z1771⟩,⟨(R u45 Z2339 45),(R Z6620 u31 31),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3412,(R Z7589 u31 31),(R Z379 u16 16)⟩,⟨Z1144,(R Z4758 u78 78),Z1144,Z1144⟩,⟨Z1947,(R (R Z5660 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u113 Z2551 113),(R Z6859 u31 31),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3616,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z5000,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2065,Z5784,Z2065,Z2065⟩,⟨Z2745,Z7032,Z2745,Z2745⟩⟩⟩,⟨⟨⟨Z149,Z2885,(R Z7313 u16 16),Z149⟩,⟨(R u113 (R u65 Z872 65) 113),Z3830,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u107 Z2241 107),(R Z6172 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z277,(R Z3237 u31 31),Z7419,Z277⟩,⟨Z1033,(R (R Z4577 u60 60) u124 124),Z1033,Z1033⟩,⟨(R u43 Z1802 43),Z5386,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2435,Z6745,Z2435,Z2435⟩⟩,⟨⟨Z396,Z3458,Z7647,Z396⟩,⟨(R u23 Z1203 23),Z4801,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1979,Z5697,Z1979,Z1979⟩,⟨(R u113 Z2604 113),Z6888,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z608,Z3660,Z608,Z608⟩,⟨Z1375,(R (R Z5033 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2082,(R (R Z5825 u60 60) u124 124),Z2082,Z2082⟩,⟨Z2776,Z7076,Z2776,Z2776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2782,Z7090,(R u1 Z9 1)⟩,⟨Z614,Z3672,Z614,Z614⟩,⟨(R Z1385 u31 31),Z5040,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2087,(R (R Z5835 u60 60) u124 124),Z2087,Z2087⟩⟩,⟨⟨Z161,Z2946,(R Z7318 u16 16),Z161⟩,⟨(R Z904 u26 26),Z3848,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1610,(R Z5176 u78 78),Z1610,Z1610⟩,⟨(R u43 Z2247 43),(R Z6236 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z292,(R u128 Z3244 128),Z7428,Z292⟩,⟨Z1039,Z4584,Z1039,Z1039⟩,⟨(R u107 Z1819 107),(R (R Z5405 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6764 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z401,Z3465,(R Z7663 u31 31),Z401⟩,⟨(R u23 Z1208 23),Z4811,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1987,Z5709,Z1987,Z1987⟩,⟨(R u113 Z2617 113),(R Z6901 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u23 Z2806 23),(R Z7174 u16 16),(R u65 Z34 65)⟩,⟨(R Z665 u78 78),Z3710,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1418,(R Z5067 u78 78),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5858,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z183,(R u43 Z3018 43),(R Z7338 u16 16),Z183⟩,⟨Z971,Z3883,Z971,Z971⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5219 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2310 45),Z6304,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z328,(R u128 Z3314 128),Z7483,Z328⟩,⟨Z1096,(R (R Z4684 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1869,(R (R Z5461 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2507 113),(R Z6785 u31 31),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z470,Z3531,(R Z7808 u31 31),Z470⟩,⟨Z1243,(R (R Z4886 u60 60) u124 124),Z1243,Z1243⟩,⟨Z2028,Z5745,Z2028,Z2028⟩,⟨Z2673,Z6934,Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2840,Z7233,(R u65 Z66 65)⟩,⟨Z758,Z3756,Z758,Z758⟩,⟨(R Z1464 u124 124),(R (R (R Z5099 u60 60) u78 78) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2206,Z5982,Z2206,Z2206⟩⟩,⟨⟨(R u1 Z213 1),(R u45 Z3125 45),(R (R Z7372 u16 16) u31 31),(R u1 Z213 1)⟩,⟨Z999,(R (R (R Z4179 u60 60) u78 78) u124 124),Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5275,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2328 109),(R Z6464 u31 31),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z357,Z3351,(R Z7542 u31 31),Z357⟩,⟨(R u94 Z1126 94),(R (R Z4726 u60 60) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1890,(R (R Z5496 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3585,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1281 90),(R (R Z4934 u60 60) u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨(R u113 Z2714 113),Z6978,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2873,(R Z7300 u16 16),(R u65 Z118 65)⟩,⟨Z823,Z3799,Z823,Z823⟩,⟨(R u94 Z1501 94),(R Z5153 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2229 107),Z6082,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z261,(R (R Z3184 u30 30) u64 64),Z7398,Z261⟩,⟨Z1020,Z4366,Z1020,Z1020⟩,⟨Z1776,(R (R Z5307 u60 60) u124 124),Z1776,Z1776⟩,⟨(R u109 Z2361 109),Z6696,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z384,Z3420,Z7613,Z384⟩,⟨(R u23 Z1155 23),(R Z4766 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1959,Z5671,Z1959,Z1959⟩,⟨(R u113 Z2556 113),Z6866,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3632,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1349 90),Z5011,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2070,(R (R Z5793 u60 60) u124 124),Z2070,Z2070⟩,⟨Z2754,(R Z7055 u16 16),Z2754,Z2754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2786,Z7103,(R u65 Z21 65)⟩,⟨Z618,Z3680,Z618,Z618⟩,⟨Z1395,Z5045,Z1395,Z1395⟩,⟨Z2091,(R (R Z5840 u60 60) u124 124),Z2091,Z2091⟩⟩,⟨⟨Z165,(R (R Z2970 u26 26) u60 60),(R (R Z7324 u16 16) u31 31),Z165⟩,⟨(R Z908 u26 26),Z3866,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1619 u87 87),(R Z5182 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u107 Z2270 107),(R Z6244 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z297 u78 78),(R u128 Z3293 128),Z7448,(R Z297 u78 78)⟩,⟨(R u23 Z1044 23),(R (R Z4610 u60 60) u124 124),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1837,Z5414,Z1837,Z1837⟩,⟨(R u128 Z2480 128),(R Z6768 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z405,Z3491,Z7678,Z405⟩,⟨Z1212,Z4857,Z1212,Z1212⟩,⟨Z1991,Z5719,Z1991,Z1991⟩,⟨Z2647,(R Z6919 u16 16),Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2816,(R Z7178 u16 16),(R u1 Z38 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z3716,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1434 u26 26),(R Z5072 u78 78),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2170,Z5862,Z2170,Z2170⟩⟩,⟨⟨Z187,(R u107 Z3042 107),(R Z7343 u16 16),Z187⟩,⟨Z986,(R (R Z3962 u60 60) u124 124),Z986,Z986⟩,⟨Z1659,(R (R Z5255 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u109 Z2314 109),Z6336,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z335,Z3318,Z7502,Z335⟩,⟨Z1102,(R (R Z4698 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1877,Z5481,Z1877,Z1877⟩,⟨(R u113 Z2511 113),Z6793,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3540,Z7824,(R Z480 u26 26)⟩,⟨(R Z1248 u87 87),(R (R Z4898 u60 60) u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2038,(R (R Z5750 u60 60) u124 124),Z2038,Z2038⟩,⟨(R Z2678 u124 124),Z6943,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2846,(R Z7266 u31 31),(R u65 Z70 65)⟩,⟨Z774,Z3761,Z774,Z774⟩,⟨(R (R Z1487 u30 30) u31 31),(R Z5132 u78 78),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u43 Z2214 43),Z6007,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z3143 109),(R Z7378 u16 16),(R u65 Z227 65)⟩,⟨Z1003,(R (R Z4242 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1742,Z5284,Z1742,Z1742⟩,⟨(R u45 Z2332 45),(R Z6538 u31 31),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z366,Z3378,Z7552,Z366⟩,⟨(R u94 Z1132 94),Z4741,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u109 Z1924 109),(R (R Z5503 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2528 49),Z6833,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3591,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1287 90),(R (R Z4949 u60 60) u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2058,Z5774,Z2058,Z2058⟩,⟨(R u113 Z2725 113),(R Z7013 u31 31),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 Z2877 128),(R Z7304 u16 16),(R u65 Z128 65)⟩,⟨Z828,Z3816,Z828,Z828⟩,⟨(R u94 (R u90 Z1546 90) 94),(R Z5159 u78 78),(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,⟨(R u107 Z2234 107),Z6110,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z267,(R u128 (R u94 Z3199 94) 128),Z7406,Z267⟩,⟨Z1025,(R (R Z4504 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1781,(R (R Z5324 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6726,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z388,Z3436,Z7624,Z388⟩,⟨(R u23 Z1164 23),(R (R Z4781 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1966,Z5685,Z1966,Z1966⟩,⟨Z2575,Z6872,Z2575,Z2575⟩⟩,⟨⟨(R Z587 u16 16),Z3639,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1353 90),(R (R Z5018 u60 60) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2075,(R (R Z5804 u60 60) u124 124),Z2075,Z2075⟩,⟨Z2763,(R Z7062 u16 16),Z2763,Z2763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2795,Z7153,(R u65 Z25 65)⟩,⟨(R u45 Z628 45),Z3686,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1404,(R (R Z5051 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2095,Z5848,Z2095,Z2095⟩⟩,⟨⟨Z173,(R u90 Z2982 90),(R Z7328 u16 16),Z173⟩,⟨(R u90 Z927 90),Z3875,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1623 u87 87),(R Z5188 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u107 Z2277 107),(R Z6265 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z304,(R u128 Z3300 128),(R Z7463 u31 31),Z304⟩,⟨Z1067,(R (R Z4638 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1856,Z5448,Z1856,Z1856⟩,⟨(R u49 Z2491 49),(R Z6773 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z429,Z3498,Z7748,Z429⟩,⟨Z1217,Z4864,Z1217,Z1217⟩,⟨Z1995,(R (R Z5735 u60 60) u124 124),Z1995,Z1995⟩,⟨(R Z2652 u60 60),(R (R Z6924 u16 16) u31 31),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2827,(R Z7183 u16 16),(R u1 Z42 1)⟩,⟨Z724,Z3722,Z724,Z724⟩,⟨(R u90 Z1440 90),(R Z5082 u78 78),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2176,(R (R Z5867 u60 60) u124 124),Z2176,Z2176⟩⟩,⟨⟨Z191,Z3105,(R (R Z7354 u16 16) u31 31),Z191⟩,⟨Z991,(R (R Z4040 u60 60) u124 124),Z991,Z991⟩,⟨(R u94 Z1665 94),(R (R Z5265 u60 60) u124 124),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2319 109),(R Z6372 u31 31),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z348,Z3322,Z7507,Z348⟩,⟨Z1111,(R (R Z4710 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1882,Z5486,Z1882,Z1882⟩,⟨(R u113 Z2515 113),Z6801,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z489,Z3557,Z7846,Z489⟩,⟨Z1253,Z4903,Z1253,Z1253⟩,⟨Z2046,Z5757,Z2046,Z2046⟩,⟨(R u49 Z2682 49),(R Z6963 u31 31),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2856,Z7280,(R u1 Z89 1)⟩,⟨Z809,Z3765,Z809,Z809⟩,⟨(R Z1491 u30 30),(R Z5142 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2221 43),(R Z6040 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨(R u65 Z237 65),(R u109 Z3151 109),(R Z7384 u16 16),(R u65 Z237 65)⟩,⟨Z1007,(R (R Z4304 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1768,Z5291,Z1768,Z1768⟩,⟨(R u45 Z2336 45),(R Z6608 u31 31),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z376,Z3395,Z7568,Z376⟩,⟨(R u94 Z1138 94),(R Z4751 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1939,(R (R Z5507 u60 60) u124 124),Z1939,Z1939⟩,⟨(R u49 Z2532 49),Z6845,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3613,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 (R u90 Z1339 90) 94),Z4991,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2062,Z5778,Z2062,Z2062⟩,⟨Z2736,Z7024,Z2736,Z2736⟩⟩⟩,⟨⟨⟨Z146,(R u128 Z2881 128),(R Z7309 u16 16),Z146⟩,⟨(R u49 (R u1 Z849 1) 49),Z3826,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 (R u90 Z1556 90) 94),(R Z5164 u78 78),(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,⟨(R u107 Z2238 107),(R Z6140 u31 31),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z272,(R (R Z3234 u31 31) u64 64),(R Z7415 u31 31),Z272⟩,⟨Z1030,(R (R Z4543 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u43 Z1792 43),(R (R Z5379 u60 60) u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6740 u31 31),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z392,Z3454,Z7637,Z392⟩,⟨(R (R u23 Z1173 23) u31 31),Z4792,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z1972,Z5691,Z1972,Z1972⟩,⟨(R u49 Z2591 49),Z6878,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3653,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1363,(R (R Z5026 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2079,(R (R Z5814 u60 60) u124 124),Z2079,Z2079⟩,⟨Z2773,Z7068,Z2773,Z2773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u23 Z2802 23),Z7163,(R u65 Z29 65)⟩,⟨(R u109 Z659 109),Z3694,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1410,Z5056,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5854 u60 60) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z178,Z2999,(R Z7333 u16 16),Z178⟩,⟨(R u23 Z953 23),Z3879,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z5192 u78 78),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u45 Z2301 45),(R Z6286 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u23 Z310 23),(R u128 Z3310 128),Z7474,(R u23 Z310 23)⟩,⟨(R Z1091 u87 87),(R (R Z4664 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1862,Z5453,Z1862,Z1862⟩,⟨(R u49 Z2499 49),(R Z6777 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z459,Z3521,(R Z7799 u31 31),Z459⟩,⟨Z1221,Z4874,Z1221,Z1221⟩,⟨Z2018,Z5741,Z2018,Z2018⟩,⟨Z2661,(R Z6928 u16 16),Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2836 u87 87),Z7203,(R u65 Z62 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z3737,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1447,(R Z5094 u78 78),Z1447,Z1447⟩,⟨Z2202,(R (R Z5872 u60 60) u124 124),Z2202,Z2202⟩⟩,⟨⟨(R u1 Z195 1),(R u45 Z3115 45),(R Z7358 u16 16),(R u1 Z195 1)⟩,⟨Z995,(R (R Z4112 u60 60) u124 124),Z995,Z995⟩,⟨Z1678,Z5270,Z1678,Z1678⟩,⟨(R u109 Z2324 109),(R Z6420 u31 31),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3327,Z7525,(R Z352 u87 87)⟩,⟨Z1122,(R (R Z4722 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1886,(R (R Z5491 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2519 113),Z6813,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3574,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1270,(R Z4919 u78 78),Z1270,Z1270⟩,⟨Z2050,(R (R Z5765 u60 60) u124 124),Z2050,Z2050⟩,⟨(R u49 Z2694 49),Z6968,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2866 u64 64),(R Z7295 u16 16),(R u1 Z100 1)⟩,⟨Z813,Z3774,Z813,Z813⟩,⟨(R u94 Z1495 94),(R Z5147 u78 78),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2225 43),(R Z6070 u31 31),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z249,(R Z3179 u64 64),(R Z7389 u16 16),Z249⟩,⟨Z1016,(R (R Z4357 u60 60) u124 124),Z1016,Z1016⟩,⟨Z1772,(R (R Z5300 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u109 Z2356 109),(R Z6624 u31 31),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z380,Z3413,Z7592,Z380⟩,⟨(R u23 Z1149 23),(R Z4759 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1949,Z5663,Z1949,Z1949⟩,⟨(R u113 Z2552 113),(R Z6860 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3617,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5006,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z2066,Z5785,Z2066,Z2066⟩,⟨Z2748,(R Z7037 u16 16),Z2748,Z2748⟩⟩⟩,⟨⟨⟨Z152,(R u128 Z2886 128),(R Z7314 u16 16),Z152⟩,⟨(R u113 (R u65 Z875 65) 113),Z3831,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1601,(R Z5170 u78 78),Z1601,Z1601⟩,⟨Z2242,(R Z6204 u31 31),Z2242,Z2242⟩⟩,⟨⟨Z283,(R u128 Z3238 128),Z7420,Z283⟩,⟨Z1034,(R (R Z4578 u60 60) u124 124),Z1034,Z1034⟩,⟨(R u43 Z1804 43),(R (R Z5387 u60 60) u124 124),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2456 u64 64),(R Z6748 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z397,Z3460,Z7648,Z397⟩,⟨(R u23 Z1204 23),Z4802,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1981,(R (R Z5699 u60 60) u124 124),Z1981,Z1981⟩,⟨(R u113 Z2605 113),Z6895,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,⟨(R Z1381 u31 31),Z5034,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2083,(R (R Z5829 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2777,Z7077,Z2777,Z2777⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42640 ok42640)
