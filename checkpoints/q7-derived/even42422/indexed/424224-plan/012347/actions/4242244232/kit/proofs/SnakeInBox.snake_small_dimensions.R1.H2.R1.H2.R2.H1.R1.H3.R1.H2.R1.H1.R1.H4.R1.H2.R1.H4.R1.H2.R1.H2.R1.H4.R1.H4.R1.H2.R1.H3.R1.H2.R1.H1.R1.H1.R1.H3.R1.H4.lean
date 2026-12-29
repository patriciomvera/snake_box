import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33152 : Store4 := (node (node (node (node (node (node (lf 9733) (lf 212253) (lf 7330601346556948) (lf 9733)) (node (lf 5155429569463331854) (lf 14181219474490) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8470687283) (lf 58818588) (lf 8470687283) (lf 8470687283)) (node (lf 6237280849675981850) (lf 15420860439610) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 22722974343) (lf 211277) (lf 11429459545124) (lf 22722974343)) (node (lf 8104935117636742) (lf 12388846811152) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 30791799493) (lf 17481632092190) (lf 30791799493) (lf 30791799493)) (node (lf 27576901) (lf 15972884860936) (lf 27576901) (lf 27576901))) (node (node (lf 23529856651) (lf 25812606992) (lf 12254900151338) (lf 23529856651)) (node (lf 14641547789) (lf 17483239041040) (lf 14641547789) (lf 14641547789)) (node (lf 31863445189) (lf 15417367095340) (lf 31863445189) (lf 31863445189)) (node (lf 28613165) (lf 11425701448712) (lf 28613165) (lf 28613165))) (node (node (lf 24333593221) (lf 14182426123294) (lf 8390129521055848) (lf 24333593221)) (node (lf 12869137) (lf 34141712408) (lf 12869137) (lf 12869137)) (node (lf 15726848581) (lf 17483246905390) (lf 15726848581) (lf 15726848581)) (node (lf 17075373451444) (lf 8315212942824460) (lf 17075373451444) (lf 17075373451444)))) (node (node (node (lf 99987) (lf 200999) (lf 11429486808100) (lf 99987)) (node (lf 30249665169) (lf 58818723) (lf 30249665169) (lf 30249665169)) (node (lf 16929599868054) (lf 65126428) (lf 16929599868054) (lf 16929599868054)) (node (lf 24422989) (lf 30118346828) (lf 24422989) (lf 24422989))) (node (node (lf 7048439728771716) (lf 221525) (lf 7330466055086116) (lf 7048439728771716)) (node (lf 14107824677) (lf 6133919832889360) (lf 14107824677) (lf 14107824677)) (node (lf 8106588688450694) (lf 7470929203451944) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342693) (lf 31733923948) (lf 64342693) (lf 64342693))) (node (node (lf 10876100105) (lf 13423423281176) (lf 8315767530480688) (lf 10876100105)) (node (lf 45435533) (lf 6414433812757528) (lf 45435533) (lf 45435533)) (node (lf 8318658068973708) (lf 17479756706860) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34288291503) (lf 16236078460936) (lf 34288291503) (lf 34288291503))) (node (node (lf 40185479) (lf 14044990838828) (lf 40185479) (lf 40185479)) (node (lf 12186746441872) (lf 11840967949340) (lf 12186746441872) (lf 12186746441872)) (node (lf 45651) (lf 30115194932) (lf 45651) (lf 45651)) (node (lf 17144231350488) (lf 16786373242892) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 39131781) (lf 201009) (lf 22858985514) (lf 39131781)) (node (lf 13569905189) (lf 14595960645708) (lf 13569905189) (lf 13569905189)) (node (lf 65894067) (lf 17065557121054) (lf 65894067) (lf 65894067)) (node (lf 30257029793) (lf 17482179975240) (lf 30257029793) (lf 30257029793))) (node (node (lf 7118946179815563) (lf 201065) (lf 16789594468388) (lf 7118946179815563)) (node (lf 12117354301576) (lf 17066627196944) (lf 12117354301576) (lf 12117354301576)) (node (lf 31325522569) (lf 17066901924904) (lf 31325522569) (lf 31325522569)) (node (lf 12673603213496360) (lf 15348110221354) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 28093784719) (lf 34142498840) (lf 8599304093605936) (lf 28093784719)) (node (lf 8468059687) (lf 13217264850968) (lf 8468059687) (lf 8468059687)) (node (lf 8389164117101710) (lf 15421662079020) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29139505) (lf 6202638773266444) (lf 29139505) (lf 29139505))) (node (node (lf 9857679021582344) (lf 14044991363118) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 32662973107) (lf 12804923349020) (lf 32662973107) (lf 32662973107)) (node (lf 126675) (lf 34150115380) (lf 126675) (lf 126675)) (node (lf 17557085609182) (lf 19075198990) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 43851399) (lf 197951) (lf 32791128120) (lf 43851399)) (node (lf 85543) (lf 65126467) (lf 85543) (lf 85543)) (node (lf 21861264550958) (lf 17066899303454) (lf 21861264550958) (lf 21861264550958)) (node (lf 124645) (lf 33344821324) (lf 124645) (lf 124645))) (node (node (lf 14041895736452) (lf 213919) (lf 14315952304166) (lf 14041895736452)) (node (lf 31590276779) (lf 33336401936) (lf 31590276779) (lf 31590276779)) (node (lf 54367883) (lf 33344802856) (lf 54367883) (lf 54367883)) (node (lf 29152811) (lf 5779876012365832) (lf 29152811) (lf 29152811))) (node (node (lf 4938833749578622995) (lf 28505319452) (lf 8601365946358834) (lf 4938833749578622995)) (node (lf 32124526247) (lf 7190139271932952) (lf 32124526247) (lf 32124526247)) (node (lf 30253883025) (lf 17067440370734) (lf 30253883025) (lf 30253883025)) (node (lf 65922739) (lf 5851894561392652) (lf 65922739) (lf 65922739))) (node (node (lf 41760395) (lf 33333265972) (lf 41760395) (lf 41760395)) (node (lf 15718443557) (lf 33333209116) (lf 15718443557) (lf 15718443557)) (node (lf 56994457) (lf 15421664700470) (lf 56994457) (lf 56994457)) (node (lf 208137) (lf 8596276678510612) (lf 208137) (lf 208137))))) (node (node (node (node (lf 71301) (lf 220445) (lf 14313536385044) (lf 71301)) (node (lf 15277240431758) (lf 30113613370) (lf 15277240431758) (lf 15277240431758)) (node (lf 8470160935) (lf 30117236764) (lf 8470160935) (lf 8470160935)) (node (lf 128733) (lf 17070933190714) (lf 128733) (lf 128733))) (node (node (lf 22722974341) (lf 218445) (lf 8385310030842916) (lf 22722974341)) (node (lf 7661178405) (lf 30102534160) (lf 7661178405) (lf 7661178405)) (node (lf 30791797381) (lf 7473264323501086) (lf 30791797381) (lf 30791797381)) (node (lf 28625445) (lf 15347297047564) (lf 28625445) (lf 28625445))) (node (node (lf 27829026447) (lf 14590444349456) (lf 16240641863722) (lf 27829026447)) (node (lf 23801976461) (lf 10878086297624) (lf 23801976461) (lf 23801976461)) (node (lf 31867642573) (lf 13218612276268) (lf 31867642573) (lf 31867642573)) (node (lf 31871060140) (lf 11700579357704) (lf 31871060140) (lf 31871060140))) (node (node (lf 12389946041476) (lf 30115970078) (lf 12389946041476) (lf 12389946041476)) (node (lf 12866065) (lf 17481630519320) (lf 12866065) (lf 12866065)) (node (lf 6128138514200037396) (lf 7190143030029364) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400551) (lf 12113433092108) (lf 65400551) (lf 65400551)))) (node (node (node (lf 9703941) (lf 211241) (lf 22053679140) (lf 9703941)) (node (lf 15418974878864) (lf 65110083) (lf 15418974878864) (lf 15418974878864)) (node (lf 7664855577) (lf 6415121812836382) (lf 7664855577) (lf 7664855577)) (node (lf 24418845) (lf 30118871118) (lf 24418845) (lf 24418845))) (node (node (lf 11279883) (lf 217431) (lf 12254093272100) (lf 11279883)) (node (lf 14105727497) (lf 7048713514014736) (lf 14105727497) (lf 14105727497)) (node (lf 14112033289) (lf 6345166727175208) (lf 14112033289) (lf 14112033289)) (node (lf 27577895) (lf 15348108648484) (lf 27577895) (lf 27577895))) (node (node (lf 9575649051678728) (lf 12803740038168) (lf 13492657614896) (lf 9575649051678728)) (node (lf 8315629705185420) (lf 15414409051160) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 6020685853485732878) (lf 15420051460140) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16455422287022) (lf 8387367857063944) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 41758343) (lf 14594746656812) (lf 41758343) (lf 41758343)) (node (lf 7933291059) (lf 30106205212) (lf 7933291059) (lf 7933291059)) (node (lf 42567) (lf 17481637859380) (lf 42567) (lf 42567)) (node (lf 63035) (lf 8319473550413836) (lf 63035) (lf 63035)))) (node (node (node (lf 51718789) (lf 205107) (lf 23664294960) (lf 51718789)) (node (lf 5263726380768838660) (lf 14596220692558) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50689717) (lf 7471065300229150) (lf 50689717) (lf 50689717)) (node (lf 15491736383648) (lf 15421669419080) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 6047408653) (lf 211313) (lf 8599302482993188) (lf 6047408653)) (node (lf 15966585309320) (lf 17066895633424) (lf 15966585309320) (lf 15966585309320)) (node (lf 7614145052117128) (lf 17479755658280) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481411273) (lf 29976719408) (lf 33481411273) (lf 33481411273))) (node (node (lf 28089588361) (lf 26217568284) (lf 8390122004863024) (lf 28089588361)) (node (lf 14914706987) (lf 17065555548184) (lf 14914706987) (lf 14914706987)) (node (lf 10892384785) (lf 34150111276) (lf 10892384785) (lf 10892384785)) (node (lf 55889) (lf 8313701114325004) (lf 55889) (lf 55889))) (node (node (lf 21649238665) (lf 30115978286) (lf 21649238665) (lf 21649238665)) (node (lf 8527424343074466) (lf 14591636559900) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 114327) (lf 14044590807094) (lf 114327) (lf 114327)) (node (lf 17557085609182) (lf 21513662484) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 70153) (lf 198981) (lf 32791128126) (lf 70153)) (node (lf 5299825134215644166) (lf 66699459) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 38467) (lf 15418168734750) (lf 38467) (lf 38467)) (node (lf 124647) (lf 17070938433614) (lf 124647) (lf 124647))) (node (node (lf 10611335695) (lf 221565) (lf 15965226040358) (lf 10611335695)) (node (lf 8245948021818506) (lf 15420044120080) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14649955909) (lf 6556273498151980) (lf 14649955909) (lf 14649955909)) (node (lf 65919723) (lf 8313150821636104) (lf 65919723) (lf 65919723))) (node (node (lf 47003283) (lf 66684444) (lf 16244131530808) (lf 47003283)) (node (lf 32123999887) (lf 17479214591000) (lf 32123999887) (lf 32123999887)) (node (lf 30253879953) (lf 33336417326) (lf 30253879953) (lf 30253879953)) (node (lf 30722613) (lf 11288799365132) (lf 30722613) (lf 30722613))) (node (node (lf 12803069781130) (lf 13425310200886) (lf 12803069781130) (lf 12803069781130)) (node (lf 10844765592773652) (lf 30112508956) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 65385161) (lf 34150116406) (lf 65385161) (lf 65385161)) (node (lf 213265) (lf 11702189970452) (lf 213265) (lf 213265))))) (node (node (node (node (lf 71303) (lf 217375) (lf 16237689076756) (lf 71303)) (node (lf 25946308249) (lf 26893960776) (lf 25946308249) (lf 25946308249)) (node (lf 5588619561984091158) (lf 33339512860) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108235) (lf 34156409914) (lf 108235) (lf 108235))) (node (node (lf 27017945737) (lf 215375) (lf 11704339026980) (lf 27017945737)) (node (lf 6587436553) (lf 6414432739015696) (lf 6587436553) (lf 6587436553)) (node (lf 8036632260609156) (lf 17070925850654) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 29967809550) (lf 62247653) (lf 62247653))) (node (node (lf 7259959083474570) (lf 33328799760) (lf 8319477576945706) (lf 7259959083474570)) (node (lf 31855040165) (lf 12802238986264) (lf 31855040165) (lf 31855040165)) (node (lf 29715958413) (lf 17066902973484) (lf 29715958413) (lf 29715958413)) (node (lf 31869474988) (lf 7330462296989704) (lf 31869474988) (lf 31869474988))) (node (node (lf 14592727393412) (lf 12804414010408) (lf 14592727393412) (lf 14592727393412)) (node (lf 23802501777) (lf 17070118968344) (lf 23802501777) (lf 23802501777)) (node (lf 32941386437) (lf 13219151246388) (lf 32941386437) (lf 32941386437)) (node (lf 66973415) (lf 8315625259687948) (lf 66973415) (lf 66973415)))) (node (node (node (lf 18094597) (lf 203051) (lf 16239850215460) (lf 18094597)) (node (lf 22051) (lf 66684608) (lf 22051) (lf 22051)) (node (lf 21448141328408) (lf 17477337108510) (lf 21448141328408) (lf 21448141328408)) (node (lf 58043085) (lf 33341669460) (lf 58043085) (lf 58043085))) (node (node (lf 40704651) (lf 217435) (lf 8175028430464036) (lf 40704651)) (node (lf 31317118629) (lf 17065553451024) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877872648) (lf 7471066642406440) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61198023) (lf 29973576740) (lf 61198023) (lf 61198023))) (node (node (lf 19499129481) (lf 14040690628632) (lf 16378886647856) (lf 19499129481)) (node (lf 6589011471) (lf 6133646028722200) (lf 6589011471) (lf 6589011471)) (node (lf 32132931215) (lf 7473128763594796) (lf 32132931215) (lf 32132931215)) (node (lf 56941) (lf 8599298724896776) (lf 56941) (lf 56941))) (node (node (lf 78361) (lf 12392902453294) (lf 78361) (lf 78361)) (node (lf 7933290003) (lf 11979749609500) (lf 7933290003) (lf 7933290003)) (node (lf 60951) (lf 17482174732340) (lf 60951) (lf 60951)) (node (lf 65922747) (lf 5851894829828110) (lf 65922747) (lf 65922747)))) (node (node (node (lf 10228231) (lf 213303) (lf 23932730418) (lf 10228231)) (node (lf 30783394469) (lf 33340098126) (lf 30783394469) (lf 30783394469)) (node (lf 50427060) (lf 6556683935967262) (lf 50427060) (lf 50427060)) (node (lf 54885) (lf 34150125640) (lf 54885) (lf 54885))) (node (node (lf 4830535838627795972) (lf 199029) (lf 12116922753062) (lf 4830535838627795972)) (node (lf 14376786475) (lf 7190413076100112) (lf 14376786475) (lf 14376786475)) (node (lf 8177645701662856) (lf 30115188776) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17073763371208) (lf 28366630962) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 23798817417) (lf 24470383644) (lf 16791473516594) (lf 23798817417)) (node (lf 14910508559) (lf 15416556543000) (lf 14910508559) (lf 14910508559)) (node (lf 21273161) (lf 15417367619630) (lf 21273161) (lf 21273161)) (node (lf 27566641) (lf 11703822603276) (lf 27566641) (lf 27566641))) (node (node (lf 14864921996436) (lf 12806024623156) (lf 14864921996436) (lf 14864921996436)) (node (lf 92725) (lf 25815440412) (lf 92725) (lf 92725)) (node (lf 8670640303869078) (lf 34141727798) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 201987) (lf 5992633124538388) (lf 201987) (lf 201987)))) (node (node (node (lf 5509489161) (lf 209221) (lf 16245755795536) (lf 5509489161)) (node (lf 31050257063) (lf 13214578389008) (lf 31050257063) (lf 31050257063)) (node (lf 100933) (lf 14044584515614) (lf 100933) (lf 100933)) (node (lf 120515) (lf 34156420174) (lf 120515) (lf 120515))) (node (node (lf 23526186635) (lf 13421542128656) (lf 8389845784776742) (lf 23526186635)) (node (lf 6588487181) (lf 15420580993040) (lf 6588487181) (lf 6588487181)) (node (lf 5984586550283113540) (lf 7259960945171500) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772939) (lf 8313700577454088) (lf 62772939) (lf 62772939))) (node (node (lf 7121154581) (lf 12391424747550) (lf 16799258171448) (lf 7121154581)) (node (lf 8385998717799566) (lf 17067434603544) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 15421267873936) (lf 17481636286510) (lf 15421267873936) (lf 15421267873936)) (node (lf 33484564149) (lf 8385169370662924) (lf 33484564149) (lf 33484564149))) (node (node (lf 19528687039500) (lf 14182432414774) (lf 19528687039500) (lf 19528687039500)) (node (lf 32930883237) (lf 14043757704220) (lf 32930883237) (lf 32930883237)) (node (lf 63069) (lf 30115198010) (lf 63069) (lf 63069)) (node (lf 210195) (lf 12114506833940) (lf 210195) (lf 210195))))) (node (node (node (node (lf 75403) (lf 199973) (lf 8389843368857620) (lf 75403)) (node (lf 30249665183) (lf 27699267150) (lf 30249665183) (lf 30249665183)) (node (lf 33199842983) (lf 34145344540) (lf 33199842983) (lf 33199842983)) (node (lf 104091) (lf 33338523720) (lf 104091) (lf 104091))) (node (node (lf 7047339141565572) (lf 212309) (lf 6274934884556836) (lf 7047339141565572)) (node (lf 14103629321) (lf 17475991256080) (lf 14103629321) (lf 14103629321)) (node (lf 54366919) (lf 34156395550) (lf 54366919) (lf 54366919)) (node (lf 64346853) (lf 29973626916) (lf 64346853) (lf 64346853))) (node (node (lf 2285640201) (lf 11222520970264) (lf 12255703884848) (lf 2285640201)) (node (lf 46488229) (lf 33325856792) (lf 46488229) (lf 46488229)) (node (lf 7754883078391948) (lf 7260785578898476) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34288293583) (lf 7330599735944200) (lf 34288293583) (lf 34288293583))) (node (node (lf 14430743) (lf 30115975208) (lf 14430743) (lf 14430743)) (node (lf 25950509737) (lf 17483241138200) (lf 25950509737) (lf 25950509737)) (node (lf 7755433910044820) (lf 7471892886746164) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484559065) (lf 8315762698642444) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 37032581) (lf 216365) (lf 22322117670) (lf 37032581)) (node (lf 87715) (lf 33338525256) (lf 87715) (lf 87715)) (node (lf 11056284949042202) (lf 7048715393062942) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 115423) (lf 66711744) (lf 115423) (lf 115423))) (node (node (lf 44899979) (lf 220075) (lf 22027989028) (lf 44899979)) (node (lf 23800924809) (lf 17065821887504) (lf 23800924809) (lf 23800924809)) (node (lf 31327621831) (lf 17066633488424) (lf 31327621831) (lf 31327621831)) (node (lf 64868007) (lf 16795915315236) (lf 64868007) (lf 64868007))) (node (node (lf 21647138441) (lf 14594741413912) (lf 8317004481071152) (lf 21647138441)) (node (lf 14911036967) (lf 6133920906631192) (lf 14911036967) (lf 14911036967)) (node (lf 8389164252632262) (lf 7473266202549292) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29151825) (lf 11015017211916) (lf 29151825) (lf 29151825))) (node (node (lf 9857674860046344) (lf 13425308103726) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5516420680164066322) (lf 30108831772) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 111303) (lf 15421664176180) (lf 111303) (lf 111303)) (node (lf 63085) (lf 8385169639098382) (lf 63085) (lf 63085)))) (node (node (node (lf 39654023) (lf 210235) (lf 41974840) (lf 39654023)) (node (lf 8034429471640226) (lf 33341670996) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8471211567) (lf 17478947727390) (lf 8471211567) (lf 8471211567)) (node (lf 58983) (lf 17482449460300) (lf 58983) (lf 58983))) (node (node (lf 27560059533) (lf 199555) (lf 12254361707558) (lf 27560059533)) (node (lf 5372024290913567754) (lf 13769702936592) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5948486421909898250) (lf 7473128226723880) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 17073762832552) (lf 58489912) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 6203464102779016) (lf 51216412) (lf 8389847395389490) (lf 6203464102779016)) (node (lf 23802500775) (lf 13218338596888) (lf 23802500775) (lf 23802500775)) (node (lf 30253883085) (lf 15417636056110) (lf 30253883085) (lf 30253883085)) (node (lf 64875251) (lf 14315162738700) (lf 64875251) (lf 64875251))) (node (node (lf 8141339) (lf 14182431890484) (lf 8141339) (lf 8141339)) (node (lf 7126927893) (lf 33331633180) (lf 7126927893) (lf 7126927893)) (node (lf 23368217) (lf 17482175256630) (lf 23368217) (lf 23368217)) (node (lf 222127) (lf 11289874679828) (lf 222127) (lf 222127)))) (node (node (node (lf 4757210232804084740) (lf 216393) (lf 16799269709932) (lf 4757210232804084740)) (node (lf 31052353159) (lf 17062869086224) (lf 31052353159) (lf 31052353159)) (node (lf 5840189336935760900) (lf 33336409118) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 100003) (lf 66711776) (lf 100003) (lf 100003))) (node (node (lf 27821153927) (lf 12391421077520) (lf 6908254392180778) (lf 27821153927)) (node (lf 14641550861) (lf 17070116871184) (lf 14641550861) (lf 14641550861)) (node (lf 5984586549879670796) (lf 13218343839788) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 121453) (lf 6274106492733448) (lf 121453) (lf 121453))) (node (node (lf 11422415381) (lf 25812614174) (lf 8390124689217604) (lf 11422415381)) (node (lf 90673) (lf 14182021897240) (lf 90673) (lf 90673)) (node (lf 108227) (lf 17070124735534) (lf 108227) (lf 108227)) (node (lf 32943483573) (lf 6274519346467852) (lf 32943483573) (lf 32943483573))) (node (node (lf 10069194215795726) (lf 33337207862) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 64318101) (lf 34140091420) (lf 64318101) (lf 64318101)) (node (lf 42523) (lf 17069322571834) (lf 42523) (lf 42523)) (node (lf 217369) (lf 8385995078131732) (lf 217369) (lf 217369)))))) (node (node (node (node (node (lf 5639) (lf 215325) (lf 8315763772384276) (lf 5639)) (node (lf 21650812559) (lf 14182433463354) (lf 21650812559) (lf 21650812559)) (node (lf 7664854567) (lf 65110044) (lf 7664854567) (lf 7664854567)) (node (lf 114397) (lf 17070127881274) (lf 114397) (lf 114397))) (node (node (lf 27017941639) (lf 212301) (lf 7329778860313636) (lf 27017941639)) (node (lf 8104935922943110) (lf 12801165244432) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 28641168005) (lf 7473126884546590) (lf 28641168005) (lf 28641168005)) (node (lf 27576869) (lf 15344344246284) (lf 27576869) (lf 27576869))) (node (node (lf 27824823947) (lf 26222862352) (lf 8315766725174314) (lf 27824823947)) (node (lf 10562739784406028) (lf 33344790544) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 27567950477) (lf 17066634537004) (lf 27567950477) (lf 27567950477)) (node (lf 31871310509) (lf 7329775102217224) (lf 31871310509) (lf 31871310509))) (node (node (lf 28628560517) (lf 14590448019486) (lf 8601235755161704) (lf 28628560517)) (node (lf 6588486161) (lf 7261744967225368) (lf 6588486161) (lf 6588486161)) (node (lf 12504566293) (lf 33344805934) (lf 12504566293) (lf 12504566293)) (node (lf 126583) (lf 8385581687526412) (lf 126583) (lf 126583)))) (node (node (node (lf 6836920372497540) (lf 202023) (lf 11704364717092) (lf 6836920372497540)) (node (lf 13215790084240) (lf 58820288) (lf 13215790084240) (lf 13215790084240)) (node (lf 33065618582) (lf 66699292) (lf 33065618582) (lf 33065618582)) (node (lf 47701) (lf 33339572300) (lf 47701) (lf 47701))) (node (node (lf 71179) (lf 210263) (lf 8174890991509540) (lf 71179)) (node (lf 14103628297) (lf 6345026066995216) (lf 14103628297) (lf 14103628297)) (node (lf 102985) (lf 15416292300840) (lf 102985) (lf 102985)) (node (lf 60132005) (lf 32791128159) (lf 60132005) (lf 60132005))) (node (node (lf 10884489743) (lf 13423691717656) (lf 8386136275182640) (lf 10884489743)) (node (lf 62216869) (lf 13215385795608) (lf 62216869) (lf 62216869)) (node (lf 14918915655) (lf 33336416300) (lf 14918915655) (lf 14918915655)) (node (lf 34288279215) (lf 14311925775368) (lf 34288279215) (lf 34288279215))) (node (node (lf 48050839) (lf 14179340426284) (lf 48050839) (lf 48050839)) (node (lf 13217941772432) (lf 12528165338140) (lf 13217941772432) (lf 13217941772432)) (node (lf 48729) (lf 33336420404) (lf 48729) (lf 48729)) (node (lf 33484820696) (lf 16236615334924) (lf 33484820696) (lf 33484820696)))) (node (node (node (lf 43326085) (lf 197939) (lf 22858988586) (lf 43326085)) (node (lf 5262036981152760836) (lf 30118348364) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 49108635) (lf 17477873981470) (lf 49108635) (lf 49108635)) (node (lf 30255981217) (lf 15420864109640) (lf 30255981217) (lf 30255981217))) (node (node (lf 72205) (lf 204137) (lf 16239836560420) (lf 72205)) (node (lf 15966585310372) (lf 17478944057360) (lf 15966585310372) (lf 15966585310372)) (node (lf 31329723081) (lf 17479218785320) (lf 31329723081) (lf 31329723081)) (node (lf 33481412297) (lf 29975149610) (lf 33481412297) (lf 33481412297))) (node (node (lf 28097979023) (lf 21918923804) (lf 8319478382252080) (lf 28097979023)) (node (lf 6319525391) (lf 7189452077160472) (lf 6319525391) (lf 6319525391)) (node (lf 107089) (lf 17070929520684) (lf 107089) (lf 107089)) (node (lf 55913) (lf 6273007517968396) (lf 55913) (lf 55913))) (node (node (lf 21649239701) (lf 14182430317614) (lf 21649239701) (lf 21649239701)) (node (lf 25146779283) (lf 13766999693340) (lf 25146779283) (lf 25146779283)) (node (lf 108183) (lf 34156406836) (lf 108183) (lf 108183)) (node (lf 34291182814) (lf 16236883767310) (lf 34291182814) (lf 34291182814)))) (node (node (node (lf 52240007) (lf 201023) (lf 27959271486) (lf 52240007)) (node (lf 7394316839) (lf 65126595) (lf 7394316839) (lf 7394316839)) (node (lf 50684577) (lf 17479216163870) (lf 50684577) (lf 50684577)) (node (lf 117443) (lf 34150127692) (lf 117443) (lf 117443))) (node (node (lf 14041896524420) (lf 215421) (lf 15965226037286) (lf 14041896524420)) (node (lf 6556273527833738) (lf 34141708304) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8247326714725514) (lf 34150109224) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32298539) (lf 6202088480577544) (lf 32298539) (lf 32298539))) (node (node (lf 39660179) (lf 58803740) (lf 31703727160) (lf 39660179)) (node (lf 32124526223) (lf 7471614250740760) (lf 32124526223) (lf 32124526223)) (node (lf 30253882057) (lf 14182027664430) (lf 30253882057) (lf 30253882057)) (node (lf 8813030826419378) (lf 5992632050796556) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 49102491) (lf 33337206836) (lf 49102491) (lf 49102491)) (node (lf 15718443541) (lf 34138515484) (lf 15718443541) (lf 15718443541)) (node (lf 59093705) (lf 17070932142134) (lf 59093705) (lf 59093705)) (node (lf 198925) (lf 6203876797598740) (lf 198925) (lf 198925))))) (node (node (node (node (lf 75397) (lf 210207) (lf 16237689073684) (lf 75397)) (node (lf 15277240429710) (lf 30115984442) (lf 15277240429710) (lf 15277240429710)) (node (lf 15986353703) (lf 33338462236) (lf 15986353703) (lf 15986353703)) (node (lf 113307) (lf 17483250051130) (lf 113307) (lf 113307))) (node (node (lf 27017941637) (lf 221517) (lf 6204153822991396) (lf 27017941637)) (node (lf 5513169417) (lf 33323759632) (lf 5513169417) (lf 5513169417)) (node (lf 8036632798268098) (lf 17070120541214) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722629) (lf 15346492262414) (lf 30722629) (lf 30722629))) (node (node (lf 6132957785691270) (lf 14594739316752) (lf 16790399774762) (lf 6132957785691270)) (node (lf 31856089771) (lf 11840162641944) (lf 31856089771) (lf 31856089771)) (node (lf 29717011085) (lf 7049404466883628) (lf 29717011085) (lf 29717011085)) (node (lf 16317982808236) (lf 6907837511914504) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14588969297028) (lf 33337195550) (lf 14588969297028) (lf 14588969297028)) (node (lf 10699422554935312) (lf 7473126079240216) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 6128983214411523092) (lf 15417637628980) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65400503) (lf 12113434664972) (lf 65400503) (lf 65400503)))) (node (node (node (lf 18092549) (lf 219433) (lf 22053682212) (lf 18092549)) (node (lf 15418974875792) (lf 65111744) (lf 15418974875792) (lf 15418974875792)) (node (lf 7664849433) (lf 13216729550878) (lf 7664849433) (lf 7664849433)) (node (lf 47645) (lf 33340096590) (lf 47645) (lf 47645))) (node (node (lf 19668491) (lf 210267) (lf 12254094844964) (lf 19668491)) (node (lf 14107824649) (lf 7189451003418640) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877872708) (lf 6415535471877160) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29150759) (lf 14523743364132) (lf 29150759) (lf 29150759))) (node (node (lf 9575653213215756) (lf 13425302336536) (lf 14317294481456) (lf 9575653213215756)) (node (lf 89647) (lf 17063676492824) (lf 89647) (lf 89647)) (node (lf 6020685853485730830) (lf 17069318901804) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886575278) (lf 8177086256685064) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 48053911) (lf 30109943340) (lf 48053911) (lf 48053911)) (node (lf 7395894803) (lf 33327430684) (lf 7395894803) (lf 7395894803)) (node (lf 48711) (lf 7473129837336628) (lf 48711) (lf 48711)) (node (lf 66975475) (lf 8390117173024780) (lf 66975475) (lf 66975475)))) (node (node (node (lf 51726981) (lf 214325) (lf 15966582919216) (lf 51726981)) (node (lf 5263726381305709572) (lf 14596229081166) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 50689709) (lf 15416558115870) (lf 50689709) (lf 50689709)) (node (lf 15491736379552) (lf 17070936860744) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 10342375949) (lf 215409) (lf 8389845516341284) (lf 10342375949)) (node (lf 87595) (lf 17479212493840) (lf 87595) (lf 87595)) (node (lf 8177095005538440) (lf 14044587137064) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33481411241) (lf 16241447183920) (lf 33481411241) (lf 33481411241))) (node (node (lf 23798817421) (lf 26218093596) (lf 8601228238968880) (lf 23798817421)) (node (lf 14910510607) (lf 17477872408600) (lf 14910510607) (lf 14910510607)) (node (lf 21274185) (lf 34156402732) (lf 21274185) (lf 21274185)) (node (lf 55857) (lf 8384069859026956) (lf 55857) (lf 55857))) (node (node (lf 29167530645) (lf 33337203758) (lf 29167530645) (lf 29167530645)) (node (lf 8527149196461202) (lf 30109882396) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 126663) (lf 14594346625078) (lf 126663) (lf 126663)) (node (lf 199555) (lf 21513665556) (lf 199555) (lf 199555)))) (node (node (node (lf 3359904263) (lf 200005) (lf 14319999819844) (lf 3359904263)) (node (lf 5299825683971458054) (lf 66711747) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 101059) (lf 17067436176414) (lf 101059) (lf 101059)) (node (lf 118467) (lf 17483255294030) (lf 118467) (lf 118467))) (node (node (lf 10615529999) (lf 211867) (lf 16240104995878) (lf 10615529999)) (node (lf 8245948290253962) (lf 17069311561744) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 10354461197) (lf 13217538530348) (lf 10354461197) (lf 10354461197)) (node (lf 62248651) (lf 8383519566338056) (lf 62248651) (lf 62248651))) (node (node (lf 7400970914441363) (lf 11841668929566) (lf 16248963387448) (lf 7400970914441363)) (node (lf 32123997839) (lf 13219143906328) (lf 32123997839) (lf 32123997839)) (node (lf 14390073069712) (lf 34141723694) (lf 14390073069712) (lf 14390073069712)) (node (lf 30714421) (lf 11288800937996) (lf 30714421) (lf 30714421))) (node (node (lf 19520230533132) (lf 25817597494) (lf 19520230533132) (lf 19520230533132)) (node (lf 47539877) (lf 33333734428) (lf 47539877) (lf 47539877)) (node (lf 56988313) (lf 13769713946682) (lf 56988313) (lf 56988313)) (node (lf 215313) (lf 8315214016566292) (lf 215313) (lf 215313))))) (node (node (node (node (lf 75399) (lf 218399) (lf 16787446987796) (lf 75399)) (node (lf 30241275545) (lf 26894762056) (lf 30241275545) (lf 30241275545)) (node (lf 5588619149531696150) (lf 34144819228) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 128723) (lf 14045667170376) (lf 128723) (lf 128723))) (node (node (lf 27022140041) (lf 216399) (lf 8315216164049956) (lf 27022140041)) (node (lf 14105727527) (lf 13215383698448) (lf 14105727527) (lf 14105727527)) (node (lf 8036632797480068) (lf 17483242711070) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 16385203297294) (lf 64344805) (lf 64344805))) (node (node (lf 7259959083474566) (lf 33337188368) (lf 8600952555753514) (lf 7259959083474566)) (node (lf 45438605) (lf 25809664024) (lf 45438605) (lf 45438605)) (node (lf 31863442061) (lf 17479219833900) (lf 31863442061) (lf 31863442061)) (node (lf 122479) (lf 8174887233413128) (lf 122479) (lf 122479))) (node (node (lf 14592728181380) (lf 26222874664) (lf 14592728181380) (lf 14592728181380)) (node (lf 25950510761) (lf 17482435828760) (lf 25950510761) (lf 25950510761)) (node (lf 32941386389) (lf 7049680418534452) (lf 32941386389) (lf 32941386389)) (node (lf 66973367) (lf 8597100238495756) (lf 66973367) (lf 66973367)))) (node (node (node (lf 9710085) (lf 204075) (lf 16789606033444) (lf 9710085)) (node (lf 26147) (lf 14183106911304) (lf 26147) (lf 26147)) (node (lf 95803) (lf 6133921711937566) (lf 95803) (lf 95803)) (node (lf 30122813644) (lf 34146975828) (lf 30122813644) (lf 30122813644))) (node (node (lf 44898955) (lf 218459) (lf 8315765919867940) (lf 44898955)) (node (lf 23800925833) (lf 17477870311440) (lf 23800925833) (lf 23800925833)) (node (lf 5912387943877871624) (lf 15416560737320) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61197991) (lf 15352403632164) (lf 61197991) (lf 61197991))) (node (node (lf 21647138445) (lf 14044985595928) (lf 16791205081136) (lf 21647138445)) (node (lf 14911036971) (lf 13216727978008) (lf 14911036971) (lf 14911036971)) (node (lf 27836386959) (lf 15420588333100) (lf 27836386959) (lf 27836386959)) (node (lf 29153873) (lf 8389841758244872) (lf 29153873) (lf 29153873))) (node (node (lf 7656974857) (lf 13424502794286) (lf 7656974857) (lf 7656974857)) (node (lf 15450533427) (lf 12392068042780) (lf 15450533427) (lf 15450533427)) (node (lf 6165082517612825622) (lf 15420858866740) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65918651) (lf 5992632319232014) (lf 65918651) (lf 65918651)))) (node (node (node (lf 10231303) (lf 198969) (lf 14317583900722) (lf 10231303)) (node (lf 30781295237) (lf 34145404494) (lf 30781295237) (lf 30781295237)) (node (lf 50427052) (lf 7190002638284830) (lf 50427052) (lf 50427052)) (node (lf 58981) (lf 34156417096) (lf 58981) (lf 58981))) (node (node (lf 4830535840238408708) (lf 205173) (lf 7330466323521574) (lf 4830535840238408708)) (node (lf 5370334616419582986) (lf 15418165064720) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 104011) (lf 33336414248) (lf 104011) (lf 104011)) (node (lf 17073763371176) (lf 16247773780018) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 28093784713) (lf 25007256604) (lf 16241715608626) (lf 28093784713)) (node (lf 14914706959) (lf 17065823984664) (lf 14914706959) (lf 14914706959)) (node (lf 10891858449) (lf 17066635061294) (lf 10891858449) (lf 10891858449)) (node (lf 41521) (lf 12116139466764) (lf 41521) (lf 41521))) (node (node (lf 14863981684872) (lf 13425309676596) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664330277) (lf 14179586563100) (lf 7664330277) (lf 7664330277)) (node (lf 111193) (lf 17069321523254) (lf 111193) (lf 111193)) (node (lf 203659) (lf 6203739358644244) (lf 203659) (lf 203659)))) (node (node (node (lf 9804456457) (lf 211273) (lf 16383194750032) (lf 9804456457)) (node (lf 24606232199) (lf 7047339124469776) (lf 24606232199) (lf 24606232199)) (node (lf 11428729413) (lf 14182023470110) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 33344825428) (lf 120483) (lf 120483))) (node (node (lf 27821153931) (lf 11841665259536) (lf 6274935689863210) (lf 27821153931)) (node (lf 14642600491) (lf 17069848434704) (lf 14642600491) (lf 14642600491)) (node (lf 5984022775292528652) (lf 15416561785900) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772907) (lf 12116138418184) (lf 62772907) (lf 62772907))) (node (node (lf 11416121877) (lf 12528863702046) (lf 16386939738174) (lf 11416121877)) (node (lf 16378903745678) (lf 17479751463960) (lf 16378903745678) (lf 16378903745678)) (node (lf 43603) (lf 7473129032030254) (lf 43603) (lf 43603)) (node (lf 33484557013) (lf 8596275604768780) (lf 33484557013) (lf 33484557013))) (node (node (lf 9998687764228108) (lf 14592999467062) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 32930883221) (lf 14593515615260) (lf 32930883221) (lf 32930883221)) (node (lf 47643) (lf 33336423482) (lf 47643) (lf 47643)) (node (lf 211225) (lf 12114508406804) (lf 211225) (lf 211225))))) (node (node (node (node (lf 83595) (lf 202021) (lf 8600949602963476) (lf 83595)) (node (lf 25946305169) (lf 27700068430) (lf 25946305169) (lf 25946305169)) (node (lf 24608590998) (lf 30120388636) (lf 24608590998) (lf 24608590998)) (node (lf 128667) (lf 34143830088) (lf 128667) (lf 128667))) (node (node (lf 7048438653193348) (lf 214357) (lf 12116654317604) (lf 7048438653193348)) (node (lf 7663276581) (lf 13216725880848) (lf 7663276581) (lf 7663276581)) (node (lf 60658375) (lf 6133923054114856) (lf 60658375) (lf 60658375)) (node (lf 62245573) (lf 29977296946) (lf 62245573) (lf 62245573))) (node (node (lf 6581132813) (lf 13421544225816) (lf 12255705457712) (lf 6581132813)) (node (lf 23801973389) (lf 34131163160) (lf 23801973389) (lf 23801973389)) (node (lf 8317833031813260) (lf 7471891813004332) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34288293551) (lf 8597237140579336) (lf 34288293551) (lf 34288293551))) (node (node (lf 14433815) (lf 13767023562796) (lf 14433815) (lf 14433815)) (node (lf 23801975441) (lf 33344794648) (lf 23801975441) (lf 23801975441)) (node (lf 8600134121530516) (lf 15418174501940) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17144231350488) (lf 8597237677450252) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 39129733) (lf 219437) (lf 15965240741926) (lf 39129733)) (node (lf 91811) (lf 34143831624) (lf 91811) (lf 91811)) (node (lf 11056284544029722) (lf 7189452882466846) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 114383) (lf 7262026287585352) (lf 114383) (lf 114383))) (node (node (lf 53288587) (lf 197987) (lf 14315683868708) (lf 53288587)) (node (lf 31319216805) (lf 17478138747920) (lf 31319216805) (lf 31319216805)) (node (lf 31325523593) (lf 17478950348840) (lf 31325523593) (lf 31325523593)) (node (lf 60657319) (lf 16797525927972) (lf 60657319) (lf 60657319))) (node (node (lf 23794622089) (lf 30107578392) (lf 8177091625394224) (lf 23794622089)) (node (lf 8468585999) (lf 6345027140737048) (lf 8468585999) (lf 8468585999)) (node (lf 7825252091006094) (lf 15420856769580) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29151793) (lf 5780426305054732) (lf 29151793) (lf 29151793))) (node (node (lf 9857679021583380) (lf 25815500334) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 5516420955041973266) (lf 34135363612) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 126681) (lf 17070931617844) (lf 126681) (lf 126681)) (node (lf 60013) (lf 6203875992292366) (lf 60013) (lf 60013)))) (node (node (node (lf 43848327) (lf 212283) (lf 27959271480) (lf 43848327)) (node (lf 8033879178167428) (lf 34146977364) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471211551) (lf 7190140077239326) (lf 8471211551) (lf 8471211551)) (node (lf 6381115388755739682) (lf 15421670467660) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 11839114384516) (lf 201607) (lf 12254363280422) (lf 11839114384516)) (node (lf 5372024291182003210) (lf 14044580845584) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 54368971) (lf 17069854726184) (lf 54368971) (lf 54368971)) (node (lf 120427) (lf 31733897272) (lf 120427) (lf 120427))) (node (node (lf 7329364009621640) (lf 27423184924) (lf 8600953629495346) (lf 7329364009621640)) (node (lf 23802500751) (lf 15417361852440) (lf 23802500751) (lf 23802500751)) (node (lf 28105874065) (lf 17066903497774) (lf 28105874065) (lf 28105874065)) (node (lf 65923827) (lf 16239308101644) (lf 65923827) (lf 65923827))) (node (node (lf 15481371) (lf 14592731031604) (lf 15481371) (lf 15481371)) (node (lf 15717393957) (lf 34136939548) (lf 15717393957) (lf 15717393957)) (node (lf 59093717) (lf 7473267544726582) (lf 59093717) (lf 59093717)) (node (lf 214279) (lf 7329639273875476) (lf 214279) (lf 214279)))) (node (node (node (lf 4758337232222555140) (lf 218441) (lf 5992772710976548) (lf 4758337232222555140)) (node (lf 6415535501558918) (lf 17475185946640) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 28642218693) (lf 34141715486) (lf 28642218693) (lf 28642218693)) (node (lf 8530729332999330) (lf 18275397640) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529857679) (lf 12528860032016) (lf 8315629286219818) (lf 23529857679)) (node (lf 6588484109) (lf 17482433731600) (lf 6588484109) (lf 6588484109)) (node (lf 5984586550283110412) (lf 7049267027929132) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 55885) (lf 7329637663262728) (lf 55885) (lf 55885))) (node (node (lf 24333593235) (lf 26222869534) (lf 8319482677219408) (lf 24333593235)) (node (lf 12869165) (lf 14594338760728) (lf 12869165) (lf 12869165)) (node (lf 124627) (lf 17482441595950) (lf 124627) (lf 124627)) (node (lf 17075377129652) (lf 11701116228620) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 10069198377858070) (lf 34142514230) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 32930876053) (lf 26893914140) (lf 32930876053) (lf 32930876053)) (node (lf 63051) (lf 17481639432250) (lf 63051) (lf 63051)) (node (lf 218393) (lf 8597101312237588) (lf 218393) (lf 218393)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 217373) (lf 8597238751192084) (lf 4650039322884967428)) (node (lf 7821947101064334) (lf 14593536337978) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8470687271) (lf 66682908) (lf 8470687271) (lf 8470687271)) (node (lf 113363) (lf 17482444741690) (lf 113363) (lf 113363))) (node (node (lf 27022135943) (lf 215373) (lf 8174203796737060) (lf 27022135943)) (node (lf 86569) (lf 25807566864) (lf 86569) (lf 86569)) (node (lf 30791801541) (lf 17069852104734) (lf 30791801541) (lf 30791801541)) (node (lf 30726757) (lf 14521858017292) (lf 30726757) (lf 30726757))) (node (node (lf 23529856647) (lf 14044983498768) (lf 8597241703982122) (lf 23529856647)) (node (lf 10562739784402956) (lf 34150096912) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 31863445133) (lf 17478951397420) (lf 31863445133) (lf 31863445133)) (node (lf 31869737645) (lf 8174200038640648) (lf 31869737645) (lf 31869737645))) (node (node (lf 28635902613) (lf 14594742986782) (lf 8601373194116200) (lf 28635902613)) (node (lf 12868137) (lf 15420046217240) (lf 12868137) (lf 12868137)) (node (lf 15725791765) (lf 34150112302) (lf 15725791765) (lf 15725791765)) (node (lf 65400563) (lf 8596687921632268) (lf 65400563) (lf 65400563)))) (node (node (node (lf 68101) (lf 204071) (lf 12116681580580) (lf 68101)) (node (lf 15414813339792) (lf 65110051) (lf 15414813339792) (lf 15414813339792)) (node (lf 16929599868054) (lf 66711580) (lf 16929599868054) (lf 16929599868054)) (node (lf 24422941) (lf 34144878668) (lf 24422941) (lf 24422941))) (node (node (lf 3938827) (lf 213335) (lf 8315628480913444) (lf 3938827)) (node (lf 7663276553) (lf 6415394811697168) (lf 7663276553) (lf 7663276553)) (node (lf 14114132549) (lf 17065559742504) (lf 14114132549) (lf 14114132549)) (node (lf 118375) (lf 15347303339044) (lf 118375) (lf 118375))) (node (node (lf 6581131785) (lf 12391423174680) (lf 8597242509288496) (lf 6581131785)) (node (lf 31855037069) (lf 7188490004479000) (lf 31855037069) (lf 31855037069)) (node (lf 6020685853485732934) (lf 34141722668) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17486886587598) (lf 7331836686534664) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 41758355) (lf 14182429793324) (lf 41758355) (lf 41758355)) (node (lf 13217941770384) (lf 25811237916) (lf 13217941770384) (lf 13217941770384)) (node (lf 61017) (lf 34141726772) (lf 61017) (lf 61017)) (node (lf 33484296408) (lf 8316999649232908) (lf 33484296408) (lf 33484296408)))) (node (node (node (lf 51714693) (lf 199987) (lf 16240655521834) (lf 51714693)) (node (lf 5263726381306497570) (lf 33339573836) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 65894059) (lf 6345165384997918) (lf 65894059) (lf 65894059)) (node (lf 15491736383696) (lf 17070131551304) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 3896777227) (lf 207209) (lf 8317002870458404) (lf 3896777227)) (node (lf 15965644998792) (lf 13218604936208) (lf 15965644998792) (lf 15965644998792)) (node (lf 31327621769) (lf 15418171356200) (lf 31327621769) (lf 31327621769)) (node (lf 33481412265) (lf 16385210637354) (lf 33481412265) (lf 33481412265))) (node (node (lf 21647137417) (lf 26213891100) (lf 8389847126954032) (lf 21647137417)) (node (lf 14910510631) (lf 7470927055968280) (lf 14910510631) (lf 14910510631)) (node (lf 10892384841) (lf 17483246381100) (lf 10892384841) (lf 10892384841)) (node (lf 28627537) (lf 10189287729164) (lf 28627537) (lf 28627537))) (node (node (lf 20574972553) (lf 14594747181102) (lf 20574972553) (lf 20574972553)) (node (lf 32664022707) (lf 14041878648860) (lf 32664022707) (lf 32664022707)) (node (lf 114375) (lf 7471893155181622) (lf 114375) (lf 114375)) (node (lf 34291178718) (lf 11291507836948) (lf 34291178718) (lf 34291178718)))) (node (node (node (lf 43855495) (lf 209815) (lf 31717382206) (lf 43855495)) (node (lf 5298136284355380230) (lf 66699299) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50684064) (lf 7190414955148318) (lf 50684064) (lf 50684064)) (node (lf 117411) (lf 34156419148) (lf 117411) (lf 117411))) (node (node (lf 73231) (lf 217469) (lf 16240104992806) (lf 73231)) (node (lf 8245948290520738) (lf 7191375148781584) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 105037) (lf 34156400680) (lf 105037) (lf 105037)) (node (lf 28087851) (lf 9638995040264) (lf 28087851) (lf 28087851))) (node (node (lf 40708755) (lf 58820124) (lf 31972686904) (lf 40708755)) (node (lf 23533014671) (lf 15417630288920) (lf 23533014671) (lf 23533014671)) (node (lf 28105347729) (lf 14594344527918) (lf 28105347729) (lf 28105347729)) (node (lf 125557) (lf 6203738284902412) (lf 125557) (lf 125557))) (node (node (lf 49100435) (lf 34142513204) (lf 49100435) (lf 49100435)) (node (lf 15717386773) (lf 25817541660) (lf 15717386773) (lf 15717386773)) (node (lf 65389273) (lf 17483249002550) (lf 65389273) (lf 65389273)) (node (lf 203021) (lf 6204151675507732) (lf 203021) (lf 203021))))) (node (node (node (node (lf 83589) (lf 213279) (lf 16375128551444) (lf 83589)) (node (lf 15277104901262) (lf 33337209914) (lf 15277104901262) (lf 15277104901262)) (node (lf 5586648824694721558) (lf 34143768604) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 114379) (lf 33344812090) (lf 114379) (lf 114379))) (node (node (lf 27022135941) (lf 210255) (lf 6274522567693348) (lf 27022135941)) (node (lf 14103629349) (lf 34129066000) (lf 14103629349) (lf 14103629349)) (node (lf 7473132551373956) (lf 17482437401630) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722597) (lf 15347297571854) (lf 30722597) (lf 30722597))) (node (node (lf 7258857692533894) (lf 30107574288) (lf 16240641866794) (lf 7258857692533894)) (node (lf 45438629) (lf 12389920552984) (lf 45438629) (lf 45438629)) (node (lf 31864494733) (lf 7471616935095340) (lf 31864494733) (lf 31864494733)) (node (lf 31871047852) (lf 7330049980126216) (lf 31871047852) (lf 31871047852))) (node (node (lf 14592728181394) (lf 34142501918) (lf 14592728181394) (lf 14592728181394)) (node (lf 23802501801) (lf 17069850531864) (lf 23802501801) (lf 23802501801)) (node (lf 32940337861) (lf 17066905070644) (lf 32940337861) (lf 32940337861)) (node (lf 66973427) (lf 6908250365648908) (lf 66973427) (lf 66973427)))) (node (node (node (lf 5511685) (lf 197931) (lf 14315704852516) (lf 5511685)) (node (lf 18979) (lf 66682915) (lf 18979) (lf 18979)) (node (lf 7664325145) (lf 15415752806430) (lf 7664325145) (lf 7664325145)) (node (lf 59095765) (lf 34145402958) (lf 59095765) (lf 59095765))) (node (node (lf 19682827) (lf 212315) (lf 6908391025828900) (lf 19682827)) (node (lf 5335924988247821320) (lf 7470925982226448) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 5911824443228325896) (lf 6556272961281064) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62771943) (lf 15348377084964) (lf 62771943) (lf 62771943))) (node (node (lf 9575653213215752) (lf 25812611096) (lf 15966568214576) (lf 9575653213215752)) (node (lf 6589011495) (lf 17475993353240) (lf 6589011495) (lf 6589011495)) (node (lf 32132931275) (lf 17481635762220) (lf 32132931275) (lf 32132931275)) (node (lf 17486885526702) (lf 8317823746088968) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 48049799) (lf 30115977260) (lf 48049799) (lf 48049799)) (node (lf 15449483827) (lf 34132737052) (lf 15449483827) (lf 15449483827)) (node (lf 60999) (lf 15420590430260) (lf 60999) (lf 60999)) (node (lf 66975467) (lf 8601223407130636) (lf 66975467) (lf 66975467)))) (node (node (node (lf 6907426824589445) (lf 219445) (lf 16241460828208) (lf 6907426824589445)) (node (lf 30781297317) (lf 30118872654) (lf 30781297317) (lf 30781297317)) (node (lf 49113773) (lf 17065825557534) (lf 49113773) (lf 49113773)) (node (lf 15491735330976) (lf 17483253721160) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 10346570253) (lf 216433) (lf 8390120394250276) (lf 10346570253)) (node (lf 7931189803) (lf 13219141809168) (lf 7931189803) (lf 7931189803)) (node (lf 8177644761352328) (lf 14182026091560) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31332864681) (lf 16247773255728) (lf 31332864681) (lf 31332864681))) (node (node (lf 28093784717) (lf 24201947164) (lf 14317562916914) (lf 28093784717)) (node (lf 8468057615) (lf 6415533324393496) (lf 8468057615) (lf 8468057615)) (node (lf 10892382737) (lf 6415948594047022) (lf 10892382737) (lf 10892382737)) (node (lf 28615217) (lf 8595176093132812) (lf 28615217) (lf 28615217))) (node (node (lf 29167530633) (lf 34142510126) (lf 29167530633) (lf 29167530633)) (node (lf 8527424074368146) (lf 33331107868) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 102039) (lf 30115195958) (lf 102039) (lf 102039)) (node (lf 199939) (lf 16239310198804) (lf 199939) (lf 199939)))) (node (node (node (lf 9802355207) (lf 204101) (lf 16244145182788) (lf 9802355207)) (node (lf 5299825684776764422) (lf 5569595485728784) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 102083) (lf 17479753036830) (lf 102083) (lf 102083)) (node (lf 118435) (lf 33344822350) (lf 118435) (lf 118435))) (node (node (lf 10615537167) (lf 13420736819216) (lf 8177090283216934) (lf 10615537167)) (node (lf 88621) (lf 17481628422160) (lf 88621) (lf 88621)) (node (lf 14651005453) (lf 7048854711065644) (lf 14651005453) (lf 14651005453)) (node (lf 62248619) (lf 7328125834763272) (lf 62248619) (lf 62248619))) (node (node (lf 76309) (lf 13423424854046) (lf 16386402865208) (lf 76309)) (node (lf 12118160657550) (lf 7190414149841944) (lf 12118160657550) (lf 12118160657550)) (node (lf 15421268400272) (lf 7191379175313454) (lf 15421268400272) (lf 15421268400272)) (node (lf 13096641922902068) (lf 7329638200133644) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 9998687764228108) (lf 26222881846) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 47539861) (lf 34139040796) (lf 47539861) (lf 47539861)) (node (lf 65385113) (lf 14044591855674) (lf 65385113) (lf 65385113)) (node (lf 216337) (lf 8596688995374100) (lf 216337) (lf 216337))))) (node (node (node (node (lf 83591) (lf 220447) (lf 8317825356701716) (lf 83591)) (node (lf 25946308241) (lf 27430831692) (lf 25946308241) (lf 25946308241)) (node (lf 5588619561984085014) (lf 14596199980060) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108187) (lf 14595422988360) (lf 108187) (lf 108187))) (node (node (lf 27022144137) (lf 221519) (lf 8385584908751908) (lf 27022144137)) (node (lf 7661178377) (lf 7188488930737168) (lf 7661178377) (lf 7661178377)) (node (lf 20746823) (lf 33344797726) (lf 20746823) (lf 20746823)) (node (lf 61196997) (lf 29972572180) (lf 61196997) (lf 61196997))) (node (node (lf 7259959083209862) (lf 34142494736) (lf 8390121199556650) (lf 7259959083209862)) (node (lf 62216875) (lf 14588952197144) (lf 62216875) (lf 62216875)) (node (lf 31867640461) (lf 7049679344792620) (lf 31867640461) (lf 31867640461)) (node (lf 29152847) (lf 8315624722817032) (lf 29152847) (lf 29152847))) (node (node (lf 77335) (lf 14182428744744) (lf 77335) (lf 77335)) (node (lf 23802499729) (lf 15421656836120) (lf 23802499729) (lf 23802499729)) (node (lf 32939281045) (lf 7190417907938356) (lf 32939281045) (lf 32939281045)) (node (lf 64868023) (lf 12250872046604) (lf 64868023) (lf 64868023)))) (node (node (node (lf 18098693) (lf 207147) (lf 12254388970534) (lf 18098693)) (node (lf 84643) (lf 14595415386184) (lf 84643) (lf 84643)) (node (lf 8471209515) (lf 6345027946043422) (lf 8471209515) (lf 8471209515)) (node (lf 48719) (lf 65126592) (lf 48719) (lf 48719))) (node (node (lf 53287563) (lf 221531) (lf 8386134664569892) (lf 53287563)) (node (lf 31319216807) (lf 13217531190288) (lf 31319216807) (lf 31319216807)) (node (lf 28104298181) (lf 17478145039400) (lf 28104298181) (lf 28104298181)) (node (lf 62770887) (lf 16246159497252) (lf 62770887) (lf 62770887))) (node (node (lf 23794622093) (lf 14182424550424) (lf 14317294484528) (lf 23794622093)) (node (lf 8468586023) (lf 15415751233560) (lf 8468586023) (lf 8468586023)) (node (lf 32132404879) (lf 17069855774764) (lf 32132404879) (lf 32132404879)) (node (lf 29153841) (lf 11014211902476) (lf 29153841) (lf 29153841))) (node (node (lf 11960332821) (lf 12530341407790) (lf 11960332821) (lf 11960332821)) (node (lf 5514450355327091730) (lf 12529507520540) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 111315) (lf 17070126308404) (lf 111315) (lf 111315)) (node (lf 17488499299514) (lf 6203738553337870) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 4722237929827078151) (lf 201017) (lf 16241729263666) (lf 4722237929827078151)) (node (lf 30783392389) (lf 30120429140) (lf 30783392389) (lf 30783392389)) (node (lf 48851116) (lf 15417363425310) (lf 48851116) (lf 48851116)) (node (lf 51779) (lf 15420865158220) (lf 51779) (lf 51779))) (node (node (lf 27552717451) (lf 203659) (lf 8174891259944998) (lf 27552717451)) (node (lf 5372024291182269986) (lf 17067432506384) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 20748875) (lf 34141720616) (lf 20748875) (lf 20748875)) (node (lf 16042568028328) (lf 16795918985266) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28097979017) (lf 26221245468) (lf 8599304362041394) (lf 28097979017)) (node (lf 5444222897855681574) (lf 17478140845080) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 21273105) (lf 6556823522405422) (lf 21273105) (lf 21273105)) (node (lf 12955422593949744) (lf 21511568396) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 14864921996424) (lf 13768097304628) (lf 14864921996424) (lf 14864921996424)) (node (lf 7664330261) (lf 14591904996380) (lf 7664330261) (lf 7664330261)) (node (lf 23374409) (lf 17481638383670) (lf 23374409) (lf 23374409)) (node (lf 205711) (lf 6274108103346196) (lf 205711) (lf 205711)))) (node (node (node (lf 9808650761) (lf 213321) (lf 16248977021032) (lf 9808650761)) (node (lf 24607805063) (lf 7258445358575632) (lf 24607805063) (lf 24607805063)) (node (lf 5840188786643076100) (lf 14594340333598) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 34150131796) (lf 124611) (lf 124611))) (node (node (lf 21378702983) (lf 13423421184016) (lf 12117459623978) (lf 21378702983)) (node (lf 6051088909) (lf 17482165295120) (lf 6051088909) (lf 6051088909)) (node (lf 5984585725245949964) (lf 17065829227564) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65918635) (lf 14315161690120) (lf 65918635) (lf 65918635))) (node (node (lf 11422413333) (lf 12803741611038) (lf 16799258171454) (lf 11422413333)) (node (lf 16378903743630) (lf 13769705033752) (lf 16378903743630) (lf 16378903743630)) (node (lf 42515) (lf 17069856299054) (lf 42515) (lf 42515)) (node (lf 33484556981) (lf 6274244468558860) (lf 33484556981) (lf 33484556981))) (node (node (lf 19528687036428) (lf 30112564790) (lf 19528687036428) (lf 19528687036428)) (node (lf 47532693) (lf 30113559580) (lf 47532693) (lf 47532693)) (node (lf 48715) (lf 34141729850) (lf 48715) (lf 48715)) (node (lf 213273) (lf 8174888844025876) (lf 213273) (lf 213273))))) (node (node (node (node (lf 99979) (lf 207141) (lf 8390118246766612) (lf 99979)) (node (lf 30241272465) (lf 28504573524) (lf 30241272465) (lf 30241272465)) (node (lf 33065624742) (lf 33341614108) (lf 33065624742) (lf 33065624742)) (node (lf 8811378329097370) (lf 14183642995788) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 7048439726935172) (lf 217429) (lf 12116655890468) (lf 7048439726935172)) (node (lf 14105727525) (lf 17065016578064) (lf 14105727525) (lf 14105727525)) (node (lf 52792967) (lf 6556135522326568) (lf 52792967) (lf 52792967)) (node (lf 62245541) (lf 58540088) (lf 62245541) (lf 62245541))) (node (node (lf 10876100109) (lf 11566789447704) (lf 7330605104653360) (lf 10876100109)) (node (lf 46488205) (lf 6062590089247768) (lf 46488205) (lf 46488205)) (node (lf 8318658068976780) (lf 15418172404780) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32139746991) (lf 14311925772296) (lf 32139746991) (lf 32139746991))) (node (node (lf 40185491) (lf 13770112929836) (lf 40185491) (lf 40185491)) (node (lf 25950509713) (lf 34150101016) (lf 25950509713) (lf 25950509713)) (node (lf 8599858840176788) (lf 17067441943604) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33484826856) (lf 15961736376332) (lf 33484826856) (lf 33484826856)))) (node (node (node (lf 43324037) (lf 216367) (lf 16240118650918) (lf 43324037)) (node (lf 84517) (lf 14183643782220) (lf 84517) (lf 84517)) (node (lf 49112747) (lf 7470927861274654) (lf 49112747) (lf 49112747)) (node (lf 130783) (lf 15420595673160) (lf 130783) (lf 130783))) (node (node (lf 44906123) (lf 202083) (lf 15964957601828) (lf 44906123)) (node (lf 31317117577) (lf 6556682056919056) (lf 31317117577) (lf 31317117577)) (node (lf 31327621829) (lf 7190141419416616) (lf 31327621829) (lf 31327621829)) (node (lf 119401) (lf 15347303863334) (lf 119401) (lf 119401))) (node (node (lf 28089589385) (lf 30115967000) (lf 8317829114798128) (lf 28089589385)) (node (lf 14914708015) (lf 6415395885439000) (lf 14914708015) (lf 14914708015)) (node (lf 8389164252632206) (lf 17070124211244) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 56913) (lf 5850795049756684) (lf 56913) (lf 56913))) (node (node (lf 5047131659050690568) (lf 26222877742) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25146780339) (lf 11980286482460) (lf 25146780339) (lf 25146780339)) (node (lf 111255) (lf 17483248478260) (lf 111255) (lf 111255)) (node (lf 26129806186588) (lf 8315625528123406) (lf 26129806186588) (lf 26129806186588)))) (node (node (node (lf 52236935) (lf 217403) (lf 31180509240) (lf 52236935)) (node (lf 8034428933981316) (lf 65126435) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8471207455) (lf 7471615056047134) (lf 8471207455) (lf 8471207455)) (node (lf 118501) (lf 17070937909324) (lf 118501) (lf 118501))) (node (node (lf 14038137640068) (lf 211325) (lf 8597241167111206) (lf 14038137640068)) (node (lf 23533541003) (lf 14182019800080) (lf 23533541003) (lf 23533541003)) (node (lf 61709003) (lf 17482171586600) (lf 61709003) (lf 61709003)) (node (lf 29153899) (lf 32804497464) (lf 29153899) (lf 29153899))) (node (node (lf 7330463521249416) (lf 27431573532) (lf 8390122273298482) (lf 7330463521249416)) (node (lf 32124526251) (lf 17066629294104) (lf 32124526251) (lf 32124526251)) (node (lf 30253883081) (lf 7471892081439790) (lf 30253883081) (lf 30253883081)) (node (lf 64349875) (lf 16376747056140) (lf 64349875) (lf 64349875))) (node (node (lf 15482395) (lf 30112040500) (lf 15482395) (lf 15482395)) (node (lf 15717393941) (lf 13768073439260) (lf 15717393941) (lf 15717393941)) (node (lf 56994505) (lf 17070126832694) (lf 56994505) (lf 56994505)) (node (lf 201993) (lf 8314801699702804) (lf 201993) (lf 201993)))) (node (node (node (lf 20573393543) (lf 221513) (lf 6203878945082404) (lf 20573393543)) (node (lf 8104935923207842) (lf 11839088900112) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 30789702341) (lf 7472852006637598) (lf 30789702341) (lf 30789702341)) (node (lf 117349) (lf 14527762571272) (lf 117349) (lf 117349))) (node (node (lf 27824824975) (lf 12803737941008) (lf 8597104265027626) (lf 27824824975)) (node (lf 14642600485) (lf 15421654738960) (lf 14642600485) (lf 14642600485)) (node (lf 31864494795) (lf 7190004517333036) (lf 31864494795) (lf 31864494795)) (node (lf 55853) (lf 8385168833792008) (lf 55853) (lf 55853))) (node (node (lf 28628560531) (lf 13770109259806) (lf 8389851421921360) (lf 28628560531)) (node (lf 6589010449) (lf 30115180568) (lf 6589010449) (lf 6589010449)) (node (lf 108179) (lf 15421662603310) (lf 108179) (lf 108179)) (node (lf 17075377121460) (lf 11701117801484) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 10069198377858062) (lf 25818646074) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16791892478100) (lf 27699223580) (lf 16791892478100) (lf 16791892478100)) (node (lf 38427) (lf 17069859444794) (lf 38427) (lf 38427)) (node (lf 220441) (lf 12251945788436) (lf 220441) (lf 220441)))))) (node (node (node (node (node (lf 69253) (lf 218397) (lf 19880505364) (lf 69253)) (node (lf 15277240431766) (lf 14594750326842) (lf 15277240431766) (lf 15277240431766)) (node (lf 15988453943) (lf 14595394670620) (lf 15988453943) (lf 15988453943)) (node (lf 113355) (lf 15421665749050) (lf 113355) (lf 113355))) (node (node (lf 20573393541) (lf 216397) (lf 8314941286140964) (lf 20573393541)) (node (lf 6587436581) (lf 14175560022032) (lf 6587436581) (lf 6587436581)) (node (lf 28642216581) (lf 17482168965150) (lf 28642216581) (lf 28642216581)) (node (lf 28625477) (lf 15346491738124) (lf 28625477) (lf 28625477))) (node (node (lf 27824823943) (lf 14182422453264) (lf 22833295402) (lf 27824823943)) (node (lf 46488235) (lf 34156388368) (lf 46488235) (lf 46488235)) (node (lf 28105345677) (lf 6556823253969964) (lf 28105345677) (lf 28105345677)) (node (lf 31871060172) (lf 8385306272746504) (lf 31871060172) (lf 31871060172))) (node (node (lf 28635900549) (lf 30107581470) (lf 8601373730987116) (lf 28635900549)) (node (lf 12868113) (lf 17069313658904) (lf 12868113) (lf 12868113)) (node (lf 6128983214411523140) (lf 6556824327711796) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66974455) (lf 6274931663331340) (lf 66974455) (lf 66974455)))) (node (node (node (lf 3412485) (lf 207143) (lf 12254120535076) (lf 3412485)) (node (lf 15418974878872) (lf 65110179) (lf 15418974878872) (lf 15418974878872)) (node (lf 7664855593) (lf 6133646834028574) (lf 7664855593) (lf 7664855593)) (node (lf 47693) (lf 14596228294734) (lf 47693) (lf 47693))) (node (node (lf 11278859) (lf 214359) (lf 8597103459721252) (lf 11278859)) (node (lf 14107828777) (lf 6556132301101072) (lf 14107828777) (lf 14107828777)) (node (lf 10890807817) (lf 17477876602920) (lf 10890807817) (lf 10890807817)) (node (lf 29151847) (lf 14523474927652) (lf 29151847) (lf 29151847))) (node (node (lf 10876099081) (lf 12528862129176) (lf 23638601776) (lf 10876099081)) (node (lf 62216845) (lf 7469964983286808) (lf 62216845) (lf 62216845)) (node (lf 6020121941324106766) (lf 7472853885685804) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17486886587566) (lf 8316999112361992) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 48049811) (lf 14591657289772) (lf 48049811) (lf 48049811)) (node (lf 91699) (lf 14589757504540) (lf 91699) (lf 91699)) (node (lf 45591) (lf 17069320998964) (lf 45591) (lf 45591)) (node (lf 128635) (lf 8317824282959884) (lf 128635) (lf 128635)))) (node (node (node (lf 43330181) (lf 202035) (lf 23664291888) (lf 43330181)) (node (lf 5263725831013024772) (lf 34144880204) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17205014647962) (lf 13217534860318) (lf 17205014647962) (lf 17205014647962)) (node (lf 7931769028452512) (lf 17482448411720) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 10339228171) (lf 205711) (lf 8177090014781476) (lf 10339228171)) (node (lf 15966585310344) (lf 7049400708787216) (lf 15966585310344) (lf 15966585310344)) (node (lf 8177645701663940) (lf 17067438797864) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31333388969) (lf 15348380230704) (lf 31333388969) (lf 31333388969))) (node (node (lf 23794621065) (lf 23128201244) (lf 8600953361059888) (lf 23794621065)) (node (lf 8468059663) (lf 15416288106520) (lf 8468059663) (lf 8468059663)) (node (lf 21274189) (lf 33344804908) (lf 21274189) (lf 21274189)) (node (lf 28627505) (lf 7328538688497676) (lf 28627505) (lf 28627505))) (node (node (lf 21649239689) (lf 30110467630) (lf 21649239689) (lf 21649239689)) (node (lf 6556824359486610) (lf 14179318126620) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 126687) (lf 15418175026230) (lf 126687) (lf 126687)) (node (lf 34290130142) (lf 12253580518420) (lf 34290130142) (lf 34290130142)))) (node (node (node (lf 52252295) (lf 222127) (lf 31985818686) (lf 52252295)) (node (lf 5299825684777029154) (lf 66699427) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 35395) (lf 7471889933956126) (lf 35395) (lf 35395)) (node (lf 120551) (lf 15421670991950) (lf 120551) (lf 120551))) (node (node (lf 6316368399) (lf 219517) (lf 16377544470566) (lf 6316368399)) (node (lf 8245123388097674) (lf 7261743893483536) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 10891859525) (lf 6345167264046124) (lf 10891859525) (lf 10891859525)) (node (lf 62773995) (lf 7327988395808776) (lf 62773995) (lf 62773995))) (node (node (lf 47000211) (lf 65111580) (lf 32779566136) (lf 47000211)) (node (lf 32123999911) (lf 17066897730584) (lf 32123999911) (lf 32123999911)) (node (lf 30253882001) (lf 30115191854) (lf 30253882001) (lf 30253882001)) (node (lf 30722645) (lf 6274107029604364) (lf 30722645) (lf 30722645))) (node (node (lf 49100427) (lf 12806293058614) (lf 49100427) (lf 49100427)) (node (lf 10840642020722708) (lf 14592978742300) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 59093657) (lf 33344810038) (lf 59093657) (lf 59093657)) (node (lf 211217) (lf 6274520420209684) (lf 211217) (lf 211217))))) (node (node (node (node (lf 99973) (lf 215327) (lf 16787446984724) (lf 99973)) (node (lf 21650813585) (lf 34142516282) (lf 21650813585) (lf 21650813585)) (node (lf 5588619561984091174) (lf 14595931543580) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 128735) (lf 34150118458) (lf 128735) (lf 128735))) (node (node (lf 22722978441) (lf 213327) (lf 11704337454116) (lf 22722978441)) (node (lf 7663276583) (lf 6062589015505936) (lf 7663276583) (lf 7663276583)) (node (lf 8036082504795268) (lf 15421658408990) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 15348102881294) (lf 26511909) (lf 26511909))) (node (node (lf 7259957204161670) (lf 30115962896) (lf 8317003675764778) (lf 7259957204161670)) (node (lf 23264578189) (lf 12527360030744) (lf 23264578189) (lf 23264578189)) (node (lf 31867640517) (lf 15417635531820) (lf 31867640517) (lf 31867640517)) (node (lf 16317982808236) (lf 12112896221192) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7471476828873860) (lf 11979780283432) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 25950510765) (lf 17482167392280) (lf 25950510765) (lf 25950510765)) (node (lf 32940337813) (lf 17479221931060) (lf 32940337813) (lf 32940337813)) (node (lf 64874167) (lf 8174887770284044) (lf 64874167) (lf 64874167)))) (node (node (node (lf 9705989) (lf 199979) (lf 15964972306468) (lf 9705989)) (node (lf 20003) (lf 66683043) (lf 20003) (lf 20003)) (node (lf 21448141334568) (lf 17065020248094) (lf 21448141334568) (lf 21448141334568)) (node (lf 59095757) (lf 30120443988) (lf 59095757) (lf 59095757))) (node (node (lf 37558923) (lf 215387) (lf 7330603494040612) (lf 37558923)) (node (lf 23800925861) (lf 15416286009360) (lf 23800925861) (lf 23800925861)) (node (lf 5912387942937561096) (lf 13217537481768) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 64869095) (lf 28362960932) (lf 64869095) (lf 64869095))) (node (node (lf 9575653213214728) (lf 26222866456) (lf 16241447170096) (lf 9575653213214728)) (node (lf 8468586027) (lf 6063277284020248) (lf 8468586027) (lf 8468586027)) (node (lf 32132931271) (lf 7262022529488940) (lf 32132931271) (lf 32132931271)) (node (lf 29153897) (lf 8388192490790920) (lf 29153897) (lf 29153897))) (node (node (lf 6414433838244998) (lf 34142509100) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7932765715) (lf 11842310131740) (lf 7932765715) (lf 7932765715)) (node (lf 36375) (lf 17069857871924) (lf 36375) (lf 36375)) (node (lf 66975419) (lf 21512092686) (lf 66975419) (lf 66975419)))) (node (node (node (lf 3936775) (lf 210231) (lf 23932727346) (lf 3936775)) (node (lf 24337795717) (lf 33340081742) (lf 24337795717) (lf 24337795717)) (node (lf 50686637) (lf 6415946446563358) (lf 50686637) (lf 50686637)) (node (lf 52837) (lf 33344819272) (lf 52837) (lf 52837))) (node (node (lf 10346576397) (lf 218023) (lf 8601226628356132) (lf 10346576397)) (node (lf 14373640747) (lf 7049675586696208) (lf 14373640747) (lf 14373640747)) (node (lf 8177645701663880) (lf 14594342955048) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481396905) (lf 16385212210224) (lf 33481396905) (lf 33481396905))) (node (node (lf 28097979021) (lf 26219669532) (lf 16241715605554) (lf 28097979021)) (node (lf 14914706983) (lf 13217533287448) (lf 14914706983) (lf 14914706983)) (node (lf 21274129) (lf 6556686083450926) (lf 21274129) (lf 21274129)) (node (lf 53809) (lf 11291505739788) (lf 53809) (lf 53809))) (node (node (lf 11015690987656) (lf 12531146714164) (lf 11015690987656) (lf 11015690987656)) (node (lf 8527424342803602) (lf 34136414236) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 126615) (lf 33336421430) (lf 126615) (lf 126615)) (node (lf 201607) (lf 16789066016788) (lf 201607) (lf 201607)))) (node (node (node (lf 3359904261) (lf 206149) (lf 16793901000772) (lf 3359904261)) (node (lf 24607806119) (lf 6414020422152208) (lf 24607806119) (lf 24607806119)) (node (lf 104131) (lf 13769706606622) (lf 104131) (lf 104131)) (node (lf 124651) (lf 34150128718) (lf 124651) (lf 124651))) (node (node (lf 21378702987) (lf 26210220048) (lf 8317827772620838) (lf 21378702987)) (node (lf 6588487205) (lf 7262018771392528) (lf 6588487205) (lf 6588487205)) (node (lf 14649952781) (lf 7189592200469548) (lf 14649952781) (lf 14649952781)) (node (lf 65920747) (lf 7328538151626760) (lf 65920747) (lf 65920747))) (node (node (lf 11422411283) (lf 11979107884062) (lf 16386939738168) (lf 11422411283)) (node (lf 16378903745702) (lf 15418167161880) (lf 16378903745702) (lf 16378903745702)) (node (lf 15421268398224) (lf 17069319426094) (lf 15421268398224) (lf 15421268398224)) (node (lf 33484564181) (lf 8314800625960972) (lf 33484564181) (lf 33484564181))) (node (node (lf 19528687039508) (lf 14044993460278) (lf 19528687039508) (lf 19528687039508)) (node (lf 64318131) (lf 25818592284) (lf 64318131) (lf 64318131)) (node (lf 47691) (lf 14594347673658) (lf 47691) (lf 47691)) (node (lf 220433) (lf 6274932737073172) (lf 220433) (lf 220433))))) (node (node (node (node (lf 99975) (lf 198949) (lf 8319474624155668) (lf 99975)) (node (lf 30241275537) (lf 27431632972) (lf 30241275537) (lf 30241275537)) (node (lf 24608853655) (lf 33340038172) (lf 24608853655) (lf 24608853655)) (node (lf 128715) (lf 30117298248) (lf 128715) (lf 128715))) (node (node (lf 5921439234722948) (lf 211285) (lf 8596691142857764) (lf 5921439234722948)) (node (lf 14107824679) (lf 17063674395664) (lf 14107824679) (lf 14107824679)) (node (lf 27038279) (lf 34150104094) (lf 27038279) (lf 27038279)) (node (lf 61196965) (lf 16247765915668) (lf 61196965) (lf 61196965))) (node (node (lf 74257) (lf 26212317208) (lf 8601227433662506) (lf 74257)) (node (lf 31855040141) (lf 30104631320) (lf 31855040141) (lf 31855040141)) (node (lf 8318658068976836) (lf 7190416834196524) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29138479) (lf 8385993467518984) (lf 29138479) (lf 29138479))) (node (node (lf 8139287) (lf 30108894760) (lf 8139287) (lf 8139287)) (node (lf 25950510737) (lf 17070924277784) (lf 25950510737) (lf 25950510737)) (node (lf 8600134121530564) (lf 7260786652640308) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33485089513) (lf 8175025209238540) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 18106885) (lf 211245) (lf 22322114598) (lf 18106885)) (node (lf 85667) (lf 30117299784) (lf 85667) (lf 85667)) (node (lf 11056284949046298) (lf 6556134180149278) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 48671) (lf 66699456) (lf 48671) (lf 48671))) (node (node (lf 40705675) (lf 207763) (lf 8597240898675748) (lf 40705675)) (node (lf 31317118601) (lf 7048850952969232) (lf 31317118601) (lf 31317118601)) (node (lf 31325523653) (lf 15417366046760) (lf 31325523653) (lf 31325523653)) (node (lf 62770855) (lf 16247770109988) (lf 62770855) (lf 62770855))) (node (node (lf 28089589389) (lf 14590446446616) (lf 16241447173168) (lf 28089589389)) (node (lf 6589009423) (lf 17065018675224) (lf 6589009423) (lf 6589009423)) (node (lf 32132402831) (lf 17482172635180) (lf 32132402831) (lf 32132402831)) (node (lf 56937) (lf 8313288797461516) (lf 56937) (lf 56937))) (node (node (lf 9855475836790792) (lf 12805219316782) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5516420955310679586) (lf 25813864476) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 114393) (lf 17482443168820) (lf 114393) (lf 114393)) (node (lf 63093) (lf 6274107298039822) (lf 63093) (lf 63093)))) (node (node (node (lf 37556871) (lf 205113) (lf 16791485081650) (lf 37556871)) (node (lf 6345029317903492) (lf 30120445524) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 50423980) (lf 17066630866974) (lf 50423980) (lf 50423980)) (node (lf 54887) (lf 17070132599884) (lf 54887) (lf 54887))) (node (node (lf 27552717445) (lf 215971) (lf 8315628749348902) (lf 27552717445)) (node (lf 5372023466279846922) (lf 17479749366800) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20747787) (lf 17069317853224) (lf 20747787) (lf 20747787)) (node (lf 17073763356840) (lf 16797529598002) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 28097987217) (lf 50415132) (lf 8319478650687538) (lf 28097987217)) (node (lf 5444222897855681550) (lf 6556683130660888) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 21271057) (lf 7471617203530798) (lf 21271057) (lf 21271057)) (node (lf 30729779) (lf 13490529011724) (lf 30729779) (lf 30729779))) (node (node (lf 14864921995400) (lf 14044992935988) (lf 14864921995400) (lf 14864921995400)) (node (lf 15718443571) (lf 30110407708) (lf 15718443571) (lf 15718443571)) (node (lf 23374361) (lf 17069858396214) (lf 23374361) (lf 23374361)) (node (lf 206083) (lf 11289873106964) (lf 206083) (lf 206083)))) (node (node (node (lf 9808654857) (lf 214345) (lf 16386952846444) (lf 9808654857)) (node (lf 31052357287) (lf 15413601644560) (lf 31052357287) (lf 31052357287)) (node (lf 5840189336398889988) (lf 30115183646) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 34156423252) (lf 124579) (lf 124579))) (node (node (lf 23526186631) (lf 13423689620496) (lf 12117461196842) (lf 23526186631)) (node (lf 14641550885) (lf 15420849429520) (lf 14641550885) (lf 14641550885)) (node (lf 5984586550283113484) (lf 17478146087980) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61707947) (lf 16239307053064) (lf 61707947) (lf 61707947))) (node (node (lf 11416119813) (lf 13425303909406) (lf 8317831799152708) (lf 11416119813)) (node (lf 16378768215182) (lf 14044582942744) (lf 16378768215182) (lf 16378768215182)) (node (lf 109267) (lf 17482173159470) (lf 109267) (lf 109267)) (node (lf 33484548789) (lf 6204150601765900) (lf 33484548789) (lf 33484548789))) (node (node (lf 81439) (lf 30115982390) (lf 81439) (lf 81439)) (node (lf 64318117) (lf 33334785052) (lf 64318117) (lf 64318117)) (node (lf 42571) (lf 15420055130170) (lf 42571) (lf 42571)) (node (lf 214297) (lf 8315626333429780) (lf 214297) (lf 214297))))) (node (node (node (node (lf 83603) (lf 197927) (lf 8601224480872468) (lf 83603)) (node (lf 30249665177) (lf 28505374804) (lf 30249665177) (lf 30249665177)) (node (lf 33065624726) (lf 34146920476) (lf 33065624726) (lf 33065624726)) (node (lf 113245) (lf 14595959859276) (lf 113245) (lf 113245))) (node (node (lf 7048439728771718) (lf 218453) (lf 6908253586874404) (lf 7048439728771718)) (node (lf 7661177353) (lf 17477333438480) (lf 7661177353) (lf 7661177353)) (node (lf 60661447) (lf 13217269045288) (lf 60661447) (lf 60661447)) (node (lf 64342725) (lf 41985598) (lf 64342725) (lf 64342725))) (node (node (lf 6581132809) (lf 11841667356696) (lf 8175030041076784) (lf 6581132809)) (node (lf 62218925) (lf 6132958833949720) (lf 62218925) (lf 62218925)) (node (lf 8318657665534092) (lf 17067439846444) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34288291535) (lf 15961199505416) (lf 34288291535) (lf 34288291535))) (node (node (lf 41759383) (lf 14041901471788) (lf 41759383) (lf 41759383)) (node (lf 25950507665) (lf 34156392472) (lf 25950507665) (lf 25950507665)) (node (lf 8600133718083732) (lf 13769712373812) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33484826840) (lf 16236615331852) (lf 33484826840) (lf 33484826840)))) (node (node (node (lf 51712645) (lf 198961) (lf 12117486886954) (lf 51712645)) (node (lf 7125357093) (lf 14595952257100) (lf 7125357093) (lf 7125357093)) (node (lf 49112731) (lf 15416289679390) (lf 49112731) (lf 49112731)) (node (lf 114335) (lf 17069863114824) (lf 114335) (lf 114335))) (node (node (lf 53302923) (lf 207203) (lf 16239836557348) (lf 53302923)) (node (lf 31319216777) (lf 15417359755280) (lf 31319216777) (lf 31319216777)) (node (lf 31329718981) (lf 15417634483240) (lf 31329718981) (lf 31329718981)) (node (lf 27562537) (lf 29974101030) (lf 27562537) (lf 27562537))) (node (node (lf 23798817423) (lf 33337192472) (lf 8388197859500080) (lf 23798817423)) (node (lf 14911036943) (lf 6556133374842904) (lf 14911036943) (lf 14911036943)) (node (lf 8389164252630158) (lf 17482441071660) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 56881) (lf 5991532539160588) (lf 56881) (lf 56881))) (node (node (lf 9857679021583368) (lf 13770113454126) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 24609384083) (lf 12530044393500) (lf 24609384083) (lf 24609384083)) (node (lf 108231) (lf 33344809012) (lf 108231) (lf 108231)) (node (lf 34291445487) (lf 8597237945885710) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 39657095) (lf 219451) (lf 31717382200) (lf 39657095)) (node (lf 8034429470852228) (lf 65126563) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8470158879) (lf 15417631861790) (lf 8470158879) (lf 8470158879)) (node (lf 120549) (lf 17483254769740) (lf 120549) (lf 120549))) (node (node (lf 14041896524426) (lf 212349) (lf 22296424486) (lf 14041896524426)) (node (lf 31590275755) (lf 30115176464) (lf 31590275755) (lf 31590275755)) (node (lf 53843595) (lf 15421661030440) (lf 53843595) (lf 53843595)) (node (lf 28628523) (lf 32002333758) (lf 28628523) (lf 28628523))) (node (node (lf 13380115) (lf 27700010012) (lf 8601228507404338) (lf 13380115)) (node (lf 23802498703) (lf 17478946154520) (lf 23802498703) (lf 23802498703)) (node (lf 28105872017) (lf 15418172929070) (lf 28105872017) (lf 28105872017)) (node (lf 64874163) (lf 16789063919628) (lf 64874163) (lf 64874163))) (node (node (lf 41760403) (lf 30115981364) (lf 41760403) (lf 41760403)) (node (lf 7664323093) (lf 30111983644) (lf 7664323093) (lf 7664323093)) (node (lf 65385173) (lf 17482443693110) (lf 65385173) (lf 65385173)) (node (lf 206089) (lf 8385170444404756) (lf 206089) (lf 206089)))) (node (node (node (lf 27015844487) (lf 203083) (lf 6274247689784356) (lf 27015844487)) (node (lf 8104385361822854) (lf 11976528377872) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 27567426181) (lf 17069315231774) (lf 27567426181) (lf 27567426181)) (node (lf 30724709) (lf 15352396292104) (lf 30724709) (lf 30724709))) (node (node (lf 27829019279) (lf 13425300239376) (lf 12254898578474) (lf 27829019279)) (node (lf 14642600461) (lf 17070922180624) (lf 14642600461) (lf 14642600461)) (node (lf 28105348749) (lf 7471479496140844) (lf 28105348749) (lf 28105348749)) (node (lf 28613165) (lf 6203875186985992) (lf 28613165) (lf 28613165))) (node (node (lf 28635900563) (lf 14044987168798) (lf 8390126299830352) (lf 28635900563)) (node (lf 12869161) (lf 33336406040) (lf 12869161) (lf 12869161)) (node (lf 109141) (lf 17070930044974) (lf 109141) (lf 109141)) (node (lf 16868812368052) (lf 6907838048785420) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 10069198377856014) (lf 26222883898) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 93751) (lf 28504533020) (lf 93751) (lf 93751)) (node (lf 63003) (lf 17482176305210) (lf 63003) (lf 63003)) (node (lf 211229) (lf 12251947361300) (lf 211229) (lf 211229)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169905a4178f963e7904212a9e061589e5634081a63a389ca26844ab23384ce3278d4a35581a633d9e5e2778dce796427f11a863278e8612777827e1e887aa8f287c612a9e327869e62142855e15d8eba1188d427819e5612f8d520058086353879677388661ff9e461a684ce900904246d905d09fde4609fa41215784aa905a409904c55e12a863211a84621199e1a78c86b290684b632e8cbe13e877a904641b003801213f8cce173641715784aa18c846a219a40e78686b290485c632f801212d640f21aa40d904c6b217244ab18ca3e6792846a12c84aa12b640b78ea40a200a40f1f59e31902c61218c827e157a3e6792a40a1f59dde7988b0a3459e323ab876a42191a33e591a23b6640b09f855e901c6328f6c46a350869f1fb84b109fc612777863278e846a781845e09f9e623509e4620287ee12c84be142857600480160219e567738d521a7869a13390423e7905e422a402786876a8f69e311dac2be1da640305385b636d8dbe3849e591a6c6821a69e191a7c8663539e3221a9e1a1748dda3799e5a3979e5d1a6c6561a7869a8ee63ff217908646c90a58fede1a8fccdda384427f7819e3a09fa3c72029e45681e3ee3f159ff2358096351891d461ce6e79750af3378e11252cdda174427f78186127779e3a09f850a15d9e5633f8d522528afe2c29e4a235809635189222518d824618faa42b885d252de0618ca3c678c846a2529e4a0258d461f584bd252c612777806a23888ce09f85767958d5218c8cfe142845e8fc8f9640f84ce67f90aa3e790d625288ed67fc85e78e494b18ca3c678c8eca1849cfa2529e5a37e87d668199fe8fdcbbe2ce494b34e8e123738dda25263f32338cfe8fd427f1849dde18ca3e679288ce345806a2c2a3f2795827e40f8f968fdd0d223c89ca37d89a33869e5909fde3a14b8d5211784ce26886560299dda09f87418fcc6328f19e3211a8d2e1f584b18fbd1b241663eb3768e158f1c45e1849dde18c9e3a0af8eae20187724218f96468a3c68f99e4a3458b0a3b663c778e88061178eae1849dde0af87724218f96429850a217461318c846a02386127968d3a6c4c7ea12f59fb41091b642246131fa8611290c80279146132909dce023863278e846a12f84ae3308d46350855e7989e061849e1a67e87ae78c82ce8c583220c483462f083aa23188ad67ed9fa6c481b60a5c29677a5b130579dda1a18dfa67359fb37c872a06d81c600c816a0c88c6228b461318c846a023a31a12b8a427738166173872a1844a4337c808e18c846a0618a4278687ea12f84ae8f28cc234b8d46350855e7928a36277a3c678e9b5e7819e322019b123c588422de8f4145dc0221734a4317c87ea0618df2023863278e846a12f84ae3308d2e3518d421579e4a79889de28d99fa69a87ae78ca3163c58f422de884528dca423038a35353ceba1e644ab0239dde0219dce012801600488ce11a8cbe3308cfa34b8d3a35084aa7959e5a79889de2c288f24348f9640f905a45d8d4e786846236f814e17c85b221988a9353c5ce19586ba1ad86b27979dda7818dba35380a61178cb61368eae1ff879678c63e711a809635184b58f8d1aa40d427f09f9de98f7cdee05f85d18f6ceba8f5c87a1e663cb8f29dde8f4de3a1ea87c678c9e6221ea3cf3508eba1e6801612f63cb02384be3308d4278e9e621eb9e328f1c87a0b387994cfd33e12f8d3a8f0ce8e79641a73f190d206982f223c517b3e9917a32d63bf19b86728eeddda79781728edcde617363b31e387920058cc212f4e1b3868cbe388630f18f8e1171dcfce573d1d6405422734a8da1088c2220088225572d5ce2ab8aa257255cf71d95ca2a395cd71dcaaa2a79c758c2e30e8c263af5608ed657f630f8c38e628c1630b8c3a309577d5825ae80e66d355cb5778a9657263ab0288d5213463a76528d7e695630f3a18e6e8c363a3163858234b8da1794c17237685d543cd19e43c5e177819e221969e1936ccc722f18ad2323494b36c868a797894a7944db3786894a7854daf36c8cba36b639f31c8aee2ed8ba18e6cc722f28c9125fcc722ac89b629d4613059861206d496f25f896e2e863973798e518e4cf663d88cf58e3e332106a38b0f08045268cd5213549972688b7226563872358b2a34f89258e0cde23778c398dfcbd60e9637b2f583a98ddd1c244c63730f081818dbcc4a2c483da8dad1368d9d1ae40149e726a89e58d8c43e5d2635f2f18c722aea35a3038c898d6c93231c8aba29d63573d78f898d4cc722b18c5e322634f3d78ec21e65dff77f9e1e14b9e258d2cde61754e5b3348cde3b08e523e44e573968cce395634740591d63f963432f683a98cfc3b621b633b37b8c390ebe336174888a30e439f0eb8b7a0e76337221817a17463330d283be106632f1b585058cacd2636853c70f1840d4f0d3c64f08cf58c9d6fe6e788526d163230cd83f58c7de5e7968e6a7884163058816a30e631b3398cbe02384bd8c5c2ce1e56313116848d) (ReplayFast.packedGroup 6 0x1509e39184c0ce14044673aea31509fcf3a2dd8f49069c1a609f9e2238886110ebc3ce0f28045069c6121429e3a7819e4620281a609f8466786846278583ae1338d0a40f49a300185ad0ebde3a781a3c6268827e1199e1a78883ae0539dce192a4150ebc46609f9e167868462184850a0eb8cae16b905a3e590a678e81a621749a37818cae184827e78e84667859e1a11883ae14281a62688086773814e16b9e46416880a34249a311a861209f858e34b84be32b84667859e1a11883ae268a40e16a49a378e89a2184850a069905a342cf96429885d268de3a8f19e0519acdc279744671199e45127cdda8c744672689e3a184850a09f9e2211a84663e5903e1279e06117866a2028a1e13384ca35580a68ee449f342816605c849d342c6121589e56268827e788846a3a38e767969e5e37686ce173449f77386121589e5626883ae09f9e2277682ba19d82363429541119d07e11983ae184850a09f9e2205981727739dda19d82361c5446709f8eda8f9907e184846612789a20eb850a09f9e2211a85ce19587168c7822e1b481b677682367734edb184846612889a28fc4467268827e11a84663b68d2e12f80864cf86d28fca31d4cfddce0eb81a609f9e2277682ba08d95453b6c466184827e7889e561638d0b1b38e767974467268861209f846a1199e061589e5634285ce376a3e5342c9a20eb8d09388c5623a79e55268c27e2684d0b00481664cf4a433e68009119c3ae069827e788846a8ef99cd0ebde3a09f9e220eb8d3a79685e67868cbe176846a17f9dce05985d2791a42a78c88663509e62184850a0698466200a3fd287c656117880a13384ca35580a679786d277644671198eae290876d0ebc5da09f9e226c49dde287804a016806a7739e4a3429e5a17983ae7864d0b2898e210ebc27e11a9cfa73f81660708a260eb4a1f1769b12777827e788846a2879e5a17f85e67739e1a021816612f81c21f59e321fb9e62059827e11a9cfa73f8d0a2c2a3e9342c9ca7968d0a05981a609f846a73e9cfe3b6a3c28fade4a0ebca2228183ae8f9cde68c74a1f1769b1277781a611a8a1e773808612f87ee1f59e6278ca3e638889ca2899e4a3458eda8f063e72bf8b0a79288d6249ca2624963c32338d162c288f16c4c46a0239b11287c5da09f9e22178a3f9280ca1e2808c39184c1a609f9e2211a8612176a3e679288ce8fa84b612c804a021808e7739dde17885fe7869e5a9028dda1fb9e327988e1e3458b0a8f063eb18485da8f99e4a23381a609f9e2233e8d3a3509e5a79885fe1799dce786808691181661fa87d67779e320708b0a01aa3c32728eda23c4ffb0df8fb33ec8ff9469cc2e28e51a30318ba1436c8d62494fab0338ba11a7cd5a36a46131a79e6209f9e2211a9cfa8f087ea7779e3a184808619084b68f98d2e7929e562c2854e650a3f665246138f087d678c87ea777869e79881a6773805a910a3e679288ce3458b0a3b688f227286122779e5a34ea3e9184ddce910a3e6792869e7988d168f087ea7778b0a06987d678c8eae7868612468a3c21f59e32119827e788905a90384a93b6ceae4368faa4698ed9910e3c21fa9dde1f59e320af869e7988eae11981a6186864678686127968dbe05385ae4188fa64238776903e40e79163c309f9e228f0a441911c46a021864212b64431a79e6290d9e4a34588ce11a84b212e861a1908646012808e78686127739e5a77784620538dbe2778b0a16b88f241691b243449a318889a190fc0c213f643b46d9081907de5e77681728d263d713d84fa0088cce1754d4b3599e551a7cd4211a8d4a1a74613786827e7889e1619886120309dd9184de1a09f9e2211a8656785866613f8d6e79741a718481a621987a211a8d4a78ea41e78ca3ce79887c68f563cf11aa3cd8f5ddde02382ce12f8cc21e663b311aa3b18f4d1b240f46131189e1a186846678c846278687a211aa3d2777808e0b384be330a3d5069c7a2069846a1848d3a19184b190dc46a0258d4612e643334288ce01889de3b588f1069c1a678c9e3a352a41d90bcfa6411533f11a84be3519e4a34e9e5a09f9e227738a36277933d907c7a211a87aa1eb9dde798808e35084bd2c7cb1e2ca8ba22658a6f23680c629b8d6a25041a71e8827e788846a0699dde023a41e12fa3c334b8d3a8f09e5590ac5e6909c87a786642336f85a9907de3a1869e1a17681a677782ce023850a1e8827e78886421919dce7969e460c4814e1978362169905a3e590a63a39e561589e062028861906cdd23758c39905ce967964613796827e18444f333d804613c8cf60118f2a904c35a21141a70699e1a186a3d311a87a28f4640b0219dce004827e788846a17f9e5a252c87a25241a71e881a61ff8d4a8f29e621f19e398f2c46a3508eba12f80161e541a70698d4b09f8646268de5a184ce9678841a778e87c60699e6112ac14e17885a5069c50a1e8827e788846a3508eba12f801e01280860259dce792814e17888ce791865e)) (q (ReplayFast.packedGroup 6 0x42087164299e1a3b09dda1b5885d3b0c22e12aa44a119903a45b90de40b91b241681c67888f9e11d81a677d845a73e9cfe05485ae36f9e5a19381be2728a2a2899e4a5a081b600c81623b0879d5a0c1a677d806e12a847600580821e39dde1f7a3c279850a712a81c611d86ce4cf4ebf07184aa11d90a61958ebe78686ca1b39dda3479dce4cfd0aa8c74d1f12aa44a78e81a677d81c6788853634750ab376816618b85d13afde3a0718ebe78850a70719e221279e1a78e8ebf0699df6177853612aa44a913846519dd936654889e657449f78e81c678884aa91281a677d853619d8e5a776849e0599dce347c5f608d84663478715127c4aa07184768d2849e1754e5b12a81c611d8172794a34a8c74d1f90e903119dc4aa0719e2211d867a19da41d12ac4aa9094863359a45d12ade460719e2219781a677d85de78e886614d845a73e9cfe220887e218846640b903246c91b6416908212aa4221c59dce796822e282864e06f48630719e220699df61779e3a14d845a73e9cfe1e887be1f09dde798933e218848e40b91b241684aa90885aa7739e5a36d8a0a1938a0334c8e1d218c1a677d9cfa73f8a01217de2239f9e5d119de3a0699df60719e2214da462218429711da3b9071e45a119a40e773885e0699df673e9cfe21e888221f9e1a17b9e5a282829606fc1be00481c5119ddea1194b1f11d8cd23af8e5a14189b603080ce29d469b3338e11119de462179e3a11d81a677d9cfa73f84661a69a1264f885620285425a09e066919e562f68d6614080ce0328ba23c39a4920ccbda0e9469b91684662179e3a0699df673f888264f851278188323e19a49119e45a2199e462179e3a11d81a677d845a73e9cfe142a4667868466781880a1a690a646c902e684877a21887be1f09dde798933e220887e1238a033478d127929e5a0248a028e148630699df6116848a1218d1a4cf9e61119c50a9199e1a916886678e84760699df6116856a7958d06218865613786c27978dc216a906246a903612287a21ef87c2777846679848630699df67958d069199e1a9169e462179e3a1169cfa73fa46a1ff87861de882e20c99f267587be1f0868e1a49dde7989dda797933e2c7848e40c91b642a88620d8831991ade4611da46a1418d6e7978692675646b79180c2776868e675646721ea45945dcd6e37991761415deb2319de9916c85e9169de9918c1a677d845a1f787da7989dde3468066124645f0308505916c8c622950af33090ad915cd22359856a369644b78e81a677d87be1f09dde7988d4b11da455342cd3e3bd4ca3370869605485ad217cd0a3289e0691280c21af8d4a21764531af8d6615aa43d352de3a11d81a677d850a1508d4a13f485f1839e1a18e9dce05381a677d805e18f9e5a36f8d123289e0691286be1769e3a11d845a123902e40c91b246d905a42a85b22199e4622c86927978d6e90f856a795a4529168d4e79887c2217645b78e87a2217645378e81a677d82ce77787be914644b1839e1a7768d0a1a39e45342c60e3429e19328c60e9169e191a1c0a61a1845a32884d23278cae122a4169124ca3116903e41091b246d902e417848a328a449916de461a08d0b17681a677d845a18f863a7968d0a77364570b387e635364531168d06122a44f217903246d90a9912c1521a185ad911cc5a2cd64430699df61ac9e067918512287643332b84d990ac0920c848f323389de23c4a0730e816228181c1905e3ee40b640f0699df617aa425282ca0a28a8c39342cdbe0538d0a8fb85ad902c2ce8ffc0820c463fb24e80458fac8ce2c288ed8f9c4763338cde14180261e74f9f11d86563e7a3bb00880321418cd21e74f9f19584768ee850600980c21e79dda33786623e763bb1958cce35b85d67978666786494b11d81a677d85da17d85de17e9dce7869e5a05989494cfc1a677d804a01b80667929dde2ca82ce0c8492734c81a677d804a01b80660179e4a7779dce2358b2a24950a7416903e16a85a632b80061344fa70699df617685de1749e193e7c5d67864d0b05381a677d805e116902e34285ae3288dbe8c49e5a18fa3f9342d0623e9908e3429e064178f9e410902e0699df60179e460699df611690a68c48c9e133880a78e50a70699df641fc51278e4f972ee8ba1342d0d240b81a677d805e7918d0a7958d663e59e3241f87a2429a3124cf9e4a8f99e5a8ee9e4a1428eba8fa63fb788a3f714d9e398facd222338daa25188ee2bf8efd8f9c8ce0699df640b805e8c4850a43489de90c88ea79889468f1cd2636a533f1e881a677d933e7989e3a1ef9dde0b3a3bf0248b2a0c8533f069933e77d63bb798933f1f09e39429c7a20699df633e8d1a3479e627928eba3bf8b2a78e87be777507f359846e0699df61169cfa73f84961218cfa3468d1e1429e627928da636a8f2e25b882e03285013e5d02e0699df6017845a21a8eda1258ca63d2c76e3cec80278e4edb0699df6388c7a678e4d0b40b81a677d805e341a312) (ReplayFast.packedGroup 6 0x45c9025169d1c240044db0d184d33c9883d133c3de132d0164758ffd12ac33e4f1449f3c384933bb848f2ef8f3d122c92a25644870f0840d120cc6223d8b31116c1661b3a3b5071cd7635c8ba1069cde639341473d780673c98f85012c46e35d8611001ccde33982d21e640030719e320699df61169cfa73f8002788800601285da17785fa17d9e1a7969dce11c8dda42a81668cd888a282829677780661ec82be0518482124902e46c90861dd8eae2809e61120dcfe73e800278881a677d804a17e9e5a1779e1a1768472376a33617d9dce42a888a2828cfa38741470009e220699df601285fa796853a79585da73f9cfa1779e1a11c8dda8cd85f677390aa2228a0a051429702081c1029d1723fd404b02980060009e2279186560719e320699df678e880214d804a40b823746c90c223040a70718eda78c406f34f8b2a3c040070009e220699df68fd800278881c678c80a677381a677d85f601b80027889e460719e3221a9e1a00186ca77680a6773823605281a677d805e17d86ce797903646a8fca068a31e39d89ca376862a79581473488e15029de460719e3221a9e1a00186ce11c8866000933d001de460719e3221a9e1a11c88660009e2219581a677d845a7818812143800677686d27978d56133903e46c902e0299dce42a9e5a34485fa0a540a70699df617d84d278e40070009e220699df6781850e0719e32791881221a9e1a219865611681ca02986ea1328de640f904246c91b640b8f9a001804a1d78146773805e052848e32a8009051c4720598626174400711c81a677d85f63e98166773400379186560719e320699df6116814679887b63468eae001886a78686b61ac86ba7769e0679780a62048d56136903e41091b246d902e4228772000907e12440070719e320519e623ab81a677d87b679186561168482786800678186be1229dda05485b641891aa4238f49001c48278681c678c81467988eae0699df61ed9e46195845a204876e424918e41290661219dda1b19e5e3708d56001448705480a690c85b5120c1c678c81467988eae0699df61ed9e46195845a1ad86b21ae9dda7819e5e20480a6355876e67e84d9051c1a677d84aa0518cfa3449e5a12086168fc448312a814679186560719e320699df6786886a1279dda1af9e06121881241891aa120448779181c678c886a0699df612a81463419e563449e5a327865611685aa17a848677344833298c9e116904642384ce120876d127de460719e32786886a0699df612a8656116815216d906241791aa46d9e3a41190c612744ab79186560719e320699df61168db632b848a78188121a19e5e1ae86c612a9e1a7769e5a21a80a60548d32136904246d905e16985da384468736d8dc236e9e1a796861619acd32384448b1ac86c219a9e19051de460719e320518f3a79186560719e320699df6116848a79786ba1b086c67869e06776886a029815216d906246a904641f84c9122ccb279186560719e320699df61168d5678186b21af9e1a776886a05485b641891aa4238e221db41470519e5a12a848a79744ab79186560719e320699df611686ba1b086c67869e0677684aa20480a6418a42e13644d30719e320699df61e9851201244ab116886a17ba421127de4619581c678c88029109e1a21a88c1122c1463989e59051c48a795814678186c2461414779181c678c8d321229e56249863e8fc9e1a21a86560699df6116881214684ce40f904246c91b640b905e124a40216d87b277381460549dde7768082125c26a06d448b34c892679186560719e320699df6116863e3848dda786886a1219dce17aa40241891aa40d8e22125448718f8d323848dce3748dda3398cce38681c673e9cfe2898a2a0588486781a45615a8f2e3cc8daa2648b9a033883e140448779181c678c9e1a21a86560699df611684c220486ee09a81b60209dde1ec876a424918e4129066001c4da00185b5119c64e22b42970719e320699df601287b6798845a12389268c7406f388804b0699df61168486122804a01b80660178d123469e4a7779dce7969e62289a385071de4612786560a59e0612aa44a252846640b91b2416903e78e81a677d81c67888536116880a28784ce1329e1a32b89a1127c1a6071829616084aa912894a78e9df678885361279e1619d449f1278e5a776449f0a59e0612aa44a252846640b91b240f9e3a0699df60719e2214d8476116866e1a180a678684d23559e5e8d281663479dcd0a5de4612aa44a252846640c91b6420902e46c905a78e81a677d81c6788853611d845a3af87fe3e787160a59dce08d9dda12786d61b29e5e7868dc205385ad127c0c2218859213d429778e81a677d81c6788853612a8ebe1ff8f9e252a44a119903246d90821c5822e40b91b241684761169cfe217849e8f9829678686761648d662188506776800e0098ca21e79e5e3938b1e06e494b071894a788485f0719e2212a8ebe1ff8f9e78ea44a0699df614d846640c91b6))) (q (q (ReplayFast.packedGroup 6 0xfccc6e0fc43ff31b83fd295cc6a2954a4b31a8a49294cc6a294510f45c9149403d17240350f745c90f5002d1aa0024fbb46a8fb9290d1b629050d746d90d5441d19e443507346790713f6d19e3f64fb746b8fb502ad1ae02a509746b90953f8d1c23f850ff4709105438d1d643f42c347582c142cd1d642c50cb43290e13efd16e3ef4cb745f8cb5300d16a30051534588c01453d15e300514b4598c0143fd1563004fe34568c012d9d1522d94fb74538b653e8d14a2d949b343f89b10b0cfe20b040ab3ed80a9002cfa200244d711784d590ec3360fdcc6e0fd643300c87992cbcbba3188b2d90bc33e103471731e871541fcc7241f5e5f2f69e5d121cc7e121642711ba43d116c4721164d4f11d8d4d8f3c7e28f363cb1f8a3c98d5cc7a8d5634f11da34d8d2c4728d244bf11a84bd12ec46a12e49172358915248c8d62484ec72bd8ec58cdc4728cd42d72be82d512cc46a12c44b711a84b512bc46a12b450311b8501141c46e14145c711c85c5325cc723254c9331c8c91323cc723234c8b31c8c8913fc46e13f44fb11b84f913dc46e13d4b3f2bb8b3d2cccaee2cc4b3b2bb8b39271c8de271491b2358919247c8d62474a7731d8a75326cc7232649432368941175c47217545cb11c85c9174c47217445cf11c85cd29ecc7629e4a7331d8a7129fcc7629f4a8331d8a813e0cc7a3e04f8b31e8f891e6c4761e6479f11d879d1e5c4761e5478f11d878d1e4c4761e4631711da315908c3468d0441731f8415102cc7e102440f31f840d104cc7e1044f8f31e8f8d42ac47242a641f11ba4518f7c4728f763532f1a3518cccc7e8cc441b31f8419903cdf682f5e4b37d9e49900c3f22fe8a4d8fdcdf626a89e18fcc9b628e63e70a9813d1c5cf221c563c331d89322e863bb42d90198edc3a20ea82fa5974dbb31f8db925dc9762e863870d5883d8d9cbae0ec87730b98c561dc63473c38f458c8cc560ed83dd781ced6781511345c9111268c9a2441631f0d183a507aca0225541df07781ea0115e073159e050dbcfea0db44ab31c842612a5e6331b832e0fd508f11a908d43bcab628b50cf46b90ed404d0ce4045e5f3c58f4540dcc7e24c8abe40d406731f8065796c1ae0114b132b98b11794c1960f85e4b26a89ed791da7a2ae9a5578ed0ee46b8fd578cc92a2585e1b4468fcd64fcc5264f5e172f68f3d783cf463588ba1781c2f21dc5dff3c38f3d77ec2f20f74faf002916e3eb5df70cb837577ad5660659a6d051cc7a0515ddb048839d773cc6e22fa32173fc5a63f44ff343c8ff167ecc5267e513f45c913d3f7d0ce3f75cfb7999dfa1469e0d446d1d64464db701c81b50e0c47236d436f0e08b4e0db533f31c84264cf4b2f2bb8b2d684c1962a48255120caee120519b467919967ec1960fa59f32de8b9e3cf59d707d845544dcbae44d59530cf8c7e107840a0ea83a20779951657e1aa1559dfd654c2f6597507b4679079653c2e60f74b372bb8b35652cc560b890a63e983753fbc37231481963fba3660f642ff0c382fe011594731f83560f18419650c3b6429593f06583d964ec9b630e483b31c814520dc8362e78839346cc7e346593731c933d5d7ca620885683048a379597c10e03e8045208c822428c86e42890b747090b54f1cae62398b0d427d1d6427533f2f38c9146fce3646351b324a914747591462d9518f3c68f2233d51274679125461c0e60df51370b983751d7c75e65251330659eb53e1cc7e3d790863e150df1d4a33d2cdc30a2cd50c71f18371430cf163cf50a70b883dd424c0e60dc508f34b84b1422cc7e4f1475f1d7994d421cb8e2e793c5420caee911502b433902941fcc5e2b38c8d419d1ae3fb505f3c48f0a33d475f1d78f0e3cf8bca651505b31e840e30d8f85412cf5a3d58cf5411c0820c4903f00c81c13e4cc7a3d78f9140dc1fa29d50332bb8c622cd50272bb8b352cbc8f62cb50173488e11400c1860f84ff72bb8b2d3fac3de3e9c5a63fa4f9f0ec832e13383f53e6e3460dd41430d4893a2e8413f04f800e0504f4b3488da93cec6c22114edb38d8e4233d4ec33b88eea33d47732b987713afcf463498efd3abcdf63de4e5b2f683a1388cc7e0d5840d385cf063d146ef2f686ed341cc723414dbb0f081de10249272eb8ae62494db737685cd35dc2320f64d573c58356347c77a20f4d1b0d593c51d7c75e6508eee22a88626534d072ef8c5a3244cfb0ee8f5231b83361d488b621b90b6470901a0fd4cb324c899d32bd1c246f4cab1cb88c9329c7521f4475f1d7994d328ce1a327c1962c7cdf67ad4a1f2598a0344c89a347090e91dacbda1da494b46b9135249cb160dd88c344c91c23fa475f1d788633d7885f3c3877731e8f851d7d75e64e83b63128ae63b288a622a87f23ba875e5978bae0b987732c5876f44d91ae40183dd1d7cf0e2f68f461d799451dac4220cf83a11d7cc7a10f8c9a324839e2628c1236a87173568f811bbc3460e846870748259184caee3b9a38233d45ab) (ReplayFast.packedGroup 6 0x558832e0ec8c4a38681be69a81962aa8df693c9a4a7919f4d683c2e63128bca6839dea2eb82e631288623c399d3674a52e3cf5deb0cb83b22eb82e6312a6463869dea06f9a6e6928aaa37da4f269f9f4e2ae9a59683d54a559886298b954d674d12e45095ce404a32261b9a0e55383b20cb83f207499d1991cc5e8d48c8a6968a862ac80e669fa64324aa52598de6223ff65ef1c9a5ed98cc08606d517b05c804526cd17a26c65db9769a8d980c70209665db6a0968e98ca5da4a4a6363c5935a4d5987e0d588466a488623e3806668e8d6e30d904a0ed841a1dc86d69098eca980663f2988add98de6329769292691987e687842a557a63e98d9a3998fc3320b98c4a0eda3221dc90063b2906625291360dc8b1221580d203988e21d7a38e694663398c9a8d98ecde61b385cd98cda824a4a5da5a39a4698c9a9298e8f160cb82e60ec87763e38f564d6935668e8ebe8c88b7a2f4877240188466948eca4198d6e09f83729778d9603b875d98ec3b278188926805a438c89a4198ce63298dc8626a4663368782e63129a3a98bc8b63e7662b9388a555e4c85224957873038c890ddc8520dd577f2378c39585c1da0fc54fb2388a314a4da465e596165e484325d0844253ea62a5df979a31192924a38bca3c58f3e3d18eca3498d7a98b9786361a5de5e7662f2eb832e2ab80e692e88e65e28c5e3228ab2946978d98ad79a31196162eb8ae65d08c6e53e8bca5e78f0e21897823d483ba951901a8dd8fe277f8f463b28b0e98b97862ab80e698a662f8d48d9e386978a06f875e37d89d62159f3d98acbca3c3886277f8f465e08eca35ea54692e901e23990ce5e28962317892a3228ab25e36603365827d3afcf269878ebe77f5a331c081ce09659d3980a5466749a32989ce463e36623573a545987cf16986ddfe3d187763e38eea985cd5a41266132e78419983d24248fa60b3c3a6071dd8f8e77f8f463d68f563568d2633d660322f81ce0ff65ff4128f8197ec3ba97dc8ba0fe65f302184bd366c7261378585363cd8e3668cf597bc4de16365eb1b58e51950c1d29508a51979cd9e3d165e307483f1977d04a1dd65db6a08bae5a365d738f8e3233d5a4b2aa89aa07483f2406902243f912627b8e622945a476919a4a3c387763d788a5974c0460f0820610265cf0ec83f5972c9422e865c72c3a48a27d65c32399ead96fcf5243865bb3ff95ce446a54f95383f196dda1239a89ed96ccd268caa5af3348ef596acd3e24565a726f8a3d968c15e06d659f0d183a9966c93229c65972fd89ed8e5c6d28e5659326a90e1963c08a246658b2e783a1961cc3228e658334f8921400d00228f657f24aa44907cc1f2011657b2488d3628e6577106a573080820a011514b030914945cc92a45c656f047839d95acf0e3e0656704783a9958cb722e683a5957cd9633d655b04aa37d955cb9e0ea65530cf83a9953cb5e293654b238a38d951c8b60eea439950cbfa0fc653f24c8ad9475cbb6475653b02d858594dcc5e8e665332e58a81328c1be3284a1f2398c422878b1194bceca2c5652b022891d949c32e0748372948d06692d651f2e7840d946c92a074a51a92d64639188b15946d0ce25865170baa46294365132f18c91943cc460ba8ed62c544d30d584d1942cc2e28f650701f8131940cf263e064ff27ba4fb441900993dc0ae04c5173074917193ccbb223982e69238bfa45964ef04ca4eb0098311939cf5e1dd64e34499021937c1ca09464db28b808a24864d702081b5934c9ba33d47833c787823b164cf2d990f225864cb2fe89f1931c3c610664c301d813192fc0320c464bb2598a032808b0d92dd01e448917129ae38229a89c592cc9be28c64af24a8a4d92ac07e24664a734c8f41928c9ba30e649f05781c1467c35a467649b2f28c89925c32e0ec83f1924c4ca0fc648f2398b12278a48b441913907acc4223981ea2c449a325589a227864870d28045920c8e6836647f34f891d91ec9b629c4f0338b8a553becf023308ef991dcbca32664732fe8a4d32dcfae32d646f3c9877591acbc6322646734a891d292ce5e29264632308371917c4de1ba64131378845139c4e6904645b05981c1915cc5a2ed8c89914cde6174644f0258d4612f644b26a8a49911c77a20d64434468a4990fcbbe09f8ff64098d968ed64033fd90260c3891d8f5cb963d163b7024891d8eac4de20d638f2f48d9e2668b963d049fb27e8c398dbcc5e322636336789958cbcd2a245630f3c58f41475cc5a32451c301d807e2cc51b702e8ba146bc90a3fd51ab0238b39467c34e011517f2a38df645dc9e2292911a44046133b7861145ccc6a900516f2f0a3b53e7cc6e3e7516b31fa38d459cae68db50a731590a5050cc7e0504d0f11ca3d523ccd0e23c516311c9175457cdd28c3515b14ca3a9455c4268d843fb31b83f9452c46e8cb45af11885ad16cc46216c45b711885b523ac8ce23a48ef23388ed293cc6a2934b172b98b152c3cae62c3440331b8401)) (q (ReplayFast.packedGroup 6 0x1429db27588512150853e740664b35b84f975fc0c213d5ac76b181d255a5d037409d7d762c07604d5d7b02d84fd740c4fa13d8d6602d9d0119cc67275e5d2702d9d1b35984fd372cdca74686a67624dcb1a4868e7494dc73718dca9928f799ddc8b66fa664f35b84fd75edd8a1989d2519ccc7631f8656199867219f9d7a74680c20578229381ce0633d634b05ca3498c4cd6e9094b632f68f45207c2f2993481b2078b6220646cb05c86ca1734053014a31197acdce35b8a6297a6773017a3119dbc6d2173643b3d488b631583b290e901a16990b632b83e221c85f23de676b2f3843a41f547f520947e01167672f3843e0e8667710aa6758a6ceba1e560137eda01285d87b28a666df10188c9098c072098a6dd800c7be1eaa1317eddfb680087be8575fb71e987aa7ed67639d887be1eaa1659d8e17e1eca29d9d7ca8e2a59c790e2cdce383413b02c838a04e675b2428a2d9d5c98234a807e24865c72eaa5c59d4cd22929416f0b2816e011491f01f8d2a260891d59be752213885259b67535ae885665c674f1ae85cd880d3ee505a2024e4674b006803606d61d322c84c6874413b01d813909ac26a0a78a7568bc03a00781c15e0d54e5e0819668b67470e4812d9d0c422103673f065825d5f8cab232255a335084b1541d50606781925685507541819a5f8673b02184ad9cddb3a22d98ad9ccc366097672f22d88b2622672b1b3a7159c9c162935672388ca24e21aa1e9867e12e86785e6853671f7b9a19e17fa14d9c6c6ba9c563df8f78de68cd8c399c5cde617267130448102011670f22c84c681c670b82c87a6815457315c84ad9a1d8ae9a198c19c1db7e70687526f367039c0a70617b85ea7cc670785985f27b36703881a11a1809ef19bee6fa9c0a242177a1659c0c5e617ba1319bfc0320c866fb881a1e617ea1199bdc1629aa81b59bcc47e8a8c84e8545fab8a8a6f285b87c67ea66f31f087be80262a38a89ffa1f2a1519bbe6ee7b385de7c366ef17a85e284c66eb7bca1e617da119452c0820c84be7314819e0f943eb35b91490f5c3d62f983e99b9c31201188d62cc66e3022a6df05781b9025c08e0258b319b6ccd63388e519b5ccca0068cee0c48ef640966d31418f2235b8f819b3ce268d54bef40891264078c6e2fb49673fc89652fbc1d224a8fb62fb8a4d9b2ce468d566bb2ed8c5a9ae8eba8c5a6bd9b1cd323bd66b73fda6b640966c33e9a3219afcef634f8b319aed0263fd82ce9adc0920c466b30658aa609466af2b78ada120cbba12066ab020808a2cc41df9a281dd2d9d1262d941df077a38b9a2841610483528e241ef4638f8d078c1e207b8045192c08619266a7057821d9a8d04a46fc77646f8f899a7cc2e28b669b0f184119a5cb7a2e689999a4c5fa848668f8ee886d9a2c3be0d2840d9a1c75263566830d2908999fc5f61809fed99ec9aa29449270ba8925923cc2e3e2555b0cc9559921c3529214a4b2a889aa292a48d99dc1f61046657317a65599cc19679c666f3b59b1999acac232557470cc832e5d166677358e2e6c0666307d8415947e51e324a65f2dd8b7a416651f3058c12947877546ccc6a46c665b2f18ad232664cf31a892a93366572b38c954a4c2ea4a46653076a62b98a8401993ced680965c731088e6971664b44391cd249cc46249498724a8985991c5c617486d23d68f818f8df2617aa1f93f2e3e23f2662f37d9bad983cc121dd509b4268ca5880c8b2166a201976cb7a324652717785f67c25deb0b1835d69cc08e693cd4212f4f9b0cb8f9a7985a4b31089aa07a8e869234987039a52525cc98625c8ba1358cd623578ba168dcaa22875a1b739970b2eb8baa5c259d331089ee9228b15192cd3a19284bd61ec1fa10257932398b115a2d1c63de555b0cb98c14a4cc464a4509b44f90994d4c3b631583e14d3c85265243770b883754b6d06644d432740390bd0c6c326005831940ecfae40ea3114a4c3323b597913afcd6614143db4a49a4697683da3af9a891e2c78a1de8efd3afd68a10c987a110955a6a18c560ec934e4d48bca2188ebe3c39a366868f52951901a40885a632b8fda0f881966988f3e317a3523b28c8a6938f7a2a18ab20398e961a19a710f6da464a4a5da67483da5a5924248f96923afcf261dd8f562f28ebd0f6da464a4a5da674843211083d94b5cbca4304d770cb83b22eb82e6312a4622c5912e45095ce4048d760fc43db2eb83da4b592da621883a61b83b6781986a6208bca98743db98383da20e9a962f29de90f6e60e0cb8bae0b983da68f9a4a8c8a3524019a564199091983d56255988620f65a434388ffd0f6c32e0ec8bae0b98c4a2f28f163cf8f463b28d269188b1644b914257390120fc9a420f682321dd8f8e47991ea98564932eaa48d683c1d292459d367496925a58bca98359d310c84422eb82e63129a0e62198822188f0e2f299d194bceca77f5a0f2eb82e631283b20cb9a0e5589a4a8d49a56039a4f33fa8371791c5a60f75a4b) (ReplayFast.packedGroup 6 0x21188363c78799a25c08e12e689332f8cc23da688f0b38799a22d9fe9ed688713d84fa03281c591fcbb6420a47e9e4688313f80ca20f687f37fa87b1c3819a7c84d8f37685d127dc592363a32927ac9ea2f789f5a1ddc1e22d9bd18cac5921608d668ca6873a048c91919c97a919484b13a8849a1bc1ce1c08255a1acb7624ecb7a20f410b24e810a266686732f8cde3bd4a4f0748a4da0ee83a9b1686302b812da17d7322399711a16e0be7e6836677b434f20d88460d387998b5e25e8b58e768b768570cba5e1a14e7628059fbaa13c7a680154ef53b87025a8684b3c98f8da11cb6e30e68433aea80da0fcd3234d8b3da0eccc23378e0d9f7cc6e9f7683737685c907ccd3a12f41e707981f1a0ccd4212e682f70788ba6c24f9731d89323e5682b330879d94ee53a164682722ea789807cefa807653b94e8131a08c0d2937681f07e841194fc99a94f8995a06c3f2a05c1ca2a068132dda4e5270c932270680f3508ef5a02ca7a2a089322b8680713b9049a00c59a21c667b38ba6799ffc00e004821532ccbc62ae8cb19fec9aa07483f29388a4d965cbe296567f71748cbe12f67f32368af22e8628f1b08f81867e19e8a385fa177a22d8a3e29617ba1f9889e28e8c185e688967ef7c98b0a7a061f387c85fe178a21d87ce27217ca1f19fac33a0b5658b2dda5899f9de9279d85fa7a067e311d846e21050db267899234a90d957bcaaa2a395ed280cae63108fe1255ca0225567df0eea5bd9f6c34695965db1048416305a5d99d1cf263c687955e4c3561054a7f07f8e4629f4c8f2b08c8e2dc8b7a29d8c3210257833109791541d5065e049273b58925794cc52794664705ca645945cbae94543770cc837568dcbaa68d4a1f2ea8a1d2bac0769d142c32ba82c19efcc7a9ef660b34fa6095f8cc5e5f867430cfa7419d3cde69d3457301e8571998c42a99867d72f29dfd943cbae94348f301888f1458c6ce45867c70cfa7c59e4cbb69e467d310ca51d69cc7f669c67cf0d1a7659f2c43e47567c710890893e5caee3e54a6b30e817629a4d1f3c98d1d45dc9aa45d517f26a8c4e45f6603039a6019f0c41e0cf83aa36e965d9efcaf22368bda3c38ba19eecdf637e93419edcbb63168ff59e9c8de33888da3358ac29e98a75844c8d62378c5e2b38a2d799c8d62368cd63318bc62b4898e26481263695cfb7999cfa14c854684467b33178c919ebcf0e2d867ab2358cea3318bc22cc8ff60c28ef58becf6a30e62f78bda27639aa2f99e9c1fe3938a71878dfaa80787a67f061d335fa1d1865ce4e2a0539b38b9399799de66878851686567a39e3a21217ea1e99e3c5de17ba25d9bccc7a2bc88da4e4cf264e466e77c49f3e1799ef598fc3b61dc62a32ef8b31880cbda2bc88da3c593930d18ba1487cbbe235a60e2cc515f0cf8e590c7ccf65118cf6457921e4ef94c6010939249ea202505879a8a893ee1d488520c7801e010803a00b8bbe5348f0e1dd8c129b9431f49e93be007804252b831e0ba9ff98a8ccf6457921e010a2021e694c64e4801e00e802e3c594d21dd883e3048b7a3cfa6e63bf620333da7a65315ddf0d588454e4d39251be7a6505539310893124ef8042219879a33e94d213693ed487d4c62bc88da51194d231e8f0e21894164878bda10892ca77f8ba24c48eca0d193ee90e889e4d6521f51188625058f0e007804200b927a4e4931210a87764b2921e3e38c360eda2028a89dfe2de8bbe2f4841a52b831651b81320b98aae98f9ddd4e4d27a21894163c383ba4b28c568a89dfe09f8b7a2ef8bd252b8daa0b98f9e22e88b64e4a4124fb62a33b28eee1dc94ad880c0e6038946e4cc9e6f2f4a5e5457ccf64579445521cbda77f515f33d94c69e98cf6531915e4ef88ca505801e010803a00b889e384a78e4d68dfa5348f0e1dd8f8e30d94864e4859a9eca219521d35a4b2801e00e872e1b18e4648781b6104949a06493120749e6d457c8ca33d94c6007804200e802e1e8a7a29e994161e6915e9eb93ee1d4a7aa9e3935a88087269bc9331457c01e1e8a7a28a893923938f0e1dd8c1230d915e9ec94868a9a2c61e9a185521c8d62378df637e94864d6863a28f67b322e88b24c48e224fb62a31c787261b0935a4cc883611f93ee1d4a2a19ebd4d23c58f8d9eac7fe00b87321c79332140939221384c686c67a721894d19e8c4be1cc84b99e7c6f687d679b523947623994b5270c1e62708a759e5c38a3838dd23e041eb24a8c522ec88e60b98b1207a912e4468a499e4cc5a2cc676f064819661d660b2ca892177addea0b1800e0c4655f362a55d1dccbae1dc4ddf3568dde33d5d9f2f2a609747c172379a76d19cc6727609d9e1a59d1d76fd5ae22d9595766c69676f458b1418589456dd5276685ee760445f11791599e3c4721748ce20114fbb76485fe76d40f302780f23ee90619e2c3ba798678734b857a01e84b59e0cd6e140677f35985019ded8ea23998dd9dde77663d5db302d8501758cdbe16b5d03)))) (q (q (q (ReplayFast.packedGroup 6 0x15b8da941ad5fe485921241a9601a9ecf8e77f87763d18e4234990493c7cefe3ae8f1da9de46e304a4b1a00c3b6a006a733d4a8018cfcf528cf6a6f9288cf5a9ac7ea19440cf03384fd8d1cc5665055fb2f2a34541add9e57e41070d081068de4faf3eb9069a99cc5a470a47da98ceea83bcd2209f59d710399d610660e73c38f8d36fc97a24545b32f38c99140cdbe16c40cb359804b01285020328ba139ee0e639e8e9283b60e78398e628386a5f30d8419a96c42e996646b2b4a469a56c43a64d51872ec9185953c3260f95d8b02b9d8992cc43e64d63fb44695ce0eca54d323cac23234bd70488bd631888f61208acaa5689920bea3fa06aa4b11f9c7e68c56a573498f2e3bd6a5300980320876a4f1b583ea35b82229b68e56394806632f9049a92c2ca0f46a4710daa431ce88c9a8fc46a11b8581a8eccd6331831da8dc9ee93e83e5a8cdbba7018cfa6da6a2f05c85d5776c4367766a2b164858602d8505a89c3c6939a3562e79d1e106608382ca08221aa09d416c4220cf8f0e416416f4168b7605b692b2f6816f0ea83a202b807605b44bb11aa92a12e6a2301e8d2e12e6a1f10888c9a86c1721716a1795b811e6c48581a84cafa2bb83219c3e70e65c6a0f3ae8791a25c3ba0cd88b610047f71fda895a82cd0211788ea4359041984c0120874a6b29aa611a81cb4e2d789612cdcbc22cd409b2ee809937acdea17466bf3c5a41140ccbc2318a6be40c6a033c98bbe98169ff3bfa2a23bd69fb84da17a149a101a7ddfae1eea181a7cc1c697269ef37a85c9a7ac2e23e761db44695ce8765a1326a8a920758a527869a11a17e85e5c766030b2831196dcaee2bd8efd43fcaae9804cb3367812a32c4a472d48a463f84c8f07e8c8e10b8c0e3058a762e68409413c9aa2a481d231481960ec83f240a901a40890fe3f6a5b5290c33e1098415063c8ce410904e4358a423ef88ea06380f5a79c016004887a18685d23378799a78c95223a462318881f1749cbda0d1a4221bb8f1679790c2352857e7498841654d9520efa7c137bcdee17369df8d38775a76cbca3248c12217688306f91313c7c8363348f1ea2069d70d6883da74c2e63e7681b0ca8b9aa0669cf0d18f169f869cb3c9a625a71cd923619049a5ad11a573a969950c1d2573911a3e38e2695069c300a803608551af3b98bbe46b4c8f10b8c8d9fac3ca9fa57832ea9781292c92a2924dc736f8dc59bdcaee9bd66d700fa6d5692ca966924bef2a68bed4d3c3324d351732a6917192ecbaa92e69bf3c9a5dd918cbae91841eb2a381e994ce5323e369bb3898ea9a6dc4de0d369b33d48f79a6bc7e2a6aceba3bf63d72dca3d5a69ced670469a307481ce6bc502b074902a29449373618936263699f35b8e51a66cd423bf69973c48f45a64e55e164698f34ba98b02384bda61c4e216369233618f4566bcd323bf50c7693a92212f437f431837d54ed53a03999ada5bce46a5b697f038a97da60cbbe40c697f215837da5ec02e00e88da0858a7591cd11a57381d22afc3fe0fe8b5e91c46ab38986a9270cabe270577f2bc977da5dc392163697328f8a3626d8add9fac7869fa637f041a37da5bc1fe2ad993b26d8a792cccc7664e490f2438b31a5ac1d2950e5422d78a5597dc1ce980618f0eea18d953c9aa876c1d2953618f073a5f5795de56863851687665572dda555a59c2e62c569636f788b66e559ff006803e0c44b3f4098b3e2ee99fd1abd07a1ab660b024a609a57c08e12b695b2f58306026484b0d68849a55d7c60ba983da3cc9aaa3c695334d8d323fd694f0de8ff278c502b44a902a0fc694b2a5892a076a9498cdcdda8cd694b22e8e2e98a694737ca6e617c85fe87a4f0324a8f01a50caca23d8a31a4fce1a82f693b8ee887116dc69616d657b95e8a31a4dcbde0f8693304483020e7692f314819e0f868cba3283f9a4accc601169273bca9232428b3d443d10e42f691f26d8ab628e691b0679eb5a45c1920f869139aa81b9026c906470a6aa0258099a43c5ce223657f2a2a57da42c4dea41cf2621140ff23d8bba8fe80fe2645707242a7b5212cf2621254e75398a9e2ab9705539d4e62a594e9297ca5e2e84d0b2cc8d0a409690346691c996ec1d226aa5ba0f868ff065a4fe794681757383360ee88b69f78402269a815a3ecf263e468e334d8915956c34695668d32aa819aa38a8d1a3dcdfe7ad68c32f1a8c1a3cc92a26868ef2e08f81420cbb642068eb2f189322ae89918fec8da8fe68e72a9825da38c2563f79115a37cfce09668db2eda6aa91f652324aa521a35c4de16068d32aa819aa33cdfe27b68cb71d82559fecc6e26a81d22a4a7fa0fc8b52a31cfe240668c32ae8c89a2fc8e23b2a7b5a2ec4de1ca86d999eca8e076a679a2dca8e0768402938a679a2cd12645468af26a911a4388b5291265af32ea5ada2accc633a8ef5a29c50624f8d6e2a068a307185018beccea33888de8be4da33588da1865ccd62368ce2237a195a27c0ae085689b) (ReplayFast.packedGroup 6 0x85d6107869a142147a105869c51214da1a53cecf3a6a44fa73e983713caccd23caa9e31e6883da74c42a23264ef01da4eda32dc7643f6567997a605874c056a785a7710da565694c702065a8c968ee24e196a1bd3cecf3a6a3555f3bb83114d5c02e010835e9fc509b3b582ea94388524264f3b4d59dfe3c3848e6a08c46ae0968e3ce8fee0f688629979a3a61f88baa74535b365a6154d5d35a4d58f0e5579a52680e5de1dd555f3ce8feeae0968e874955e839886268e935a4d58f0e31e87763048c363d68f56ae19a7638fa5d63b086123499a026a083da3d1a50e997912e61f95ce8636b872ab8fee389892a0758a5644a8fde43f6b0b2ef8f45786c0e624a81d62a6825a7868a55977cf0e2f4a9c63d161d34d693563c38f3a9778cba334a1d23bf8bbe3d18d8a3568f92a80ab09874da463bba5de32e8f3a3fb935a4d58f0eae088620f6a0e6232a61635b873e1f78f4620d875e2f4a1d1a74e9d25e565df4d693563c3ab863baa5ddae1c86222a453b871853a8686b836a38f0e2d893564d69e16349a615ac2c75e6879a3a3fb9a02a83a1b31ff84c62138752ac2a1b1adfcaca28e66173c3a0e698587753cecf3a4d693566a3aacf3c3aacd3ceeb7e3c9a84aaaf9a464d69a8ea80aa7a0f68b7a3ce88c9adfd3564d69a1e5a383326919a8e2188f0e68ea0e6a9ea6263898bd22ef9a7669483da99788ca61f872e0ee88b6aa6955dadec8ba4284a6f29b8419ac2cc7a992ab0aa2161b7131a1b5874da1e68ea1d26946b770248919adcc332a5f50a3315a9e9206d0a22066b6f13ea64a35c8f8dadac5aa9516b6710584122e78c361dd61b722ca1b55dfc03a01083d25df6b630ec9e05ad7c0ee0b98a1dad6cdae8e9a0e992ecc4292e6b57038836d99ac44299a6b53074a96aa3748c32308379ad3c42a3886b4b312a9d1ad1cc5296e6b435f89a7dacfc3b20cb99493e6c3b23e648232d28821acecdce19a6b37283a465acce84a3c986c20d34a070228a05993c6c29936b2f2f08ff5acae58a2d863eb3c1914501ac06a8fa44d70288d5214c84d5ac9c02206d44970578495001c87e0016b233378efdac7e8663876937a4d81920669821a4dd5e60679515811e0467a885de7a7604717d85e281169331768e192c6db121fba59a3bfa9fe2c68095974c5da06f659b1fb9a4d876cfce3f4a1da169a9350bdc33ea4ca37a0ea83a22b581020bda5d15e1cbc62ae97869664abf447901a2af65e72f48f16979641f232a41e09f6b1b3888c36019579307d97913f5c33e93143ff2ab9a320738fce3f595ce433aa060ff6b173c58bda797a3c63cf6b130668e0227a42b31cf811e0ac6b0f24a8a9a2956b0b309a5692c4c2e62c46b072ef9dfdac0c4428e66aff312a96594cce46923e48e94c409b0c38099abeceeea60499f367899dabdcbca10c8c990bfc2fe40959532f69951abcc43a16c6aef0e7a58aabac98a2d869a709f9e1635ea9a5ab9c1120e94b373bb8b35ab8c2da64f6adf3498d6236a6adb034883196ec3b20658a9296e6ad73918f89ab4e18e1329351ab3cbdaa9e6acb3b78ee63b64de304783a5271cde22716ac707da6998eee3baa9c6ac334a8f352f5c19a7ad41af0ce8e5903fc1ae30c8c162b28482a508bd60b2a60206a80fe0bf48ff2e5899106bcc323058aca23f81ae28c499f2f4899d618d99222e98611fdcd421fd6abf11d846e20d69e3340a9e1795cdf63aa4547151a10614c9e55151c47a1519e55aaecc6223d8a2daadc2123e08c2e30d8a822e68419aaccf162f69e5e3cf8d26a6a637b04aa379aabc33a0bd8e59aaae7be51869a7962a5560b680d2287607f2b68b2e2b7604b1e9a2bd7a9e9a66ce4af72bd87996aac57e0e759ef57087026b459eb1c495b5679ced672e59e367798ad05dc17608759df3b599214e4cc7a4e451b70d091b5673d9ce81259db17ca1151a6ccba1a659cf81f85ea7a958677188ed66d1567321a86822049aa93fbd9e63fb967267b843e6914fef3fb99e55decdf67de4fef3fb9a45550cf161244fef0d899ee11084320f69542619977a915832e67699ea673836267b83da9158a865de843261983b20cb84425508bca2ec80e66788ab23fb99dd673d77a0d899ee0f682da0b890823bb99cd678d5420398bb20cb99e2978a51a2fb8e1735e8e15676d9da2ae8ac6678904e67759ef67aa9da67b67db2f3843a9f64d5f051a9ee9c58f8125bcd5e358896e2488bbe36b654f064a54daa9c5764236aa32f48da9a77cf26a7784d9aa7cc261dd64bb2a988e692e6a9b24a8a9a074a629aa5cb62349948577ecc4a77e6a932a7a969aa3c42616c6a8b2f6a5e515cc63215c677334486029dc6a8710c8411aa0cf1620f6a7f1bba42201d83211e2cf160d1883e2f690c27978d261e2692b32e8d663bf8f41994ceca3de560324aa65157fc8baa09a3baa00416f108833e9d0816e1055217a4a8415484cbda0d18f1631c92d610fa7ce92c85b22d8a4223528c0a25c8d263588842)) (q (ReplayFast.packedGroup 6 0x131a1d5990c42a335802e3c583565e48846232873e13f661321894a5946c8d69468eee9ed9499948cf1691f651b919a4ab235801e010a7929f2831191fcc7e0d5a7f1919ccea33c8cc63388cd60c764532ea9e0590fcc263078ba1903e40e17d85ea87b640f7c585de7be46cb37686c97bdded27bd85ee7cf63a722783698d1c60284d554b0cb95498cec8963865eaf067819257a5e6b0a681bd77ac6be9095a87906901533fc08e1fa84ad01accfe254806969fd17e5fd9a7e5ba517f24a88e645f5a7f2b98c4e26a8c6a0b981ea6379bd60ec9a428c85a3b350a9ad26cc61a1f5887a9fd468368e8682197a1a124bc92a24b89b169ecc6a26a90e259e5a573b2a9a5230cbaa2309781694c322003a61168fdf127b485de7bd5167067819a53f4c2b0ed8bb223981960b991651bae76280543c310a8c7e07daac699da6621cb86ea30a83c22de8b9e0128cce35b85d21b946eb10a81f6ab1a6761cb86da1ba83c29144ebf1608ebe1645a37144a25968ac01212f5a273c99a01688c30a2ce5a17024a465682c30aabe59f73bb908161cc1ca651586f1b187455d0e70a828567b44089ed40fc08240f8315553c6c623253470cb904d424c1be7ab4a1f0d5a6bd0daca1e0da4fef03981d2946a4b635e8f463c18bee3ed8bf29784f3b2ec90910dada96691836a2878f3a3fb9562110a656386a40e69a4fef2878f3a9f498820da8fee317a4b255396922ac9a7a461a3526955187074832e2aba5224614fef08b8a1e0da8e1a69a8df65e681be0659f3d122eb7692a839d0dacf3a122843e0f6a4562a1836a11086f29f48a1e620979a558969259e8fee1c9875e21580e26888f26a12a626389934559ec32e0ec8f3a07383f24088fda43fa86e69581968d49a69122c36a3cea7d228791d66a198821228b762f18bce9399a565a49a3e0ee967a9898fee22e8402558a6561cf9a6a5e6875e8e98aa2ad744030cb81cea32840159eca1e3ce848a2f396922f19a569f498820da86f269e8a9659e9a22215875e1cf87265588fee0398e2ead4567b2de8b7691ba84a2118f5a1b0a99d122ca1e3ce836a3248c5e5e68e1a69a8df65479562996873ead6436b2328a1e59ea84a6888f3a9f498828d59a3e22d83ba110843e0f6a5465e695625a4a4562ed901a4078c562a185a64338f9e79482da0da836669aa7928d497e22389a561229a7959ed67a3898f3a9f48a1e620986e3fb8e462329a7a110843e5e695625a483b23158a9eaa4ab523ff974161bca1e3cea7d2620967a389986e69e88ca110843e5e695625a49a122a79a6aad4a3520399a5561bd67a2328a1e3cea7d2620844210f83da558a4560738ab22988e1a5de9a695e3cc5e92c57430d983dd59ece26287967a5d08e465e38fed61ac19679a578f1c095615d0ca1e3a78f3a9f495626209a7a3a988ca10fa96a5e696924398ffe0ec8c5679483de69a836a0d9a35278c9a5559fca9a946567b3ce967711088c958ecac2abc40970259a4d553cf3a91583da325554b2ec9547039a5194d1eb5269e4fab312994d292cfaaa7c49572ea88e62a2892a2554a1f6918f3a2878a4a10fa4b29f28c5e4d19a8a69b979e3ce8df6386951e559a65a696a5aa920551f08ba8814d1cf3a4cec43ea7651e70ec81ce6944a4b3ce91e6a768a4947acdf6a6c4a4b3ce8bca4798c923178c3e4758a1e3b2979e5a59a6e6a28bae0b9a96644b9142446901229299fa5594a4b3ce91d66a282e62eb8bca3248c5e69b8c3e91da65a2b09a5a69f8a4a68d51e72878eca3ce844210c83da9158eee2a191e647a979e5a595666219a0a69b83b231581964299337402901244191d237d923f9658f7947ac3da3bb8ede3b98f3a9158c5a2bb84322f28c723c38f4647a923e490c01a67fa47d48fcf3a0f68eee31c84322bb8c5a9158ee63b78bca3c38f4647a9d9e010801e0c4a47d47acf0e25c897a361a9fe67f9dea0b1a9be0078311479cf3a0f6a4562a18a1e3bb84321108bca8d497e2689886248f91e647a933a4cd987267d9a2aa808cfa68551eb3ce8bca3c38f4635e8bb203993465d0978e0cba519479c86247a91e6551951e553aa0233e954948fc862490923e58e967659faa0233e96794d1cf3a2f28f0e3d18d7a61a93464d29d9d61acbb278c90e643aa542169986a8d1986d689d79e5a595666219a0a6969a7e2ec80e60b8a641287cf3a2f2a7d64b5827e5e79a2635e8a1e3679a5a8ce96960cc8bb268d844210c83da5599886316a43e2ab80e6946ab4168dcf3a2f2a4764758c926a28c5e0b99a6e68d81ea0399a7e2b095658cecf3a9f5827e2878d9e696843e92ca7ca91d8c5e6a28a86a699a6d287cf3a9f58bca3cf8f1209f8d7a4b59a2667c875e8ce9a8aa4f843e92ca76691d83aa31782da2a180d22629a6e2879a59a4fcf3a2f2969621583da3248c5e69b8df6a4f633b915a7b634a897a36a61c38ce888d869cd4a2104faf3eb85ad1f9ceba1f9607781d85428106107841a256870850e) (ReplayFast.packedGroup 6 0x2d4843a799947252288d63388cc649a8e0e37da48252c52270cb83b258551df0fd8b5291992ce49f948a5159e6651c81ea2bc94b12d4d456531802e00e8b52086a7d25354b530fd8a02506922653191de2d4927e4b38cf24c5832e0ec83f2408912641394d6522a3528d59472389ab0d477c1ca074931633cc3c6aa14b5391983f6477931600b803a08692fe2d492ce489801e00e8cf252252ff10f9455477ca0250684aa5314cf306e91dd2bcc4424754a0328092ce31583b63d492fe0fd8c6a3388cea2bc8cf22368cd6331831e535a7d24c5940652c8ae6509927e92c8bce317939252293f226aa8c695154272b98c560ed8f5231a82e68c88ffe57390e249c89aa489948a110a655501c8d6475926a9e4844249f82da489a3223ff95ce49c53df06c8e114f6c43623253b3107833e5a053af10ba656475a7994d0cc52a3f532726a8a8a314a92e067a4fd4c2c3baa5252ff28094554bec0660d5aa5d4a0d11aac3421f1b5821d49cc3baa1552370078042487849e0c4522f21487527fe521f3c3921d387ce1e7ea87ae1eda9f5482ced638751e310a9791476e40e84ea1221789ed5454cb8e3cf514f1efa09d293c11e0488da9280e4660fd8c6a4538a0229392069da843a50b89aa2a38df64ac8f520ed9152475943d454cc4e2b9915244189e2239a65a5094a4f29392f60cfaaa9293cc7288093da074a896408912640683ba3d491da50b89aa2a48c4e29351db3d48c7288093da074a8964068cae22d83360eeaaaa2e79e164aca3523b28c565098f7a398aa99280d14e280a4b2317933a5234a03453a4b2305a74231ca2020fd8c6a26a91da4ce8f524b483b6280901a4c6a5464fd51df0749869476e7ca4ce94b5453c3f647691de4ca914e4c2a7d252d514f0fd91da477920a48b89aa272801e4ca80420c58c722198c6a00e8ae6310914e10c84424a281ba47883b60b98a92065993e7a38ffe32090e23d3977d453d20a3108ae60fd91da477922e26a8c6a91d92364a283b60b98f52300914e404894a79497824788ad24be52370fd91da477920a48ba7d24b4a7d23d48c422b989aa31a83b6300914e404894a0b983b69438be60da889e4f2522f48da7d24a0520b0fd91da477932a49c920a499922e48d52734c2948248bc43294d520b0fd91da477932a48b801e0108316219803a00b920a317a39a10c821a50d520b2eb8bca007803a4bf92ba48281ba10ca5220ed82e679c93de4d381924eb889e4d0522f2f2844241f92fe9f4948d477cbca4bd925e948932a4ac93da50f91de50b922e481842e41f522f2eb83320b983b6235a3221dc90063b290663ce8372a5f9426034a38e4c951df4ca943e2b9925e4ac82e631283b6010801e0c58c6a26a91de481993e96f8ffd477c9ca0b98ce23318e0e2a38df607aa02a2b49425476c3f64ec94064ca94664779272476922e311a5b9477d46626a8c7247794792c3ca8a2c351df0cb932a0ee83ee2f28c723c394764d58c124b5a84a3228eca3898a8640a906a1dc91dd51ec03a01083ee21983d20ee8af23d4a2fa30f93e248a54674ca83ee110ab029968c1251d94664a054772f28c723c3a46e4d554674b494b607a9475501c3ba4978f5231393e248183ee21994623c387763e38c12389932a91a9a7e50f53e30cba7f94ecc3ba0fb88660fd803a00b93b208b81d2086940650d925e0cb8a9e97890224498fda8d493e150dcc5e2f28c723388cea2bc804200e8cd6331a3520f4932a8be8f0e4d592d6a128f463bfa6da36a872622784de17486d9501d3b20ee801e010803a00b92660cba5e24ca92ba406947e31582e679153b30078ce2010803a331802e4ec926650191d60c592ba383947e0b9a3663dd9f994eccbca31794364ec920550dcc5e0fb8bca31c88662bc804200ea39a11083d24ca91de476906a8bea52e8d9540750b844248253e3509892a0398a5639f82593ebc0da3eb53b32b38c892c3cc4e2b988e62eaa7de440912e2788f762c34b533179935293cc6a3f88b5229353871dc934b3b2a7d54cac8d600780429e4955e9ed53033c585794afcbbe3bb8b390fdc3f650d520f3bb920d49acc5a9ea43f70fd94a1483cbc26884e1f7eaa1e21ea87b2860457b31c8bca9fc44b715eaa210fdc4b64f883f63318cea9468efe4b5949912dc3f6946801e33a8042331949a0c884b649aa7663bf99f112de51a52583f64a493b10fde51a52592be12d93020fd949a31c92d68808eca8d992690fdc4b64c0a61250193e222d92be94694963388cc6ad2926a2f683f64838436227934a526907e51ea7ba68b8e1ea4643f712d930298494064f888b64af83360ed83f640685a64d48192227934912dd2be98494060eda51a525801e33a8042331932a48393864f8879e529926a0c582e60cc87728c88eca401827e1fe906622784b63ce8d9e51954a741694a54e1cf1691f8bca526532b9849406227a6424f8934a10a8ce23358cc600b88ca1cb873e3849386141932a37e88b2))) (q (q (ReplayFast.packedGroup 6 0x13688ca0b39fab243839d7b7cbb630b8c26304a35228fa6aa0c480260b1a5c92f7c32e0eda96a40a8ffe2f7994135accba3098c129ad8ff600982c6240a5c92d4cc129b58b523df8f563bd904a9ad8d6a0b1a43d490caba9758ab24905ec734a8a2d7a3c8ca1ce88a97a1c01604d5e671c788c9791c8ba1005e3f22e8c75789c4360d19681787cbba34243ff03a83fd782e5de2b75e033c38bca9f59d6b3498f45758d97e1d4998971ed8420b897350c9e3220c9a33d69fcbb63425a4b3b9908168fcbc23425a373b59bc568bc04200788d60c4a2a1688c33e109840d681e46a11159cf90d8d42a7f595fada90bd64fcf563d68c2631e83462f69e5e977a55e358ab152bdcafa2bd586b2ac89b6936a3f15e4cbda430578b29288455dfc43a95b567337d9789443cf520ed910e21c4dbf34a8dbd585c61a0da475f161850e1d7555f2269a45551e41675854d7309a8ed520da0606854371fa83214f1c2aa0a486514e5c952535409f027823e03d538b1948369308c082a84491b3088aee302a57a24653832daa8454dfc5da1799b1279f537ba51a6e6178a2114dce94689752974a585f617f85e284952974919ede1779f01491c5e617e9ec547bc5f617f9d69479c7c2812507f34ca5b5393ccba32f8e4d383ceba210402f00b803a0854def2ea93c5338c2da5e04cc771e8aaa5744c772aa91e5299cc762df8a6630e4c9f05c82152d5ced660e453b5f0853a6d79aa656091e662b4a730098032085490f159890d245e7ee7c648df68f88de84d85e284748df17d85ea87a48db81199cd15ec57a8a28e868a4457b3988e6e8a14273245a5aaab0421f0fda46609c93822ac8c5e32583f691982724e08ab223588de3178a32236897e087826650da7d24de42734e58a72087a4663c3857a09c937e2d5938a280937909cc3f623588de00ea35aa3a840609ca89d2d5c21e9198df63318ce22728e0e29c83f62358aa2239a2ee2b091ee4de886210f93724a58c2a4914a734e58df63318ce22728e0e91983f6235801e00e91d691d938a2b08aba4a581ba47b937e06588e67d2421f91983f600788de33888da00e8cd6331802e393948237b8a7208591ee2ac93824de8432383821e4a548ef1c3907d087c1ba327415f25488ed030c15e09b8a62030821d291cb5629141df10a81dd535c056a8254b711baa4d51cc92a51c49573108955261cbb226154b30d1a9050acc4360ac4b132eb8b11529cbb6a994d5f3c98d5d528cf0eaa5454f179854d26cd48e26c549b3739015525cbaeabf548f1f5a9e5522ceb2a9554372379435520e1960fd4def9e983f518ac62a8cd417f05f8ded46bcc6246b49f7a6489f513ceabe13c547f2eca94d51ec70ea34547731aa8ad51ccbaa69250c731890c551bcc4ea335467310a49150de97a0fd5427318a941507cc5aa36541b1fa808e0c453673c3aa969eb8bda1dda0e6304a4b24d98e460fd93baa9e53674d9936298554073c48d662d853f732e8cd23c48d8aac28efd4fcc3ba86388ba8ee53df0cb95454f2c3b2a4553af5af82e65f14fcb7f285ea7a0490f02da64d154c6d68c4454f1988152758405f0178fca9dc405f01789da08e81a10b4c7de21f82d23534007001a381150db3a6a9a70e6c6453b6d78aaa5604537318890d14ccad69ec8add149e17e17f9ed1148e29e204a2c5147c51e148995e153854a78245231479e028688552871451f1478532148852678f45331479e1e14ca259147c51e14b852a789450f14d850ea7e851e14ba14514dd3ae14e8536150a1a94ebe10283e854e842450f143851a68d539b204a1514e4ccbeac8535f7e99e767ee85fe0da532b83889de8354d137a29e9a1eb9e85014cd12014514f1ec914d1b4c6d28d2531b0d5a8994c0e04281a87a681b52ff832a0aa822967281e52d307ea69949fce46aad522b39182129234f9b2f684229544be30c880460d0916d208c75222d83ba0cd8852a7a8f9a2f8882147fc65613ea1b5261ca9a261507f064825533ae742305a4b12d4c8d600780420c4a8aa2ce4a039f293290fdc3f641f8b5228092ee21893190fdd1fe0fd927e51843f747f8b52218a4664c092d20fd8ce233a8cc64bf8896224a39aac0935e384a4aa4f28efe231922a37e870e52d8ed68a553030ca83364c093f54bfc8d63388cc63168c5e5238e0e37d904e48a8442996a79a8365257110a65947fca02507a4662d48a024ff907e4ce8d773c3857a4aa804200b835e49594764ca92d6304940e3b2ab0235d91fd4b3cbae312901a8dd934aa59507f41f8b5291992fe9f4922a4bf8cc633884328e68c5e383801e00e81ba9f492ce32792d14bfca024e4507f2d48a0251b8a022f2842e41f92ce4bf939351888624ff52ff10b8cc63388bca41f8e0e28083f62358cd69f4941e392a65a4ebaac64e68df68bc52cf523a7d250b527f2188b51295c25a39d8a5549acd7e78c51df318a2a12d4d1de2d4a46623588de3388cc62b3a11231793de28c51df91991de) (ReplayFast.packedGroup 6 0x4b3d95e5b152cb22d88ba6a652ab8e698a94a9c8b6ad24bef2fba5e14a8c3b60b888226f19a361dc529f5b3972e1d482f23b5a009494cefa67796560b8a6868025243003a4e948dc2e2216ab55206c8b2131881947ec3b6133a18d235c9260ff886e23591fa48d8bda4908f5e3d587924948bda9eb8c1292c8c369d08f563d6931262f930e957aace616a1b26255253304a4b233e93ea4fba04948dc3fe21b892647e88d6304a4b230da74248d924247f5237304a4b230da7423158f5e2e98bc24a69ce63b582f22c5912e9c19bce64a90b222da33d47ec926304a4b24ee93be8129b7d235cc1292c8c369d08f5648d94865288efe235a04aa7391fa4ee523710d8c1292c8c369d083b63d58c266df992a581923633e9a3e6f39ce63c98346a129e069149dfa3898ba67278ffeaa4a3c273652373d58f5ea2384da47fd92a33e9bcd47ed30e33e93e943cc7f6673504f0ed82e221490a640190969f58eca329502b0bc82e25bd4d77004a4bd335e80ea224b5f7fea0e5295cbbe40a4a473b5a36521bcb5e3d79b2221b98a29f49b3521bc86e3d78b5e6c88f0e0ff8c5630483b235da4b22f2ab0228096ae55e9b0e0cb8a4622f8cd66a79b3298992ce9789b2d291cf5e304a4b25ab832e32283b23d38a466ca904e31d9b2e9899a9d291de624088fda449901a0cb8a862b197e26c99b2e2ec80e6aa681d22918a564f74d773d78b5e6cd4cd73d793a64e8aa026c38c123c38bbe40a8f5622fa0e63b69a9d2d7c9263d783fe21b8f0e2d78c12335a4b2ac08a022f28c8a2a190f20fb8d7676750f30ec925247e93ce42890a622f8ffe4dba5429899401335cf5e5048f563d6aa3a21ba04a0ff886e2d783b23d796de4298ffe401a0e6573894a9439c0eac1aa02ab29b8e7739abd2d7cf5e33590f22d794129f492e943cd4169f492ed2d7c86e3358f0e3d78c3631e91fe634905a83996de2d78e226e392927fe9c0d2d7cf5e21b905a5b7a0e60ff8c5610a95a63c38f5e3d38c7a9779ffa6fb9c0e2ec8aae0398ed6943a51644e894a2d790f247189623a18f7947fdd9e21b4cd73d78cd66f8502b8118ee63cd4cd73d7886e4ff8b574fe9d9d21bcf5e6f98f5e6ce83fe3d78c1221ba4b2706486f3d78c2e5b89c1a0b8a7d263583b20cb90a63ff9006573906625283f294381ca7048af256a81d23ce9c068d69bf10ffcf5e2d597ea2d583fe83998410ffcb56610892647f8f5e3d5886e48d83fe2d5a7ae356916a23288aa1c7902921bc86e33589260ff929b52ca849490cf563d78346136a88e0e852372d597bd0ffc9263d58f5a47f843648d92424a6929e54092a29eb9366a718d7a95788ba5ee83fe5d952a35f0924347f923633e92422d59841490cf5630494869eb8d263bf88d6812a9ce4a8523730d892647fa7422d5975147fc86e335d62e2d5c92621b8f5e304a7d292c9612586962258c8a0233e961d21bc86e249cf5e228486f2d5a0e621b91fe48d8f0e31e89263358cda76792a5249cb56249a0e540ad02a5eb492721b8b5647f892648d8f0e0d88f563d68c1231e92a69f48bca9f59e0232293563bf924239452a74b292c65f49ffa426983521bc9262d58a0221b97ad45ac8ca1cc88a921bcb563c3aabea128f563d7834e35b8a024b2904a82aaa828d3801600991fea809836943913a3f69a26604923630d886e5d4ab4e45a97b25444a03aaf8f564b59d9e7808a023bf52373d797ea4a992aa767486f0eeaabe3c383623d388baa09901a42da37621ba50e1d39236aa0a0aa41252c38398f0e81a523748d92c1482c8523294927249a7d22d58f0e98983f683991fe0d88f563d392c63b686120c698363118ed60baa50e25291c63de8dfa3a18e965e5871e7fd8d267fa49272d58f0e98983f683991fe0d88f5685189264828eda18498365d38bca75a97cd482cb563c3a62685191fe3d58f5e11b928633e834e4a8492747f83623d58afe0c6892611d8cca11a8efe48249272d58f0e98983f62499d9e5d449273d58b563c3a6260fda0e63b691fe0cb8f0e24992922169d9e82a9772a4297d1851c3f62d58f5e5fa92a676746132ef8e420fd8f0e3d58c363048c7a3b6861235a90255f3ccfa5f3612706c8a3d5ecc1ca43f51ff5ef8b564a7929a7674b572d597c140ad7725fa87925f4875247f4b576018b569f498412d5d8423d797ee40a8efa0d8831a6018f5e3d3983a2d5975631182ea943912e450894a22a95ce3ec91c63de97b2545873a3a59ff55ecc32e49ca8263ce982e5ec9816844ce465e1502b6018f563d78c122bc9a7e91582da2a197ee5d5951633e83ba5f58f26a128e2640a982e2aea6266059e465ec502b0cb902a26189aa605a352608610b0ba97fd83ecf2630dab4e0d5a386106aa528d360d730d8c12103a68a2dea6b575add6a43060ab2de9d6a67c606b31e9ff9812cf56839a7ae5288ddd811cd2a3498ff5657c8b665790dd7fecc363048bbe1238f463568611235c8d69ef83868a854b352ca9de)) (q (ReplayFast.packedGroup 6 0x23599fe010aabe08784763048f0e2efa2a29898f46100922e4fa440300f8cda00a8c263048c7a9f48c8a0d7897a972421f11a8cca11d8f5614e4043010aabe235804267f89260ff886e0ed821e4d8939e22c93ba492803e00a8f563098c1231ea7d24b8835ead293b62bc8bb69159a7e9e491f23c384022e8896a4ea421f235804267f846a332847624983fe21b8f560878afe14ecefe387421f315821e134d24e49da7d233e9231087c4760b8821e48b93e64faa7d22bc92e647e91f5087c2e24da938e208a7d24b7404323580420c6853a52c892621b83fe08784d24ba85d633e96c5175cc5630482f217591fa33e96ca537ab025b345d733e9699134cc5613490a222e9942401894a9439afa2809afd134c4d22808efa5cb881e22e96a5134cf565a8972a22e82f22079fe63bf8d323a5a021087c8d6010831a14e94b224983fe21b83b630d821e13485d6594927a5caab4e3b582f253b9ff64e89a263be45d79f48a0259544d3249821e23580420c6853a52c83fe3d582e2134a7d2280a84a6778efa7fd84e73a58e9e4c5a03e80d8d2237744d30ff853a249821e010886e0ed8c5630d92ee6be991e52bab4e0d5906a1069942072900a3f690fe7399a26724421f23580420c6853a52c89260ff886e08784d23d78f561e488d60c689260ff886e0eda7d2494904e4c444d30b88f5e3d587920ed8f4e13487524bb9bc1134dffe7f784d26f09ab2943865e44b90b221d44d322c909a6be421f3d78f561e4821e5a896ca5ca875222c82f27ff421f3d78f561e4a7d24f39251010c53a52c88d6249886e3d58f5e010821e134963e5948af253687021398792590875222ca235139c8d630484e659544d308788d630484d2139973623589260ff886e3d58f5a3048af22ed9a7ea128b5232e8e525f8971a5a99e3e53c44d3087804214e88d624983fe21b8cfa3158f56304969a5b28af253791fa0b693ce69f421f2358c12134821e139da2ea80421f30b83fe21b892614e84d20878f2601094b223583b63158f563d68c1264a8af22eda45669fa84a54b975e2d4923632ea0466178e525f8a35a1398cd69308591087c2e20ed8c56428832e22e99420878ffe401aa0257390666c183f22bc81ca55c8f3aa68a35a6b744d3010853a21b83fe3158f4e13499423ff90b217582e220890de22c9899175d8c2ade9ab5134cf5e3d587920ff853a01094b2235892621b8f5a3d38c123c39a2eac18a563b28cf64f383b613487522148cfa19698963628819134dab2ade98bd010c53a23589260ff886e3d78c1231ea7d2175804248784d1196c2e2315875221487d242591c63de8e963a1a23d134c2e24e940439f48c5630d8f26134ab4e0d5a34e106a0fa01099420728f96a80900a3f6960672790fe6c145d7249a7d223597369f4927a4b0453b235892614ea7d217594b20ff886e0ed957e5ad9aa26df93be1c0865a0c69b721dc82e63b28f767fb827e348a615196db7e8398f0e4efa069175c92614e8f5e10a9e8d14ecc120ff8926235853a19b94b221b83b63d68f5e3d385d619f88baa09ab4a40690b621c8682199a0923a98e961968662831a0ca81ca5ea7d746832498c7a1109b7e4ef9b723c38b5d19fd2aa11098a9199c8ba8248666833466f5aeab025ad45d76a9ab026a8453b52c85d61a0866e23583fe21b83b614e88d619b844a824867e6a9466f235866e249468317594b2235892619b85d621b94b24f788d624998ae19bca0211288c9175c86e175a72e4b2989d175c5d624988d60ff886e0ed866e11293ce14edaa662b95825ae853a100a3526d3467f1c0958119bc9263d79169199c66619fa086a8b9f5d175c8d60ff886e31585d64ffa72e6a645d752c88d62498f563d78c12232844a22a93ce50085d619190f28b18f768b345d752c88d624993ce500a24e3d78f561e48f5a3048682a8b85d63439f8235da1be19b93ed1a0d4b223589264f39402893a20e3a5a2c64fe86661a0a64a8b254b3235892621b8f563d78c1215088aa231860e1ce873218c835a1e494b24aa92ca82ca0a2500a0e68e6a64a6c5880681c54b33d78f561e488d60ff886e315a0825d093fe52c984e33e995552cc84e2169699500d66e6c653ff0ed88ba22c9852548964248d989d4fecf5e3d587922358f5a304821e4fb831a2eda9522d481ed4fbda7e3be8e1e6a9435b3d58f5e3c9834ea128d6e13f80260d6a9e14f3cbca4f353df22e9aa54f3cc7a3c39d9e28093554aad2aa62b521f3c3a0e668b9ff9150c9269f488d621b83fe3d78c3631e88aa231873218c840e9a28e222e78f8e15082da0c683120079ffa4e9454330d840e2e78f8e3d78f569a2879a388841275fa65e48793ce3879dfe150521f3d58c1231e8d0a4879ff94f3cb9e3bea0aa3bf53a76c1a7066f388b20c953a35c29e054dbe5a2003a6a5206c81a61651738c88ffe44695ce208832ea8c959245c9ba54d9c3b60b8922e4c4d8ba4bbced61dc52eb0b8882242888ba2919aad) (ReplayFast.packedGroup 6 0x87cba6342820b7398bae5cd41ef0108f263d58f5e012800213984d210088d621b83fea6d8c1207b8d0a2e983b631597360b899424019066670885a10141ef0ed93a268685d65cb404b2358d763d78f56a23804a3c983f608780420d3883e467808e0208f8eacc86ce19488a9012c3f608780423d58f5a07b804a3d584e69b18f262358c7a082831a24e8d69101c36e03b9df663f420b34e8f56139a6c63878401012cdf20fd84e6134840208780420ff8c563d58f5e3d38c12a23a84a3b6a83e01290124748f7a080ced6739404b1398402235886e0ff83b677e90a65cb40030128c362498f8e2e7840e23180420128f8e2e78b76a12821e0fd853a2358f5e30488aa080831aa548001080cf5e3d58792010821e14e84e61008c363048d0a0b58efa95d84a63874003249804230d804a3e38b9e0ff886e2358402134a67608783f614e8f5e22a841a0828b76a1283b63158f4e3098c1231e82da0c683de8118ffe42c84069ada07e3fd80160808d46240a6e293d95ca94e8652000a8a2165854618444070ff8c560108f8e21b83b60b683de40491d2304821e14e8b76235831a8118f4e3b28f7a3a58579080cc2e304a759012cf5e01286d201086c61b582023d5821e0fd8eda3908f7e30d892699d84e613484022358c2e3048c7a22a841212684060d3879212e8d0a9aba83e0b58bba95d89121298a2e572a01112ec4ba35a8bba93ba3a236b850f14799c112ee80e349850e16199c1126c4e608788d63d58c36304840e835a65e921a80e34c8d0a0208651104c92623284e63be88d60c68f5e22a8042080820a1008f5630d84060d3879238782d6129849a12e404b3d5821e01083f63b68e423df8c36249a67613984d210088d621b83fe3d68f5e30b8f4e3098c1231e84128cc841a1e6835622a88c6012831a3be8e1e1868642129a372921404b22a8b7a0fd83b63158d0a811a9529ad82da0c4941a2ca83de01d80823ffa69627d8a3e19490b22b795ca012859684186137588875139cf5e3d58c3624980423c3a0e698984e699d865a1e4821e0fd853a23586120c684d21008c2e304a5de82a8ade0b5a57622a84a6387a01234c8d3e28b95c9196c3560d394b610644e7010821e3c3a6260fd853a235a0e6184831a13484020ff886e0ed84e66899d6a82a8ba6a4293a25ca85d764799be216ab3d139cf563d78f4e1e484e60ed8c560f7900625285d65b2a50e6f045d731583b60f78ffe573a5464d99651139c2e20bc92ce59344d30878926235a7d24f389269f4840201088d60ff886e0ed8c5630484d299a8e46989a48ea12978607284e60b683de3ff90065739066175955a0fc952e3ce98fd175d65633e96cd139cf563049a7e19644d3249a7d2087804223583fe21b83b63158f563d78f4e3048c7a0fd853a32e84d20b6a88e0c68af24758bb6915a046a5483de3ff901257391d21398ecaa038b2a3de85d619986622b59ede19bcf265b346679519655175c3fe21b8f4e31584d20b683b624988d60c691d60f79012474804208783f614e8af291584e63b28f7a2ca8f56a0390064258c122eda0463d7a88e100920a17586638d4a62e3c9884a3668aea9a5883d175c86e10083fe31584d20b683b624988d60c683de4019096010821e0fd853a2bca4561398eca4828b2a3048bb6a548cba9f48f5e31e8ad67b78f2645c98c1139e7b65c189022b544d313489269f48402087804223583fe21b83b63158f563d78c1269f865a3e38e2613999e25cb9cd20b883de3ff911aaa4906a1108db29959c9695f9cb9139cc1269f8efa5cb82e2139871e22a44e73899ff65cb84e67e79cd21108ea62f79069134c9269f48402087804223583fe21b83b62bf831a175865a98984d1196cefa3d58f5e3c9879249492a24a744d33b5a7d23048f8e38984d23248ba678144d31109dfa1dc8ffe5c894f2aa49655100c21e24988d610084d2175e7d24f344d308780421008f0e989a0e623586126dc84d20ff886e0ed8c560b983de0ff886e01084023c3a626839821e0fd8e4241284d2401894a3158b122389b660ed8f4e2b98c6a3ff90e226a9b5a3d785d61968e0a22a465b0fd8c2e3049e0a28b45d70ff8c5613490062528b1223880421008f0e9899b6621b83b63d38ae631a8ffe43889aa6d6a0e608783f6390904a3d78c2e30488aa382a125134c8d65ad440323596ba0ff886e24988d6010840213482e66dd453b3d58f5a07bceda07b44d35ae9b7e0ed8f563d7a7d26dd98ae0cbab4a8d9a3229cd8ffe6c6ab3223295ce3c984420fca6268eb81d26da4403249804221b83fe1008c563d58f5e3049b7e9f49a7e2bc98ae0b695823e7a3229cd8ffe6c695ce3c992729899b69100c8d65ae421f3d58f5a3328cda08793c2235821e49289260ff886e10093b64eea7d228092e24a9939d100c9260108f0e98988d608799fe3048bbe8a893ba28084023d1421f21b8926235aabe13488d667f821e3d58c1214e9a7e52f453b0ff82e221b8926))))) (q (ReplayFast.packedGroup 1 0x21b973671e992a208a84a6f3400313984d2100886e00091fe3d5804a1398c1207b9e1e3048f5623584d2139821e100886e0ff83b67819ce5) (ReplayFast.packedGroup 0 0xc042000922a23584e61348e4610083fe)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,66975412),(1,4313724856513947827),(2,7154040715702963204),(11,13423693340815),(20,10281332988987913),(23,1006808269162559576586),(25,34291150495),(26,11407790846519817),(27,17075365308565),(37,4421283068725254309),(38,15146926041733),(39,4758337853920645636),(41,219929),(42,7586527292834713607),(48,16452050296461),(50,2273154701721228365991),(51,15832234676391),(60,5387714180637528580),(63,3844293517493483153),(65,27019784839),(66,8177644760814215),(78,13766483585673),(79,13766483845257),(80,8670227179323015),(81,66942647),(87,5840366359381545476),(88,8811378329066123),(91,8985372407709337),(93,7261954095783558),(95,27291900075),(99,365434437400631317535345871876),(105,17486885510315),(107,17132664727699),(111,27425579149),(113,8142874722520726),(119,6839052829270660),(120,3500961728144154244),(121,3735817411837107844),(122,2996110820129305),(124,16310720350852),(128,17072550636085),(130,17072550654041),(136,14179607584911),(137,17073763356869),(141,26740347399214),(152,27417975433),(154,7297072978272909),(156,4494255456309579973),(159,65399016),(165,14041897835146),(172,6802217978109068),(176,14534585141962771),(180,64317083),(181,12252775786643),(189,267901344633604298373859193488),(191,1154290462286006700283014),(198,28501422229),(199,8530729333014690),(201,4268539525652),(211,8672010659784870),(214,8989288080432296),(218,88108),(219,1659296984070367240),(221,9857678894709273),(223,5048154208623406088),(224,16309915047562),(226,32140282060),(231,21515020424),(235,6838640511356036),(240,3483194517088190097),(245,38125447180),(246,14591656800300),(250,32125832847),(252,19657937923086),(253,105667),(254,19662099985422),(258,11016497343630),(259,21516596374),(261,21516594318),(262,21381065870),(278,16447085301389),(279,20217631100425),(281,31860025485),(288,28642218644),(289,21516594315),(290,7473132551356569),(291,33484826837),(292,33484810933),(293,12186470390404),(295,34290903733),(298,30248091289),(299,12392635386500),(300,15692245061797),(301,31320001161),(303,15692245060228),(306,147229),(307,19734845469716),(309,20217633197577),(310,34273584281),(313,34291446452),(316,2236279437563089458308),(317,12530342776454),(318,15829952975015),(319,15828877659782),(320,10492441101620746),(321,15829952974470),(323,4475749021505375368),(328,8315758390046247),(329,4257177913516120612),(332,7614214443188368),(333,14872049166469),(334,8989294123900578),(336,4602515290620249247),(339,20493046666767),(340,32122162831),(348,24205675145),(354,2143972039743123820678),(361,213789),(362,219935),(363,10492233332577802),(364,30253596825),(365,5372203513187933706),(369,12805221734026),(370,16105367754923),(371,16103756617354),(372,16105367230090),(392,16310720088708),(394,62215835),(402,31856872077),(410,32945591468),(411,8989090504535064),(412,4295285077714737711),(413,6133632606951464),(417,4902736579635454472),(422,62246572),(423,16455287541928),(426,5448761681855140902),(427,7659993914521965582),(434,16309646347919),(442,4257672156356309045),(443,17135753573012),(453,34291176167),(471,8174892081563692),(474,17137095488148),(475,23445697213460),(476,7982875423769),(477,66974966),(480,17212682104501),(482,17139652980377),(483,12806297577106),(484,16655125670067),(485,16654588274322),(486,16655125145234),(487,16655125669522),(505,32931145365),(509,32927468181),(520,1064788298824954388),(524,17131724417160),(525,48063654),(526,34284598967),(535,66974969),(536,66974395),(560,785376304128700459016),(566,6204153852401709),(567,6204153847115821),(570,11406618723912196),(571,9575652813709838),(572,22279762250253),(575,8705411282995336),(579,32124522121),(581,2254039801739206746124),(582,7438223057164420),(583,31326309001),(584,15696547383940),(587,276136581428261460399113226),(589,8776811894903492),(592,15833181032070),(594,215893),(597,4088545417140809),(601,5065711213932218376),(603,1102446104557389128739972),(604,4439755275993715350),(605,2273154701721233337481),(607,15489719176334),(609,2784586084132881),(613,15970888681608),(615,8775229331034760),(616,261619953289292855430646852),(620,24069884554),(624,27835835019),(625,16451657373322),(633,5984022775561750540),(634,11688643994617868),(638,2310120247737570400922),(641,2309849960702234670221),(642,4511953607518925965),(647,17135757513375),(653,16245767637132),(656,30240748174),(657,5848277203481),(658,2272956331818542517910),(659,8213794818171529),(660,11759150178276366),(663,2273262788112292355734),(665,8811239142405263),(666,1182874106877835327127194),(667,8422835575665814),(668,11978433962127),(669,14321487285390),(670,16383207117966),(671,8986336368877201),(672,16383071587470),(687,14642206966562318),(698,5922058382938758),(700,30254924433),(701,28368791731),(707,1534008740051973663),(708,11969020128410137),(709,11970670340647444),(710,8636831934535845),(711,16239308085772),(715,32805067465),(716,8811239547181722),(717,17140733536921),(718,16796599290004),(719,8600133716494996),(725,4602448016538956858),(728,33484820633),(729,6038981728046451734),(757,4257037183014427153),(760,469914741051359855680754820),(761,9997659120350228),(763,1089945952003782355985),(768,7786519121491432474),(776,28367202957),(778,1533938094405071377),(797,2713463574772241),(802,30256771280),(803,30253334161),(804,30256771232),(805,30256767136),(806,30255718560),(807,6133853018201734),(808,3681000022397434385),(809,5552520190062520852),(810,25949978769),(811,213885),(812,8776398368232089),(813,276136600307031751799606276),(817,7895345002488392),(821,2291763680727680510117),(824,23384642853449),(826,30249664153),(828,15487835389582),(830,7933291039),(831,23129574037),(833,33479305888),(834,4476100595728869524),(836,4401786243832358924),(838,25146769567),(839,17548613347990),(850,32932193941),(851,16861283575442),(853,17136296487583),(855,17548074113195),(856,8213862748890262),(861,24199113355),(867,16311525660298),(872,2291601657314299973782),(875,33347178664),(877,11839114384521),(878,11016496292491),(879,16040147130565),(881,2093441426913777178),(882,8389227854724655),(887,4530145099213014178),(888,7611458537466001),(890,17273598334602),(891,11970670339856969),(897,2236333553466789681826),(899,8672224468618390),(901,33476898409),(902,62232748),(903,16791486146613),(904,24603868826),(915,34154072750),(917,34154060974),(918,17132664728724),(926,32005791904),(939,26129806178381),(943,3284824958128164998),(944,4494221511301360290),(945,17212950832818),(950,4602202692570930850),(958,33350330548),(960,11757088458169870),(967,4421564264797527208),(970,8140396384300178),(974,9856644067895313),(978,16317849112744),(992,34291182830),(993,34274623647),(994,66974958),(995,66972910),(996,34290130107),(998,17137095488136),(999,3241227008094740),(1000,7498148007314492438),(1001,10033596720490504),(1002,19527747515417),(1003,67276011230807642568713050788356),(1004,221977),(1005,7588219999861902358),(1006,8318859893299725),(1007,207625),(1010,1626381143147302636052),(1013,25140474510),(1014,217873),(1015,221969),(1016,7516303143849202714),(1018,19322528609300),(1019,158090122471261836142235707780113),(1020,168729),(1021,16797136956100),(1022,15240887951174664),(1024,1343332767330052997134874),(1027,219933),(1028,221981),(1029,31871062700),(1033,16797136956052),(1034,7472301437368853),(1036,4476100113207472788),(1037,14252096437905),(1038,242097246661044954162793476),(1039,7473128781458061),(1041,7190004537305741),(1042,8989294401258658),(1046,17556937457305),(1047,8777913827689634),(1049,215833),(1050,28491950096),(1052,217901),(1054,217903),(1055,32945579700),(1056,32808217236),(1057,33200881823),(1058,25140739734),(1059,16035842445477),(1060,3681845274126354444),(1061,215861),(1062,5849088813593),(1063,211767),(1064,4267729238553),(1065,19523452548121),(1066,31858448013),(1067,63822508),(1068,211771),(1069,213819),(1072,33484288183),(1073,3844292071432464516),(1074,208709),(1075,215881),(1077,201541),(1078,1996074744839839223940),(1079,5660817893913029149),(1080,7444245549811274778),(1083,4259152862596663441),(1085,219977),(1087,9575172044759566),(1089,217933),(1091,868657186339310818333),(1092,219981),(1097,217935),(1100,4257037183014418961),(1101,9857472864203286),(1103,219989),(1105,7444104811786046486),(1106,14592727393421),(1107,12253555608085),(1108,33484291800),(1109,15483531443228),(1110,4259256280701493293),(1111,17132666303124),(1112,16448427742887),(1113,6131986694953485),(1115,1968078748044876128906),(1117,1016519721563463126084),(1118,3500820990655270020),(1119,7570571696713),(1121,2784589441151505),(1123,8989020060222626),(1126,217969),(1127,6838365632402564),(1128,4439367835568381575),(1129,8847524773337740),(1130,8599858836490885),(1131,33480354509),(1132,7444104398663094806),(1133,4439367835569164935),(1135,8989225404423842),(1136,15147331818117),(1141,59091616),(1142,6204153847118893),(1143,17139791923348),(1144,13287466811025),(1145,4403828994703911461),(1146,26128994572859),(1147,8318033647131149),(1155,17139789556377),(1156,8776396485258905),(1157,2300120141372454679190),(1161,10068165572442649),(1162,34279874207),(1165,1659192255990739473),(1167,3510866243131197659660),(1168,24199113351),(1169,3068227619003849228),(1173,30251778705),(1178,5911824444034404872),(1180,10068167183053329),(1183,17556538482335),(1184,14538715437474318),(1188,11422951961),(1189,8315216172442157),(1190,8985302350774425),(1193,2994733466794521),(1199,17139789556372),(1204,14250072424081),(1205,33484292791),(1206,14818469328728598),(1214,34273574542),(1215,1116197322051418265829484),(1216,6274247718627878),(1218,2784589848002070),(1222,6556893075553938),(1225,1948339905628486170),(1226,4258729888145512973),(1229,10035529873660428),(1230,17556945863321),(1231,30256742041),(1232,1948375090130596881),(1233,2784860963090961),(1234,34290909813),(1235,3100011436192793),(1236,38133316108),(1237,4439367833563511960),(1238,8989157356032674),(1239,2179892397837290326036),(1243,7259960962522765),(1244,4257602198841614381),(1246,4257602198841614893),(1247,1078270508649607589013516),(1248,17209454072986),(1249,4602448001866413081),(1250,8315629300946988),(1252,32945055924),(1253,3699591022661129),(1254,3212337508568026660),(1259,8949220439779349),(1260,27019522705),(1265,4258763493333869193),(1266,9998689913027089),(1270,25950237329),(1272,1126911498020117295633),(1276,4060769173009),(1277,17144093698217),(1280,4473986778165965364),(1281,33480855193),(1286,22185847442),(1287,7931148401453197),(1289,7508385912398476),(1293,14590714127492),(1305,1948551218563944980),(1307,11686719445817868),(1308,5851778945556),(1309,3811454284453059009050),(1310,3242263575798286),(1311,491865409691184547768328),(1312,5388982192421737476),(1313,34290919577),(1314,33216123572),(1315,24069884549),(1317,23380213643801),(1318,32140284588),(1320,34290911897),(1321,7931148401453193),(1325,16451647643791),(1333,66968787),(1337,7261744984531480),(1342,7754883078363205),(1345,7190416852022285),(1351,2180396800715292686865),(1358,4474619268979241481),(1360,33476144821),(1361,10316517630563850),(1362,1876317633397928465),(1363,16449904918671),(1366,17066899288599),(1367,25818917420),(1384,16860476166309),(1394,14183645126737),(1395,211743),(1399,4474620094713980937),(1403,15420849431117),(1406,34290913505),(1407,2199835731973388825),(1408,520199608588817691063318),(1413,44911148),(1422,30253331089),(1431,3500503712831706249),(1436,14041887299612),(1437,30249672849),(1438,7425738431041672204),(1439,960818743487814443528),(1440,13834129845393),(1442,28878585256028),(1473,16798347274957),(1488,12254120541237),(1489,12528158519831),(1502,8315625519996942),(1503,15484605245585),(1504,23376050819604),(1505,32002907849),(1506,2272956331818542526102),(1507,30252827289),(1508,33484271257),(1528,30255718093),(1560,4582213080711978536),(1561,17070934812789),(1562,2180831015188402379464),(1563,8422282870464655),(1564,25146768911),(1566,7294181519731857),(1613,30256742553),(1614,16383207119502),(1615,4602520034548204697),(1616,9998691797842457),(1617,25146769038),(1618,1587241039702798870),(1619,9998695281210393),(1620,4492423457056567953),(1643,16868814727348),(1652,548792224456107534854156),(1653,4041992712854515862),(1654,1626381703966952278029),(1656,8740317007768094),(1657,8740320218224693),(1658,7190825392955945),(1659,17068245721137),(1660,65398935),(1661,17141404625556),(1662,19526673770513),(1664,8989159102710946),(1665,4060994064919903384),(1666,17139791915673),(1667,10032979051555857),(1668,1984368699292531217),(1669,16039743163029),(1672,30240748697),(1673,8989153061072546),(1674,15692245060235),(1676,9575653082669576),(1678,32939009701),(1680,5138402540597580826),(1681,50419756),(1682,17141944658580),(1683,16860476164740),(1684,1959072183070367490191),(1685,2299507332198894180937),(1692,32928516757),(1693,7613109953178769),(1694,577126495305366597022732),(1695,4476100939863124116),(1697,4277625690750802074),(1706,8210144768897684),(1713,3717733468922723855),(1732,30646815381),(1821,147217),(1854,4295601049061874729),(1855,146193),(1856,7858645317483561),(1862,16035036089990),(1863,32123213455),(1865,4492142121536012441),(1882,17144227410103),(1886,15828877659785),(1887,12530342776463),(1890,7048439326121609),(1894,8389213334296079),(1895,17556945863842),(1900,15829951401609),(1903,4582214040905596432),(1910,13838559029393),(1911,33065618591),(1914,15829280312975),(1918,19527753808410),(1919,34290919640),(1920,34290911969),(1921,6058736368154),(1923,4494256488447059094),(1925,33484826777),(1926,1984368424414622225),(1929,13838566896273),(1932,5912387943879447048),(1934,168721),(1935,2713257416342033),(1937,1317130203128410641),(1938,11687544483518988),(1940,19526673773585),(1941,12955422050785840),(1942,1894291770786889143430),(1943,33481125529),(1945,25949985440),(1946,14389796225677),(1947,33484804777),(1953,7048439057683078),(1961,8740317818841658),(1963,8950868622981645),(1969,4259611773277149898),(1981,4257390680292219404),(2026,8421250732995220),(2029,3753268998083473973),(2048,3212766661833941013),(2052,7330603511881781),(2055,4475042306634838036),(2065,16042431721685),(2077,4185192351450550822),(2079,8600408595733648),(2090,33484819095),(2105,66974446),(2107,33484298981),(2113,7330466345558057),(2114,7472288143258133),(2116,17553719923375),(2147,19661701529105),(2151,4403828865614538797),(2153,4440175010922441877),(2160,2310084218940545655962),(2164,22279223282185),(2166,2519424499641710289420),(2172,4258306302629927437),(2176,17140997254809),(2185,2254762349932603035693),(2211,8989227815886503),(2214,16860746704530),(2216,17140733544596),(2229,8390129538357304),(2237,4295746327951757392),(2242,16799558127732),(2243,17143959761079),(2245,16654588274325),(2246,16173281397397),(2247,14868009003144),(2248,38133316116),(2249,8738942892453945),(2250,4476204769075349640),(2251,16040145817797),(2254,31863177915),(2255,21586252686365),(2256,17132664728712),(2257,3176311872643160589),(2260,59087561),(2261,66968763),(2263,30253355662),(2264,8775229330510472),(2265,7982875949593),(2266,174877),(2267,30255718605),(2269,213845),(2270,13835339641494),(2271,13833189533831),(2274,6836922257054852),(2275,8777703231672968),(2276,8847113526539938),(2277,16454879106703),(2278,33479309472),(2279,16935246204054),(2280,4475677003494018184),(2281,50686508),(2282,24608595625),(2283,8740317004098064),(2284,6556824359491749),(2285,15695473642133),(2287,16862759955090),(2289,16867604926632),(2290,16860746438821),(2291,16861283309733),(2292,199463),(2293,65392839),(2294,32928518309),(2295,2310156276534583318699),(2296,2253679302109797833253),(2297,7367300252774537),(2298,7448643595785505814),(2299,199467),(2300,8318658069502604),(2301,11687544483519044),(2302,7442766773364734481),(2303,12389946041485),(2304,2254617815286635663541),(2305,32929829029),(2306,12393570708109),(2308,16929599083158),(2310,8354875116201114),(2311,8777702150324367),(2312,17135753573000),(2313,15828877659791),(2314,14595017222802),(2315,21516596377),(2316,16655125145227),(2318,4085449005219357),(2319,17281662946454),(2320,14538715573294150),(2321,25146780326),(2322,11759150178277958),(2323,26488166565),(2324,5850967325210),(2325,59091664),(2326,14041903602308),(2327,8386479889666702),(2328,2092913033848825864),(2329,114883),(2330,30256763537),(2331,66974903),(2332,14536653850295825),(2333,33479303328),(2334,16383207119558),(2337,6836922120737924),(2338,174925),(2339,34288017038),(2341,19657938711054),(2342,33479309520),(2343,14041896262276),(2344,4511883240118262426),(2345,8777845511932632),(2347,11757088458445326),(2348,30256759449),(2349,7568867561991580686),(2350,2093335253306581512),(2353,25140472974),(2354,5984586549878076940),(2355,558200063828146558086152),(2356,4367592540483716258),(2357,11839786261130),(2359,9579986835216392),(2360,171807),(2361,66972859),(2363,7049264363806857),(2364,850136516596331980808),(2365,7047339143139972),(2366,170781),(2368,34291178679),(2369,7050432593597062),(2370,8847524772546700),(2371,45656336921),(2372,30256763552),(2373,5848275627016),(2375,34284585119),(2376,17140191948447),(2377,4401504215877573157),(2378,15695473642125),(2379,34290905205),(2380,34279874190),(2381,33479301792),(2382,2143431396337335214212),(2383,2143865151686605611144),(2384,7448935515048132113),(2385,38401764895),(2386,8777703224578117),(2387,5677775588994590737),(2388,14864923570824),(2389,33193800328),(2390,13837221048980),(2391,4494115958587740834),(2392,26749511816),(2393,4602449459640090783),(2394,34291184366),(2395,11635106588817),(2396,3500961729889246852),(2397,1792492405704369972356),(2398,2032968233056112547972),(2399,22967089928777),(2400,16864778488452),(2401,8318658068952716),(2402,33193800340),(2403,14595962014349),(2404,3811453721503374023194),(2405,11689678545656332),(2406,32928516740),(2407,14868010840712),(2408,11839114910340),(2409,8318657663932555),(2410,16864779538629),(2411,33350340276),(2412,17075374756020),(2413,32943220404),(2416,3536461239548154380),(2417,2093475991198667276),(2419,19662099986966),(2420,27418237485),(2421,4602202692574348450),(2422,30241013390),(2423,8989296944317602),(2424,10068163423644689),(2425,33472999081),(2427,8176061791425160),(2428,15692245060237),(2429,4902736167184380433),(2430,19661701529102),(2431,4602343361617167522),(2432,12390349482628),(2433,8989159106643106),(2434,32935873173),(2435,66972893),(2437,8989157364958370),(2438,4602449462601280162),(2439,4602447398061304482),(2440,55447416351),(2441,34290114223),(2442,520199608483262426000398),(2444,11841933744778),(2445,38267547167),(2446,16447085301386),(2447,7982883289625),(2449,8988944883603087),(2452,26146316539996),(2453,30252810385),(2454,30251761809),(2455,34282487967),(2457,8951426734153300),(2458,15491464528529),(2459,8738255412701750),(2460,2887520679655385105),(2461,13286388872337),(2462,22962928639519),(2463,4257600674257446925),(2464,25140739731),(2466,42024595),(2467,10106306902647834),(2468,3068225482391837226),(2471,8847524773337796),(2472,8987851014889122),(2474,15147331820165),(2476,4902630611648519176),(2477,4403268670215762066),(2478,4475501975794968216),(2480,37730662932),(2481,17075377134260),(2482,34279880367),(2483,66942575),(2484,8989219225161350),(2487,13286523088527),(2490,1644936749329871821354),(2491,3212766672973224491),(2492,17552508808857),(2493,2309849961116699009165),(2494,4257672983957496877),(2495,14592727389828),(2496,4257672570829038637),(2497,8741142453119027),(2500,3500750622851404937),(2501,16448965138603),(2502,16448965925035),(2503,2254760378779105778212),(2504,6274935692226608),(2505,2309849960698873192589),(2506,16448964613799),(2508,2510200354716362482188),(2510,12392635386509),(2511,4902736442195976712),(2513,17556665624210),(2514,23128252557),(2515,16447756654218),(2516,17144229513944),(2517,31328406153),(2519,15420595675727),(2520,8315765919869461),(2522,30252806801),(2523,3680999869645070861),(2524,20080727443981),(2525,8950049656045111),(2526,3826102573794101790),(2527,16036109831814),(2528,16448426692230),(2529,31317904009),(2530,19662107328025),(2531,8315613968881189),(2532,30254925972),(2533,17556546373836),(2535,4257602194544286250),(2536,8315629272586789),(2539,34290913433),(2541,32808217284),(2544,3897947000169374865),(2545,25953123993),(2546,30254924441),(2547,15487834337940),(2548,34284602015),(2549,34290919649),(2550,15486488490641),(2551,14537478889829919),(2552,33065617046),(2553,2179892115261703333900),(2554,12875144177811),(2559,11978433175173),(2560,5660817893910927901),(2561,2356489518816870354594),(2562,4295322396969738382),(2563,17075377105061),(2564,66958011),(2565,1952536255923265259466271),(2566,5160506106352254490),(2567,14246448280721),(2568,9579994502144524),(2569,19661701529113),(2570,15761772471954),(2571,8952248683494943),(2572,16860475116164),(2573,16311526185131),(2574,17075375806644),(2576,17075360851621),(2578,66968759),(2579,2179927578348851841556),(2580,8315765930383413),(2581,10068163423646225),(2582,8314526829172761),(2583,4583130353947937304),(2584,5921439236297348),(2585,33350342324),(2586,56979122),(2587,9575653082669580),(2588,17553723324064),(2589,8952248685592095),(2590,4257600132967848465),(2591,8315625251559953),(2593,4006810749039628455),(2595,16655125145237),(2596,34157218490),(2597,19661703626254),(2601,3736100264967216262),(2604,6039122466071680026),(2605,1425850945823847446),(2606,6450788862075534),(2607,30254885445),(2608,30256766665),(2613,6450858252650632),(2615,14501465305652232),(2616,16315023724741),(2617,4902630614198654984),(2618,15489718126728),(2620,510976471268150377484868),(2621,8314525739932172),(2622,34288006839),(2624,195441),(2626,17548074373782),(2627,2310064970197959259274),(2628,3970782161124006538),(2629,9998689912501265),(2631,8318657934729868),(2632,17144227934409),(2633,8072368135432852),(2634,2301059709731463063719),(2635,19526677969434),(2636,62232621),(2637,17069848418829),(2638,10106306902643738),(2644,16317309628629),(2645,8951423206175253),(2646,30256738961),(2647,12392635386517),(2648,3825820689723588127),(2650,14538715573272081),(2651,17551303466641),(2652,2180758780640098328716),(2653,4185544539601449621),(2656,17143954774676),(2657,8178672192017032),(2658,15692245060245),(2659,16035842443925),(2660,1178105532474597271749768),(2661,33481150168),(2662,16868808157349),(2664,8739903852257807),(2665,2301020790438196451913),(2666,16866929109171),(2668,26128998774843),(2669,4440069457809858217),(2670,12964287406448688),(2672,11979107934351),(2673,4602520039787431074),(2674,34279878319),(2675,33468270233),(2676,25950240401),(2677,33065624711),(2678,34290909856),(2682,3241229961411097),(2683,17273598859435),(2687,4422057950488651924),(2689,11547631627283976),(2691,16861284100275),(2693,2106105421888470725265),(2694,12805221734031),(2695,25950240409),(2697,17548610459295),(2698,4187445390393037476),(2700,4474831617299356703),(2701,510865574243478872270860),(2703,23666706056),(2704,25949454481),(2705,25949450897),(2706,12803069782666),(2708,14179604701327),(2710,30251761297),(2712,33482459829),(2714,4257778537478040204),(2715,310071218169265385156247110810),(2716,11052161374640666),(2717,17553716244121),(2719,4493056915609301650),(2720,33468277910),(2722,17144220045977),(2723,30253596313),(2724,28395928567313),(2727,66972883),(2728,8776951218156200),(2729,16035843758245),(2731,17135485137555),(2732,8775501788309145),(2734,8318177032639689),(2735,93859),(2737,12874072276625),(2739,8989152116556953),(2740,2079111937008140),(2741,34291162799),(2742,17131724417033),(2743,2263931329684378308758),(2744,10002611217642513),(2745,7611458537465989),(2746,8777841745670793),(2747,8775298040541844),(2748,30253593233),(2749,17141403320991),(2750,17139791915668),(2752,17141406466705),(2755,11759150042456590),(2756,11686719444245009),(2757,8776741021372569),(2758,34273575071),(2759,4476207318684493996),(2761,11839114382980),(2762,17142330241684),(2763,16797136160921),(2765,16039741299332),(2766,32946117292),(2767,3100080156195353),(2769,5439181568529),(2770,5849485163033),(2776,6058736369181),(2777,34267545230),(2779,17547939893415),(2780,9857678891561489),(2783,4259152724754768524)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33152,get4 s33152 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33152 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaac883d548cd2e3508f41544c72e4f6550306a9e594ffcf0e83987763908e363d593fd4b4c42a4b454ef11f8db1537c1920f554db1c381927c454b30ee88ba9a3a82550dcd6e15493ff3b085454f7d3de72d461b3d786194f7d3de6419c3e9f49cbd4f7dc3e4f7971672e843e4ff53df72e9c3e4f7906a11093ffa769cbd4fbc73e23253df60793de72e84e672f53df4f79ae670f93ee66c8726227822e6988e1a06f8dfa4fec70e0649f214fbc22e70f87122279a6238681be37e81927c893e72319eb54f7cc560ec9c3e073a49640685a642993ca6d5889e69853cf0b889854f0c19279c461b0f18c7e939861a8d553bf2ab81ce97d93b771da4950dfc37e72f86d273b437f0ed8f523159cee91d8a862ae8ac237d9c9a41a8bb279480e6401900a40490ce4198fda474a73e3de870e3a79a8aa81837e2279b794eacdae1464b7f0c1896919dcd1a19d451f3168bb696ca0461474b332ec80ee49a4a672eda83aa54851d05dcc5e2cc40c70318b7e30e8a6605d53a79e48a0e915502b40aa10a58953a317c9e414e7dfe289987ba88c4643190a2127bd85ea85f537b4dc936a17e91e54dcc7a61eba71d4dadece84c85fe859475f102875d4d9c43695b53639bba6e94ccc8de17587a61eb922d0d9de8277183667c4532b3038c160604def3108ded4c7e82e64b531b0ed98d1070c03200581c1485d2167e9521f1028369236c8da0da48230b88821341d21e3415317009800e0c8531388ca15217ea29d4bbcdfa82f52eb95ca389341cd0684d52e70208086387517311f870a84d4da736991714b8caa223989e9171cdfa19f85c6826467f37ea089171c5de818440b4a5867d05ec5c6a86817a10252df01ea786693827d4b3c5fe87952cb4b29fd288587ba87f52cb4b29fda1eaa2094b2c7c61eb9fcd4b0c7ae4a852ab7f285fe79f52a387e9f0a17fa22d4a7c5e67d6527b49e85e217c9fed49ede821799e91494c34611245cb17285c632f9a29174c5d252384bd493d37a4dc40970258ff5492e2a68b187ae8ba52333c599f2211467f19f923218099d948cdeca17b9eed45cd17284e521f9e8921d48bdee6178a12d487e11e179a17d485cc321799fb947ec14e551a7713eecfba47e9d0d482c5fa9d886eba1386e947fc5fa7cc87a67cf51fb47e85fa76987a676d51fb76487a67634fbb3ee91fa75b85fe75451fb1e98602769412b04a8d9e1644db30b88db147dd1f647e9fe21eca23147ec7be1e99fdd47de1368009fa547cc03200581b52d7cb5e7c5517389b85ee87b516b004a6fd0a5c1660a5515f1eb9d55446c39243cc0760c450ef1ef9d0d413c1921c19ec93e5c346aa04f7f149a1351f2c7ca7f885de7f445d332f8cc290c85d13cae2ce80387ca85c4f1f0eea93a9514ebf34b9b1136cc85a7eb4da7369a186177a219369c5e69a44d9b350a5f135ac5624234d4701e84ad343c5ee7fb4d079e3a1e930cdfd67f285fa7e84bdf26a94652d7df4617e9ed52d4e0be29acdfa0da452f22784e5146c51a81da06d146c51a82e8512817451b146852e814435b22783591e4c79220d4a57911a8fa1de879335b8791280c336a2d49f730c83ca8ef8a3d1e4c4fa13f8f26a75478f3498999150e05a82d87a6829435b1c787322258632150878e672835a91b478f65c99c24758efa660878e6638cfa617478f475a68a33a878e0c68e1d150c632225871e1cc85da150879227da0b2815996e1f087be5d0a0d23529f9527dcf164758bca4b59d6a3c7479317687321c7889615084e618c89f63c2879228049f717687321c788961508632295a68a1e389f5295c5da1cc871e225854218c884a2f28f3ea8389f75d089f5280d74265d454313985422808f1619d98620d6877519de68a0d584164c68f2a909454319d97626568c56150995674996626509006252a50e6588d0665945434c788b665a984e150885d280d99222c9985139cf0e139877527dd976a76996d25ac436043839d24ec3428df49273188bbe3fd4913108833e485a42d212d85a670997e662977221299c64cb9332240e7ae528a615235ea7237e90b221bd1ba3de484b22d99c659a90a2ad2996e12799bd210cc62969481f10d811e1cfaa161608d2e163481ba949a51204e7da10e811e2f39a761cf977e0d0833a3af808e47594351f4c9b643b46d79c4839d1b4cbca5f846833d7888d19fd296852a1f617a9f21199ca4a2104663173817e17283ce30e405f180805d196e042815881281346532e78b760ab82aa0ea4647191865284885f27b5465318085ee7be46477d1a18617aa219190def617c8602847461b2e08a69175c5d6186a24a1e9a14d186c7c21eba131184df0e1eb9f25175e26684d87b688c457b88ea2561eba28115dc35695d4547957827d147e7b68ed9081134c42645744bb8da9781129d19a3aa449b0da841337e9eb682285ea81844072ef8ba1100cd2e15d8da50ffd32a7ac421f0fd8e529a88e4907bcd3a1919b11012c42aa0740433bc9025) (ReplayFast.packedGroup 6 0xf68dfe7d3540f12993de4a6906a0df940e50d8896328540f251940e218966264854374a6906a03984a64f78aa625181960df889641a84a64f7836a38681be50d8dfe7d39dd21c9a3e552bc8628d59922391ab46734540f5c299254a6c37e3aa84424a6940e9969c99503ceaa11088629969c954d1d92221899254a6ceaa110837e12993465039cee91d8a862b09cd66499b024a6a4e23c0540f11093de93988ca2dd873a326836a386829e502c19ea3d53473aa844232a512310c8212976511f4d199250dfceaa44884a64f7a7d25cc9c16447906a10ca7d273baaf62a1940a0df9cd5502c3b626a8df64d0511f3d483b610ca7d273ba39a3058e22323a65a99d9cd66f29c9a6c088b238ba57e44790b6437aa728e99b794b5cf0e98951233aa9122502940e7059d9e70451235248eaa44894ae41a8f5212993de3149e523ff901257391d24b58df63de8eca9f597154b5cf5231492d63b28ead52bceaa11094aea76973152bc44291d8ac22f28f5212993de314961e5889cd652b901a37d8cae94b8f79588c44299696227268df64c9a3a65d85623110a4762a1ab023048c5295a8e2651d91ba37d8c524d28f79587c44291d8ac2ac08c12996a46e6499c9a735832e4c28caa6c0512352484a64f7962241a9e523ff95ce58784a64f79492588906a7948ffe73b8f523148eaaa12a46e3898c125ca9122a309cd15caca9251d562373b972e3aa84a64f78442996972a72597666489cd237d8aa25888ac2838889e386576731489aa31a8f52648961e6f1901a22d9d3e3f8572b11084a64f7919691b8c12232889e3248c960aa8e1a37da86a1f6a8595c5d9269519bc9593cf0e9d4a79552ce6364d454af6eda54664454930ec83b66334eab49b8ea951ae80a2b654370da8e1a06f8dfe4c1c70e7c8529b6c092267354eab60d9c0e0ed972a73984a64f7929a6f0930664794ae52a84a64f79cea3c38eaa1dd842a139a0e630d8f5a41a97660658aaa794a5de2de900a724841a3f680e693753070ed8cfa9519b7240685a6a4ba3a54a6dc0e7398f163d483b65ca94ae52a84a64f78df673aa84a4659a261dda61e7248c363d68f56a1a94361d3991e14b836a52c93266bea6267335197000a46d3fbc3b6a4b490331583b6953aa71235cf5223544a7129978e3fb94ae52a890273a4fef129978e73946d3a458369136c4da4a644a712986d2317a5363fba87273b4fef12986d2995906a94da35273ba7d244846d349b9ce6703972a129983652b94aa73a8eaa64786d27248bd26899bc233e9b7277f8eca227a43a0da4eab3c3a5651b4dcea3c38f5260d86d2733a6266be95fe22e836a428889e6dc46d30cb9cea52b94aa2a5930a6bea0e61398e263908e365dc8ec222788ca433827e0da86f24658d7a37e8ea9129cfee129946a1b49491129cfee129946a317a352110843241a98fa52488629268a864c154938d49c953bfc27e3c28efd3fbcfee129946a1b497e22dda4e673b4fef129946a10c9492218992651a8c5e524a49a2a18bca1298862110906a7358fee5cc549351a8432648972e51a84a673b983a0ec971551ac4a649bdcea2189ce53fbc32e2ec8c6e24a8fed44acaae2ec80e6074926e55244a7129844241a843244aa3523179cee1b4a49a2a199264c1d7327269cd65938bb203981d249bce6e258512b129844241a84328d491221b483f64c186d20fd8f0e2f2912a49ba60544acc5e9268a861b4a3520fd844241a912a51a9d9d44ac3f63c38bca3d18d7a55294927675123704972e60e9c966488c562ec80e65989122587901a169961a0da889e58851233c9a84a9898e2673481d225844a77039ce65ca94ae52a9cea3c384a6647842a1dd84e6839906a3048c2e30d8f5a3d58e269779c922ec80e65d98b7a10681ca2589cce2988e3e9758ec2a989ec609f49632ab892aac3912244a90ce3f789623a782595d9cf0e77f8f463568ec150dc356211943610644a773a94ae52a84a67249a262f49bc25d98cfa6dc44a70fb844a73a98363d483b65ca8bb21299bc24d3a5466dc901e4339772733a96e6be95fe8e957730cb94ae52a930a2a59afa2cc93fe66f57673c3a619400ceea98544a773a98363158f520ed972a52b94aaa12852e1398e260daa61e37e95fe2de9afaa42a96e40099be733900a1c28d7e2a584a55d8db7a6f29c9a5d7cbb24d357170cb844241a88623d787768d48b763c19c965f88bb22fb9cd15c2d3be6c056c722d859a3c756af2f29d9e3c39e0200a8cda11b801a11a8f4636a8132160569b0f5966f73f825d4c1d3067679925598dc964ef9afd593d7327269cd65529925590cc7ea73a202654563f9a2a57210544db0d18f2621184daa1288ca1f69fa9588dbc633e9b7555fcbdaa73a6f255f467f166867d400cf2683984e61dda62638d8e42aaf8c1230b83f60878ec2a98827e34a9001587dbc69519921586c3b6a45561322ca801569ceca7854f030768f0155fcbda98784e555ee74e1045547)) (q (ReplayFast.packedGroup 6 0x71143bf37d96ed0d2c34a0ef99d5603e2522c2a2655ffc1be318a6f55f9c19e37f86055f3cc4a31493dd5efc74a77957bb0b9876d5ecc42e07da5d95eac42e3e1578b9568a495dfc63a0da54a70c6a01d507e4ee52941bb2ed8c5a9aa81ba35d941d47ec5ee47e524717f9245099c266968415f3c59d69052cd02057405f052805d41bcf5e41b429718982955dccb9e82a47e31f8a8412c4cc4a2c4478707f97fd0bdcbc21e1408b022ab35047c11e0bd418f013818d24bc8d224b551f272951d334ccd2a4a496f32e896d478ea3ea6443c347883c12c6cd422c6576734cab1d552ca9a55253cb31593c95d8c162a44574f12087f22cb572f0fa8585368e046368572b2a394755c5c7da1f790815c1cef25c1425f0398a9a097570b0c3853559ec3463c9978959dc2fa9fa51bf645892a63f47371cd836914ec53a46f56431669a8d33de3928708cf5483c2e262250df0eb966d3cdcf52437491f2ef8f350c2ceee0c247870c1853515de502aaf8ed90c2d9f20c242ff900a04609f42132ef8eee0bf411708483f62ef8f160cf883e1e188462bb8c7e2e899460f1821215d96422928116958430b3bb9a0a0c2920e20c891e09f566f2bb91ae31896638e4aa6d590c2fa0c1a571417cf12417a39292849072418b3958ac42e4755603a73a20245b554703b9ca1148c52287251ab91391a952cdc1e6c2859a6a454af11b84721b649372b2893552acb2e36a54939068e111dbcc4a1db540f238940d047c11e954543731aa591503c9a628b53b70ec83b663553b306584b94ebdbd267184c66c244bb12e83d5199c33e31f8bda107a7c219983be61e538759b9619381c34203e83a923ece0628d8a3a23ea4d13f5cc5e61a41c72aca479033cba207180cd084c2123f54afb0bc93ad199c33e2f68f1659086eea9f93b22be82ce19953473cfa3c63d1476f1db97814bacf160d195453dcc7d61024e0b3dc89e1381ce0a3814de32dd8b9e37852d72bf8ed68074f032a58f014a6cab28fc4d1f0d58d1d49bcf26777511f444a68a0fd92e9444d27e0848b9e10550779398b9e931506f0f1888d2a4ca924a647fb10293890c5c476006803e11a83161fe497325c8a493fec2f251c4edb39183f63b64fd33b68eab412a56933ac2aa28d4c870ed938531dcf0e0d5a5229f89d9d2ccdbee2a59c012c7cace8db4ac738c8ec29f54a6f3c38f8e39183f6aaf9d9d25ad33e3059a21096c0e62a6825920eda06944478b07f9c61129e67a9389225019eb1a0d58f262b18c86019a84a30d8a6e90f437f2cc80ee3fe90f907fc1fe129983e0df81fe4ce9835129d83a07fc37e07f883a1e2896a49ba4760df81fe218a7c612993de37d8c7622595122c74c776f2992631d88be6c04c776499bca6c083b20cd8c76a2d906a2b09cd51e2c83a0df878a07f483b20e9ced2c7d06a386951d280c3420ea483b0df81fe20e896a2248f5e739a87230588961dd88ca8d58f1a962916a8c5a74e1a0496b10f926d20edcee07f883a49b43030c0896907fc37e07f8cea739905a73a45b30678dfe16686f6181906e41d90b2444a59658441ff07f949212993de0df85b241a819628098ce6ae8aaa31da86e22f8fd26e285a6703aae29f34a034f78a026499e3e6c04a034f78c522aa8f5237d8eaa10fa4b230484da280989264887029f5a7ae95a8eca35e8e263dea9027954a030659e3e52c9aad16cc37e16c9c16703933a70445b30df843607f949212993de28099266c088ba73aa65a7268aa273b85b24848ac26f2a66673583365804a030df843652484a64f78b1e4ce85b21368ac26489afe7349bc622e8a012c7c37e52484a64f784361368c526be911e6f08f5237d9ce62f69dfe3b28f7a23591ba6a090b222790de6dc41ff07f92d60df843e12993de41a81967998b1d4b5d5120df41ff0df84a607f906a4f79c0e3aac1964d490124748f523148df63de8eca73a948673941ff0df8eaa07fa53273a511f64788b66f04eab0fd9ce652aaace73a437f0df8eaa447a7d260f511f0df911e5f9837e60f837e2189839447d3460df974e0ee962a0cb8eaa12993de4b584421cb97aa22ea8b644753474d192d70df974e41a83ba3d484a64f78c4e58a93e260a832e3aa8aaa4b5980e2f1a8c22ae89325e18c0e29d81ca0fc90223f6983e39197aa9ff9a3203490d94b5c37e5d3962a4ed92d65ea53b70ee9e454b5c4a64f7837e5d383ba3d48c4e58a93e260a983a4b5983d4d1d6763aa511f60a8ac291d98392c7d3de38681be2c7437f1299346447837e3aa8432225906a32893dd4d1c37e3aa911e12983c699da7d23238e5699984324228b7a33c93de326826e225a33a0da819e37f9f554a6c19631489aa8fe9679447d11e0df972e2189731447c4a64f7929a41a81960df8aaa447940e4ed9345503dafe2189b01447c4a64f7929a41a8aaa50381960df8eaa52b9c9a4478bc67358aba326889650d56232ae8c994edc1ce4eda86d587c8be31d543712993de38681be) (ReplayFast.packedGroup 6 0x63f991668c91be6308bb23ce8c6a2148fe673d914518ee7d2315a4562a183f68d4889222797064ed863a0cb86d2a1583f2527853aa6846d3315901a16986d118eda32635863a62042eb07584ca9f482528d481fe0ba82e68d488924ed8faa40190662c19c8a645832e3ce4b0722493b63ea8ffe573889e312a352a1598fe68c98d66208a9a18e44cb1329ce1256c3b20cb9aa1132c252075a352256960e47584322c1889222793b664c9a964f284caa154b0764c9b864f39ca5256d60e09481d607f82e68d4895a3be831a0ba84327e789873b59b850bac2e60ba495b07f82e6227836a06483d64028fda729825f1c3825d0bada1a94391424048faa0f583b24ed81922259881094d632075a352605951660b8bb20398c6a2a6892a612a7d25d5832e074898692d82da433895a238a79207f8ae60ba8b062c28fb65f08f06224889e95097ee5e68fce46e8f52096825217f8f7918ec70e4e141d7317a35271c81d60718ab226d97e23918c962dc8b76111897e939820e229863a6a6a50657096fe70c99ee2ab80e678841d78d481d611191d61e296fe60182e65709c32715898663c41d75bf9c722d988a268298060fda35251395c26f99c327159b9e3158aae0ed8bb2039892a0cca4f269382da1e2a7925c188e214e895a6b490e60758e2e4a04b6771c8c5e2d98446a1c4b6771c8f5e0518c5e8d48c7293983c641da3562dd8b823c18f2230e81ca322997e2698a8641b99ea1e296fe2b98bae70c9c566e78c6a24aa4ae0cc8b65682e84a4be94b649b59eb5c5a6b95cccc4667a52732b0a2ed470d27271d868504cd71e313a85e5cc89e29229a0902cd1c212080b204c5abb897a3467c45ab7180a13902ece1aa1f40b302c80ba8e75aaf0659bd93e9cbae0b98fa60f559f70b682e667d9c656a8cbae3ea82e63e946872a786856a7c4721025387064938516ed4ae16e80456a6ca2e1938a31368d1c22bb813e04ca53a02c8da140fc2e640f9f9968dda365e65a8f7ab9eb568dc1be68da9367c85a8b2aa8aae7095a830ee93e1699db4a2149ba1698c8b66ec5a53a018835503c3b231b878a5038f526f9503f40f9eb553ec8566e7540f2b98c4a0b9940e0f7864e3ff9006438894a26994fa2c45a4f2eb82e63e9a32135cdc6270c9ad27159a22711496f25b8d71619e7766e854936a1a4a652454a761994a54b5d7c258c82ea4b551375c08fea63d42279ed8592160897a35982253fac32e0ec8c4a0b98fea44d5a3f5d3878a312940d68dd79a1c3951568cd8fe039952d2a5ca960df594f0b9a6c244d540f503994d68bc7da20f4bd75e78e1a06f8bd568adbf27049c066b09a2338b917d686d58262b9b4e2619b692f7dbaa6f28bde6ef5a0b3b5a50e37b9711681d13e37b59ff2a7a47166cc42666c540f4019012252940d67acc4e4f753a34e89dc966ccbce95453a34e89e11501cdfa77b53434d080e203a970d4d0d5d603b94f125bc96e17b85ea7d54d7388a9f06180a12925be19a17c9ee1141dd7a35c80b6746850666c491b0ed9341052c056052413b39183f611c853901fc98201f8daa246813a25b4d3334ca0ed3acceb2a034507797940614159df003ab25431c08647c8312431461f059861e98c474717687453cbc86271a4e4f01ea83125dcf2e3cc897639359db17681b503dc0a203d548352085ad675ca822b751a730491a55accc12942502b40a96b1673cc1696159cb3d68f560c759bf1b0a0e566ccf462f4813d664cd2e1a74cc72ab8cc5267e3d62674ba38d5a9ee3e244072bb84050e6d63603998190e3c39a0e38ba15e8cede12346fb5e8976e1be9509663d3f609f51a39218419458cd5e458421b1618d6ea8a41c70718b725f840bf08680be46840f701380f546dc2ea07f4e4f04d813e2f691b502fc0be086461737386161aea8361988f5e3938e11661cd3694a59836e69ace13199a165fca628e546ff66886fe6b3596f56f8712668596b5e8870254256232f19621659e75e7218aa272a59632a895e1623dcde38b9b095e9dc1e6f488b26c2550f5439ac607381da56e550f54998e6075988d53fd7a654381da53f57a707381d25e9595f5ed8e2e60c595b60988e6606595754281d25fe564370696426c1592767a9995648cdf6638567337e9671485cdfa37d9a65343cdfa4bf4b3f1fb87ea2cf4c334858c321778d0d647e77a638591337e9f99503cae62c4940e3005907549819663858fb17688a9351cd4612b808e0e758cf56891aa12b58bb501ab15346c42a34658ab11f9d31628cac27d3a58e8bb589f1e99f0d626eb4671358930b39149622c19206795b561ecf168c5586b06a916e0ce83425405863380a5c5617ce1a37f951d1b6c4ce92545bb16e86e69e086d9616c2f643742b728e82b626f965d5d8caee5d8585335993454a6eb46715463f21f883d18ecc5e18f863a4a6584f0ed876d60fd5c603899a960ec2da0b9a98207f4cf72c98cf560dc2e64ec582b559889656b581f3d49c21604cdf6))) (q (q (ReplayFast.packedGroup 6 0x2ea85ae2fb9062205800a03680a9132d7923c583461f7883d0fccc5e001978ea5695c60018bce5f8978e71683d212483b231780062f38c8a2a1978e8d481d20d99a462269c721329c363159b4a6e8a4520cd9c660fc901a40885a632b91260f7ab0e92b82da3988bf69949081132c0062f397e20fd8c5e8d48c7279797923c58346a73863e349a5b63588a4a3839661124cc5e001933e5e398f50f4c0062f397e20fd8c5e5e3a95a8d483d2124980654292ae5fd97fa3c387763d58f5a000957e57e8b365f28d7a95787860cd976e2ea80ea59f4493001978e60243d331780064cf978e5d2437362e88450d9c1d20ec819287688ed0cacf26aa79679097e6ceaa441d79508fce1a14007001a6562c784422f296fe0018b1e2f2a65610b84422b3a45631781d6229980650398f1075cb1e2dda4e62c78bca995844271c41773c0a4e297e40672ff8f79001cc5e8d481762f28c8a5f88c920fd806610c88c65ab800653d83f65ab8a862f28c7258d965a0ec81d65c997125af81d291481fe2bb825e5a588965b98cfa5b490c23c58ede3d1834e25c8d660ca882e4d1930a8ea96a9097c0b24f241d72a188922278c565c996e65a581d258680b373f88ed001cc5e05d8bca32480668d497e20fd88c65ab843202c951a5768bb209795320ec8006565934e56140075468c5e2f28c9210c825e54c83b28d495da2ec88c65f883f631c90c23c5815eaaf8eca3d1a5b68d981fe3b795f6561ab3e429885a3ff953e573a55e925922607295769178006075425f3178bca3248432546889254c825a76fab4a07f8eee60e8c563e7425b43095423b2a36607f41d73c58f4620da3aa61440b331781762f28c92019a3525f883f623196ae10c8c8a2a181d60f48bb203980b2097825a0ec832e44a8c5693c82e26db425b2ec98c6646833224a98b20b888524d3825a0dd425f0f480e62ec8c5e2f28c9210c8c8a2a18892227825e0cb895a07f8eee9ed983a09f88e23ce8d7a259425f0398a86315836a1c3938663640b305d80663178bca324a3525f883f623196ae07583d2039843232290c23c5815e3d1849296d825e64693be25681fe5e880b20da88960d38d664d1a9b66bd40b33178c8a2a181921c3969a0b693a602c8365097c0e62f290c21248f163d18d7a3b28bb22a18c720dc954a78c90ea43ea3763ec8fde52581fe5e8825e0da88960d38972359832a4d18f3aa6d920d097c19209744933b28f1655087de07f883e31282e60caa4610f4cc5e2f28c9210c8c8a5f8a352124889e0f444932a199020cb836a72383b2074a5e271d88ed0f4d90272383b2074a49640685a64299b51075cc5e05d8bca32480668d497e20fd88c65ab843260681d60f498325f6975a5f1885246143d36068f163d18d7a60c954a5d641d78d48bca5f88c5e324981a224889e07598322f28c5e32484322ec9746039892a5fc83d2abe8eee9ed82da09f88e23ce8d7a3fc895d0f4c3da1c391c25d641d722780e623190c23c5815e55087de3d183da20d8d6636a84de15b8e561c3995e78b406731781762f28c9211181d6019925a2f282eb5f882530fd9d9d019c862228849e019906a5428c86566406721888a21278bca5f8a35209482ea0398bca5f883f60f483b601983326a8943a76740673178bca32280665f883f64f59d9d0dcc7020dc43d32188b550bac3f60ba437338b9e190bad2ae76742532288bca5fd9bd60ed9dfe1278eca1dc9c29075d70207588a231781762f28c921118c8a2a197e28d4980a09481ca6519c5a5719c366e89b4a699892a2ec80e60cc83764d382e2096d47e3f98bfa39ba441094dc5a5719c362ec80e62588e6e39f9e3278e8259075d70231781762f28c92111980a5718c562f297e28d481d60949c5a70d9ba267d9c6631a892a2ec80e60cc837293c84923f98bf28fa42535509c65075c1c670d9ba203983326938fa66fa819255741c73c58d563cf8eca1dc83b66fa4177317a35207582522ac97e2325a4562dc8b762e9843207f897e07181760ba96325aeab6259542eb07f82ea64c895aad895dd0bad7565f09816545832e039a515071c9b698987769ff800222782e905dd7e22dc897e3178ab232584322daa45626d81c68d4889222782ea00480169ff83d238e81763daa89242b8fd50bac26695e42530758c5e8d482520ba97225c394f25cfa7d259583b22a68c5613280025aea46e1dda4525b38f1a07f833669fa5e20b684cd132c89222796e25a493ca3ff95ce950a54619b42eb09483f6075a352132a7d20ba95f2575952e2ec83b20cb86d22038002560a46e4d39591203e7d254ba3525759222224970656a853a4c295711b4c32e0ec95d624a8bb231a922207f8ae68d98feaad2895a3ea80d24d0953a3ff95ce451a3ae489880e55c959214e872618ec4a2a3542eb07584ca9f48252317a3520baa4562a18c5618e800291b87763e2955a3c18f1a3899a7e0b6a4ee68686d20ec83de3ff9006a5a90663ce9c891b4d55a) (ReplayFast.packedGroup 6 0x91591d610b95c60718196401900a4198fda441863e70d8bb203983769ac98726e8463f2a18aba7929c59098d7020b8a50e450901220581c767e95c5047d80a0019c4a31580da2f282fe7198ae604798f631b81c60949c362ea88e609895c618f963aabc9ba27168a8637d833626a892a1938e16268426323998f60ec82627948aa66e88ffe40283365739106973ab125579865094cdf609495c6095cad2abc42530ec81962aa8a927949c5a4028cb28d78fda66a81ca1c48255071d8f60ec8bca5c0913667da3661db8eca70d8f3e09f8f163679ba221599a9047c0da0bf9c6651794622f28006071aa8e290842666c84d209499520479d890bfceee1a182fd071d80a5c0800671281c6205cc8ea969c5a07a9c35071d80a036970267d80067128bca571819607193b20f5866e6e89c364018eca0cc894a3e98b12034a54a60f480f0fe83b21db96ea2919b3d1d8d89a41a471b3b290061b4c94a52542ff3bb8bca0018c5a0bf4687915a7b625e827d19bd49645090120b987720f583b66229a462269aae566464f26a892a2a2914644089e118fe95a302843a9968bca31c9e5e5e483469f6aadd133d6360e680e29799775098d7920d182621fcaad9094ea8e66c825213443d396aa32e09f42633c58f463cf8d7a3b2a4b9094c7f2262827d036c25271c984a0368af207f80065f3925609883d25cfaaf22a189867298dee25291c616b836a22584cd16bc19e61843d30988252001984a71c80da2bc81fe11092562278e1a0f488e60da819e380973eabc8a8612289ea7d2910a0a4894a338839d0f4d25672942630949c7261280da2bc81fe00197ce0f48986525a36625299324718262133d81e3ab43d309480066129c720368af25f381fe495889e0f48369124c19e380a4ca2f943d306782e672988e60f497822fe913a4418e0227c40db036960d0fecafe0b990290fcc19e0f7ca8a50d910227943d3239832b0b98b128da8be5089e32a08942ef24a9175098c43233c908a2dea6de0a18c99097c9aa2c340db0019c72036a7ca91591d610c984a097826222593b67329e52401906664cab465cf832e6e19ce20b88aba3ce9ca5098e4562a1822e0daa9363159cca380826264c425f6129c7203691d610ca4562a18006224889e4ed8c566079cca794900a4049106474836a380825d0afe59606242634f2900a4049106474a596097eb12062e8be3de41774f89831036dc72001973261281fe2b9817610f82520978efa062889660782be036864e96382624ed898683ca0de7949d462749a41098c43e2f38006290833e09883a9036c2be71c984a0978252065817610f81fe0018efa0368f767af42bf612825271c817610f962225a9932ad19ce1062d84a0949c7205d843e0018189097c0066129c72227825205d843e06242530019cc905ddc7261281fe00181760c68efa094825e0af973e0bac2e67e7a6723dd864e7e642bf0628251097d84a0019c7205d825206581fe08b8432231825e06f88964ed9e52401894a5cfa50e6e1425f3be831a09796ba3b582f27a6425f3be82e60f59e9a7a08ffe67895ce256823e92542533be831a07f971a6d799e60b98baead89f9e10c990905ddc7261280062279cca05d818b08b8ca105dc00671c984a2249cca07f81765cf9c2230a9ca505ddc7261281fe0018892732981e5cc84324ed9e522b98ffe50d95ce5cf9932738a496072a35d036cefa7af9eb63b5a8e29709b4d02ad6ba3b5a5c65c3405b0658c522b98b12300943623889ce715a35ea08a8e9002c0e6a3940073178006a5680aa5e3805a566933e54983d200295c22f397e28d495b2036957e562a54640685a622d86560ec8c6e27288a22298b361768c563d4a3224d4906a9f58f1e0bb814e2b98eca3719481036d5ba549956a5438175016c0065e38bce5f8805a0029c5650c8251016c0aa00283d20018bce5f883f63178c8a2a199365e3a3520168f0e03681d20d99a460628776000a7d61fb8b5609781764dd9d9d097cf0e1dd8f5a3d58c260fd8bce31c9d9e00a8cda25093460e3871a478418b8d480065e38bce002805a50882e9036cc5e001933e5e38bce5f8800a01692f2094405b02a800a0f48c5e0018bce3228a865f8933e5e3a35231c9be64ed9c3263c892a07483660ca9b9e0cd88b698a8e2a6f998f26e7a5464088fda40690b616988b670c81d205d94525128f523c78e7e8c893528cf8686016818a1d88fad02ac00a0018c5e5e3a95a3d780aa21795c102ac00a0018bce5f8978e02a886271540ab00288628d480065e38c5e4cf8bce0f4800a3d781463228a8670c98f26e783b20d9825e0cd87766918ffe3c18f1a2268bee2ea8c561e283de0b69031002c006317978ea5695c60018bce5f8978e716a352001978e317933e2f38c8a2a183d20fc9c72124836607483b22288b36132986667f8abe0fe8ffe42d901e408912670d892a3c0ab0e92b9bea38a8bf623489ae8c893528cf945a6e89c6621c805a0af8336)) (q (ReplayFast.packedGroup 6 0x8d7a50e57d81fe2a389aa1b489e255988e2225a7b656b8ecaa6c439b0ec8c522f281967949006402901241991064748aaa37d89ea96588e23de8eca430a7b609f81fe3b58b026d496be6c78d9eadc99750cacc52110843e596953262c81962aa8df60b883d6401900a404894a44191d2943818b27aa59606281fd074c17604788c6110843e02e81ea0368bca001889222782fe06f83da7ab8e1a074a87e37f94f67d1825a76f41d3a1f953105dc11e231844210f80ba07a80da001990e5c795ea72083b23158176225889e6ff9b6220892366eca5e666e417757a9a6e06f8e1a7ab8dfa4c140bb036811e001982631380ba91d91d62a181fe05d97c63b581d2606995a37b913a441832a5468ac28fd98310cac11e03680ba47581fe05d97c63b5800660981d26068dee25291c644e9106656a4762a18c4eac4979e22591ea5fc41d304780ba47581fe05d97c63b58ae6001982631381ea5d6962260c8df626a81d222597f23d4a7de21b41d304781ea5d6925654680ba5889832074800660989aa313947a5e7417704780da02e91d607fa47607a975a0019826224889e5fc817660683d2656832a2b0825e60c432b609979e380951a06f870105dc0da04781ea5d688925fc83ba3d480ba91d80066098c4e2f292560ca9622546817658d40bb036811e001982631381ea5d68bca10f84422319636546832e0e697c613381fe1b681ba37d80ba22597f23d48cfa5f690c23c58eca3b78f463de834e46e8d66573934686384de5ed40bb60980ba5e746db04780da10f844254681ea5d696360cb839a5f184ce07fa45600198263138aba60c89aa074947a5e788965fc8f526a044cf58d929294584ce5f6439b0478006609889e5e78e02110839a5464263314819e09846d306783d693e946d18fc3b25ee45bf69585ad124d1d6036811e001889e0f4909110cc1ea04780da2f2800603982e625684326328896224a76e62983d68daa50d10cc95a0ed9a4e1dc83323b290c262d439b04788c610f822e036800622782fe06f8e1aa1e83d90caeaee1fc827e3cf898a95542eb06f8e1aa1f836909ec3b21b641eb036811e10c91d68e681fe30581ea0ba832a4958c8e99d827a5c4972668896a90cac32a0ba81ea047843203691d607faaf62a1839a124896a14cd4f65c496be0658ed637da5c5124c11e124912210c80da0e6832a0ba81ea8e68c1638891d607faaf62a18006224889e0f481be3868df614c876a1fca9a61b49ba914cd4f6a1781967d244930e6811e0368432abd8bca14c439b0ca82ea07a811e036843247581fe2b9a39a30faaf62a180062ae896a5c994f637d8c6a26a819627b91020dd96e622588922be831a18f43773d485bd0cac1ea25a96350bac1ea001896a5c741eb0478432036a39a3058e2230f91d607faaf62a180060d883760ba9256323a6760e682e60ca831a1c688e65e0913a450910640484920da88961db81ea702909a6db476f37d8bdd1c6ce566ea9c8e6b89b5237d8e2e426a03a8ce9bf50cac11e036843247581fe0dd82ea4958c8e8e68c1699d839a0b98e22abd8a86224889e37d8bde1b488e65198bfa0ca83691b4dbf66b885b20da439b6069832657917d0bac0da04783760d884328e68c1638891d607faaf62a18bca001839a1b48532448871a0c682ea56595da5618ed642685ae60a471b224889e06f8e1a37d9132565957656b85b255946d304780da10c91d607f839a0b983762eb83628e68c16388aaf62a180062ae86d20c682ea56595f656189aa3b5909a37d99d256b819e22595651b4c39a047837610c800622781be3868df66a383690e6c0da04783760d884328e68c1638891d607f97da546833237d86d2588981a0e6871a5f1a95621488c11c6c0da047843247581fe001995a546889e0f481be5e78703386819a7d246d3036811e0dd951a37d84328e68c1638897da47581fe2ebaaf62a1983226a86d25f1a9563b5909a67497f206688965e746d304783765468df610c80062278bd50ddc11e036843247581fe0d8a39a3058e2200198266ec82e60dd8c8e99d9cb26bb8e5638b86d20c69b62214a0191b4c8922279bfe69b8e1a22c8dfa8b94377001811e10c80da8e68c163889bb260991d607f92926d8889e06f9a6e7ab8e1a0dd427babd8f9a09e8a411a1d552563959e16c956d0bac1960b986860f5871a0ba468706f93c20da463f06f8e1a0da8dfa7a445bf0ed90e10ddc2e60f59eb64018f761b442bf6399472637426337faa35094c7026b241c726a8919047d80a03680063159c4a04788a222b9b4a07198f60949c3609882be571963aa56aaf27168c5a2a18df626a9c660bc94650afc3b20658aa60f8a452402901271991064748df60af89e9098dc3607198f60ec9b4a51794622f297020b8832e2ec880e652a4f27199a6621680e691591d63c599aa5718f465e8a55e0a08ac216f9c5aa2e84a66b5425363d9c4a09498f65c0883a3168a4671941c76d284aa5c082e20989c66) (ReplayFast.packedGroup 6 0x2bc81fe000a46e0c697c258c92d621497d5047c066047818a07480ba000a46e9f484e60bbd7c25d597ee33e97d5074c8962189799062c06602e84e6601411f02e85da22a8066047800617681be8ce886259c9a362318261047c5da02e88ad036c8e631082ed02ec11e019a9da04781d299691d602e80da019980622481fe062a66a2b08c123268b761dd41d30478066a768006074889e047967238681be0da8263a4d9eb5074c1d204791d602e80da01992b21e192ae54297de2b98c422aa83ba3d498068e695fa304871695a8e262b18c6e65597fa26aa8b229441d30198892098418b06297ed047c11e11081d201995fa78092b24aba61507ac4c686b4043a128836aaf853a1b3a952a9a8041074c11e1109805047c06600181d20bf8892227843e23181be38681ea2f2849e77f96ae83983da1fb83f6391811d0e6c792a1241eb07a82fd0e3e7162e8438b10287ee7d692a2541859a45942ff07480ba0fb80da01984466018f0e1279e163b287763138f4e37d8f7a47397f66818785098c86260141d302e83ee01980060748892227843e23181be38682620fd81ea767846a11c840a4a342632f1a8c28d7978624c8aba3918e323048c5a9ffa9c2a86802e43687760f6a86246384a210241eb001889e23196723869a35074cbc602e83ee03680660018c7211198063c395fa127aa8a5939e163b881d265a874a07aa8c28d789322ae8c0a9ff838e43641eb0fb822253f9779074cd92361a1120fd92ae3f4418b605825e60b411f9c5840902ec0ba0478177a76806502ec0ba10b84425d240bb019811e45580ba4a2928676740bb019849e57e8f0e2f280da001a7d25938df602e813f9838c8902ed62654287863c38dbe02e97f62b580e6239927e793996a04f857e89c40bb54292ae4ac8d92367898a14e976e1be874a02e41332f28c76019411f5d580669f49805036c06600192b64ae9d9e60840bb0389e29019c006036811e07a80ba05da4764758a8607f97ce019813206281d20ec82622b082fe6db82f23b58df60cad782519894a2fd96890bfc8e62b989aa0bfa9a63b28dee44b913a50d910638242ff2be9471098c0ba00180da04781ea05d806604c818a47581fe074863e91d8a86098958653d82f23b592ea5e085ae565912e0da90b222595ae76f8f35098c3b20659e524028df644192e1074c006036811e07a80ba05d806604c818a47581fe5f3a4762a198b20bc8ed65e085ae2529886471889647a98d9062d1d607f8baa643ab626d84133019811e036817647581fe2b9800602e97ce91d8a8607a889222781322b0818a23981d20ec863e0da85ae0678eca3dba9a60f79725074d8da621991a3d483b60fc418b036817691d81322b0811e227889247581fe0198baa2b9800602e97ce2a181ea2f2990e6ff9a6e72c8f5237e818a5c792126ec83360748eca1fc8f7a95b839e47399ba03490f649a41d3785827e3c1a55635e80d2933418b0969a62ad24133047889e036806605d91d607fa4762a180ba07a8132062863e074956616f94f5074c0ba05d811e47581fe019813223989460658491062d532621983616b9a565964133047889e224806600180ba05d91d65f380da07f81ea64395ea10c9bfe69b971e58692123ffa6226ec406704780da05d91d607fa4762a180ba07a800606280664958ac26409c826d49c8e0ec8df60bc8ed626aa36604c82624ba9a5a2f7889633e9bf5019c18a00180ba05d91d65f3811e03681fe91d8a8607a81d201983b20bf95da56196220bc8ed657da36626a94f609892ea55995962258cfa56b42ff0ec8a86065ab460f8900a4049106474832a58882fe6d4432b6db82ff37d8ed648f40672a1953264098b206596220bc8ed66468df626a89ee445910640491ca01983e5074d90e57a9c826d883b2588ab6277e9cb22d39a0d062c11e036817647581fe2b9800602e97ce91d8a8607a8892227836a06292562b09c826409bf6723819e38083b206ecf5269e418b05d811e227836a22480da47581fe2b9800602e97ce91d8a8607a9eae06281ba54c95da56b83b238096223d49a7a57d41bb05d811e227836a06280ba001985d062c0da05da4762a180ba07a800664395ea72096220d99cb105dc0ba07a80da0478bca001843e110817607482fe314818a54c94f656183b29148bb20b890a607f934e404a45656591d22a190c23b28df63de8bf63d486d260a418b10f84420bf8c5225181962a9832a0ec83e2402901244191d206e853237d818906ec19631483b20f8900a3f6900641989460cb9836039800a3ce81fe3a58e7e0b6941e06e9dd27759a4a0e242ff643971e57a9b620ec8c560cb80e62ec82e293c41d305d894604788c6110843e02e80da001889e0bf81be0f681fe0f49eae07488e612e9f1a0b9870e53d41d305d811e110843e02e80065c7843257a4177047844210f80ba07a80da05d8c52074832a0ec839a57694f65618df60b890a609e90064029012072894a44191d2)))) (q (q (q (ReplayFast.packedGroup 6 0x7d3a87e2a394e904cce1a03ad40a0da405b2f197ce322a5122a183da067a92e37e900a44189ee26a9721010cbc602e83b2001800a22781be22481fe5f380660b9895a09e8faa0348ffe401894a2c488e201087763e28b822e58f22264899a0168c82232836a100a71a104405b002889e22480ba31ca5128f788c60f6840a06787ea0f4404302e83b231b800a07f8ae600197ce3048f4e944943643888c627489d67c8823e57c402f00280ba07f80065f380669f4990a0ec971a0b9895a09e8faa03481ca401894a2c488e200ba8ea9238e46010402f00280ba07f800622780669f4990a5c683b23ea8ffe573895a5f382e609e83de00b824257940430ec97ce0b9827a3ea900641995e60cb81ce3ce9ad900bd5e60d99cad002c0ba019800a00188a201084e600ba95a58e8256316878a6d19c4670c8ffa715402f5ea81468c9802e1e2a4562b498f20ec9b466e796fe5d79c31010c06600284e602e800a228806600180420f9805a63c4043051a32600b878a4758c5a186844500bcafe0fe94a5002c0ba0198006002802e10ea95a58e8256abc91d63048a8601095fa95aa7d6780869e1fca56d010cc5671198127159c321e289aa24a88e62ea917e51989a238982da35f8f8237899a500bc00a2f380ba019800631c80420fb83b20168f0e57e849e9f59e023b887ee1fc80ea00b813241a825e50f943a794a5d63ff94d695a8eaa5738c2ea069e0d04ce7d63b29e020ec8c5604c813e480920656ca5d637d8dee95a894a3d3968904fc1962aa933679441332f38f0e04f402f780a7d635e8f0e0fbaa8a36181325e1a35e38c8e4600ba9c23b041333c383f604c920268041330fd83b2ad18aaa7949432666900a37d8eaa1c4919aa6e40eb9f58ee27808f0e2f38c5650b942a56d93de2b981327099a8a04fa5d695a8f923aa8c2e64f9bda24f8d8a6e48a826659926a0581ca03aa8dd04fcad604f413356d942e3c383eeaa28d8624e99966498ec23aa8e3638c874a7469c3a088950e2a781d67dd85167da405b0ec9c4657082ee0658aaa7948ffe40295ce3f6a86e6b4a6caa729be69519b9d010c00a2f380ba019800601095fa593a7d67808eca1fc84d2638952664199222aa805a12798de97198e9016d2f24bd8f0eaa28d866158ec23aa871238d8e321d282225439f79010c06663c8426947400b00180ba3158066002805a04c80422f295fa127964e5bd943e50e93de0719c2a07a9c4e2b08c8a304a56a1c58ac507acaa237d83b231b89aa129892a4c99aca691886229b87226f7a9623d4a78a40690223f891267658e7e91241c7019849e50e943e07195f9010c0ba0ec80660019c4651596fe604878a0cba4564758bb63168b3e5c58a862b48ac20ab829a0a99c3271582262ec84a64c999a66b49a460df804253e413302e805a002800631580662bf81322f28f0e57e964e35e81765bb83be07a82725ba8aa22398baa8bb8ac2a3c96f107ad25a49781c7364a61505dd34a8d941330ec9c465bf863e2568faa70c80d24018bc691a8ad22528c122c4877623888fd016c00a019813205d849e01698e905dd8f258a878904cc00a04c80ba01980062bf81762f28f0e59381c609c805a591991e63799220b98aa249c82bd071c066001800a2bf817657eaa5a36492f64bca61505dd8f25ecaa5a3238d7104cc0066389c46016c42e05d400b02e8066001800a0fb8446475805aa768789016c3ee111805aa7683ee11195c20bb9622124405ba769c45002c4aa016813237d80ba0198006071849e5bd98ea41a9c2a21881962aa9bde4d4891a40289aa3f69c4e002922a09441c757098f25bf9c321e281969158c5a2b5861a48a9be667b935273f800904cc4aa0168df602e80660018bc607195fa127964e3648d9e36198ea50f943a41a853a667874a04c9aca1c49b9613e81e9071d5c263c878a2aaa4563168aba1869c560719be5016c4aa02e806601684a257094e256c88620b9984e56644a301684aa37d80ba019819612484a25ba88624b896d644590124d444935bf983670c405b02e806601695c254994e257e886204c8d9e566958a54d8332215994d016c05a63c84a2591405b02e84aa2aa8df60198492691889a0168f0e983806657e8d863678d9202ea8c20fd84a249696f25998eaa14e87123899a125a744a301980ba00184a1016c1965bf9be624683b63d493522fa8ffe401900a404894a3f6805912ac0ba01980065bb9c4612793de128d34a19b4493019800617688a606f8e1a41da356a89986e3dc906d10cd582ad19b690fcc3b26d7a45271f411f629811e59243e712a88a10f7d8766979556a1596850f5cfea8d9ab4a99b88be2149aa50f4d27a79f42ff5b897225c38f523808a8a69e42ef4a695c1097c76263a41d35c6aa766eb418b3b59b6a0979b4d047d29262d40bb047818a02e806600184e62bc81fe2b99256000a46e9f481d292c963a30f98226058baa239975631b82ee5f5982e37da4e60cd8f0619341d3) (ReplayFast.packedGroup 6 0xbeb1a6f3400b227836a002802e010c0065cd402f00196063158892001802ead9ab1a0729c1a6f38f525868ffe40290b23f6961223b9b062a79112736402f224800664a93b670693f24f29b063ff95ce951a8566f3a9ca736400b227836a002802e001844a231973622790ae001960637c8c56227889201091f228690aa1c3819222788920019c1a586900a41c8606590922a6829cda6f3879e2a7a23a9c8880289a40431c38192315889e22480065369f16706961a4028fda41c8606182859621a964211e936248a87da7368fca2a7a73100bc89e00b91f29d28186001844a231960637e8c562278892001870e89b9c1a531961a4029072181860a165886a590847a9be922a14e9a0aa0a402f37e8006231802d002c89e0108e1a06f800a0da4043227836a00188c62278e1a06f8dfa00bd3fa581400b37e8261001c06600b84e600b8066002933a001802e0028066110a9d9001c02e0028bca0199dfe1fc80ba12781fe22780065938f0e9f48c7206f804237d805a4d5a9da00b800a2f2806677f87ee127889e23183da6a79d9d016c006002889e06f802e2f2806677f87de3b2849e57e8862a128a6e20da716a76839a15a838a0f640432f29dfe3b288629f4805a05d80424989266987405b06f952a592987637ea76e0b99e91010c1765b096da90e968500bc02e02aaaf22a18066002805a58e800602e8042026800291b8af207f97ce495a7d2036889603a98ae63f8ffa64540eb37d80ea04782f20ca9bf233e9ba5047db4e65c9b6a35f895503ac18a7a940db001806602e800a00b80420268df649580aa0168daeabc8a8658e8af23be81fe22a8e1a8d580ea38980da3b5a2963a7a305036db4e0369b6902ac066002802e11080422bc80ba000a46e32a800602681fe9f48df602a889604798ae630965642698d5047c3d65ae96ce33e96e102ac042002802e2bc806602e831a001809a07f925611088aa386836a939819e2dd88ca32682aa2a1a85a02a409b000a46e2bc81fe2b997ce495a7d26d7990a71f9bae67982f22ea83368d98b165c6912e58e9cae46c8f061dd405b1108caa204404300280ba00b8af207f925611080669f48006224889e010805a58eaaf21368a8632a836a4ed81fe2b997ce380819e68a8f5269e9bba16c9af1016c36a37f836a38693b65f3819e40f8ae65c382fe2398aa26284043002889e22480ba00b925611080669f480066429bfa71f9a6a3d4805a5c681d258e833672b930a010405b57f804332a9ae900bc066002a7d202e800600ba7ca92c8bce10f97ce3048c9a136809a010811e225805a54b958256a8cfa564405b37d81969f493b62a181fe2b98132678805a9718aba63f4133065a7d24ed8a86ad183e2a8c900a2aeaad63f69106a1b92e26b7411f010809a00280ba00ba7ca00188aa38681be03a836a3be819ea1fa3ae37f9f59010c09a002802e10f8bce3268a8601984da02ea7ca07fa7d20019b5e6429bae0fc8cfa2ae9bfa225804103ac066002a4e63c6a35610f84da92c8c16304a7ca962916a8c5a74e223409b002802e10f8bce3268a8601984da92c8c1202ea7ca07f8006224889e0268abaab5848a03a836a386819e37f81be7d288e6547868503ac066002802e92c8c12026aad622788929f480ba0019a6aa4d9aea579990aab49bf9026c00602e800a22781be386802e10f8bce3268a86019a7d20daa936a3d8041016d91606e98d5010c05a642402f019800a9f4800631c802e2bba4564758bb631688c6010800291b97621dd8f8a2e58f1a69f924235d809a2aeaad62988a5aa298a661478cd630eaa4a22588861d7409b35d8aee2b589c630e82ca9ad911a8ef878e3bd4043002802e47588c63168bb691580669f480ba0018c72224889e2cf971638681be03a80422ae8da2089811ea728399010c0ea00180ba002889e06f8e1a00b97163168b3e22491d6231a456019a7d22b5809a010811f0ba952e56a956256488b60678b5d03ac006002889e06f8e1a00b8c5a2cf91d62318bb691580669f48c7264280ea2ae8da20898dae69a9c7e66da93637e8d7e7d440eb001800a227802e9158a8602e805b5799cae0d99a69010c3f6a12a46e3c9aabe20f883630b8c36467a72a52d818100bc066002a7d202e800607f802e000a46e01080ea016aad60f594f25b3961e5a940eb59598ae4a498c1016c05a5c8ab4653c405b0ec8bae7818431010c11e6d78a465c6402f00280ba07f8066001889e00b804204c80ea016413300181be386836a53c80ba065800a37e93e6a1f40eb5f3863e0b9827a072a48e8d78e4657581ce6b74043010805b00b800602e800a22781be38680ea019800a9f4802e001889e06f8e1a23183daa1f952d010c02e001800a2278e1a22480ba07f97ce010805a0da83b22b9819e0bf405b00195ca2b580ba0ec81be00281fe18f8faa401894a2c488e20ff836a231a87e575404302e83b200b8006002889e06f8e1a010805a04c88c60f68c820678dfa)) (q (ReplayFast.packedGroup 6 0x2849e07f80ba3c3889277f827e2dc8bd2065a7165268d5a664869e0628cbe1dd88c61d08e5230b826a10441978398009050c00a3c387763d5a0e6227849e07f80ba001814249d96ca59a96523b688b637e870aa98a26e231a0c9050cf0e98983f68398e4238d849e07f889e2248142001884a37e870a06541430018141065e0e677f827e2f4949a664818a23199be2d4a07a144a061062c006897a14a215853e5f4895a62f40bb001968e02e9a1d04bc02e002849e3c3889e22480aa00187763d6812e0e3804a23183da04f80e21f787ee19aa6fa3698d06200886a0629ab1038c8c610aa0e63c3877630d8c2e3049dfe09f99f22f4949a1a79992106840a34a8a62038412f00b800a8398f0e1dd8f5a30d849e07f889e22480aa001a626033a67604b8e420fd88c60f680ea4d18b7a106a64604781433b28ec298f92c5012e0e63c387763d68c3699788ca3d18742356804a394413f83988922278f0e1dda9ee3d68c363948d5a1a6827e3d187ee2dea65e106842a231936e102412f00b800a3c3877630da0e638d8e4298983f6127889e22480aa00183c203388c60f680ea4d194e62b78b7a10683ea991811e1fb8ec2841923903acc363098c123c38c7a2f4a5de524846a11c80e9047c0060028f0e9898ade231877630b8c120fda0e6127889e09f8316985949a6648d2a10280e328b81bd033d54ead9402f001802e0339be100bc02e0019c6a5118f2602a8d1e1de889a3d7a8fa9118a56113a86a691811e8a386ce065a30e5488d2217140cf001802e71a96fa03398ee0389ace22e9802001ab4a5509c5d038c00603398ee0ee96fa0cb886602a99a25119c6a00b9802229844e315812e7178fea25680e203b854a15595be70b8722050a09504bc00651181966688bbe04f814270b8bb203ba4f20b68b3a4098c1204b4197aaf8eea1f79a520474143aaf8d92a71811d04bcd2a1a7a501047c11e15d40cf00b80aa010c04249b40a72bb8bbe0334043a1285524be402f02a809a00b800663b9b9a5be99a221598023fa849e717402f001809a00b88626f8402f21980066e696fa02a99a22158332510809a3c398022298c560ed80a62f4804256f845665b80e2693836e71782da2bb8eee00b8142447812e5ef404300180a66009b9a5be99a221583323c380426b386fe0738bd20ed8c563d4800651194422bb974e0509c420749c5238b8a8e51d81964648d7a79541d340d89c23038211010d8026e696fa66888560cc94463c3834a1c881f601081cf6539c5d010cbd22bb8eee050804216e40a76009b9a5be99a221583323c39c2e07399a235f80ee2ec9b9a21583326b399821bf88b21569052415909e02990f620a837a2d682da0b9895e71788e24af41cf2ec927e2a59c51071c8563fa41973bb891d05deb6e86f40ab02a8176002819606ecf2609f8f461f7a869065c0aa3c981760028776aaf80063628d96672413f3bb8bbe8c3413314ea9ca0fd411f3b8878102ac00605d800a12781fe047827e3b287ee04f80aa4c392c68d9927502ac00a02a811e09f87ee1f78eea22788923c3827e0da8006839a71608688c6ace87766728d6e343411f002849e07f889e224800604781324c392c650493ea4a99275062cdfa9e7411f3658d8a12781fe3c3836a31e87763048c2630d8f5a8399a860478e5201299ca4e392c6504921a4fa927622c82e624041770019c6a05d8f0e09f8eca1279c5e93980066f896fa98f980105dc00671a9446510935904fcf0e3d18b7a1dda65e30da0e610688c65cb411f02a846a047413300280063628d963c399ca1dd411f8398f0e1dd8c361c980aa04ea67603ae74a10240db3d490b203697ae5d488be0eeaa71036d0b25739612951989502ec00661f92a65e540ab3c3a6260fd93fd026c00671a4067227836a001984222480067068f52002889e224800653194be37e80665818302077992a0269bce22d84360018caa6c196421bd961242e90be41c907a16a86065f9a8960619cc207281da0ac9cda6708ab613186aa64e409b10d84d9019c00652f94c600280661369bce016816e64a406706480063158422586992a3ffaad25739b069519bcea12a9ca389aa92736405b98d93c9010c30e00bcbba241400b0019842227836a01088920019c1a00b800a3d483b62278c562248006a4b8ffe573805a64a95fe9519b060199bcd016c42a0164067a12a9ca389972a736402f2248006706800a001802e730405bac6ab666f381ca07d81fa6c1964273686f658488b238b86ae42e402f00194be5318f52016802e07f8caa6c195fe026992900bc05a3d483b60018faa3ff90b232a9b0657f961200b9929016c00652f8f5231588c610a992a57f9b0601980aa07f8c622428ef20168ff60b687da3e7a86a22d9bcd02ac00652f80660cb8c6e3d483b63ea9a4ead2900603488b62529bce2c48f26238877630480aa72780ee18e99c102acaca68f8d22265409b077a65e5c24067a5b83f614e405b318a925) (ReplayFast.packedGroup 6 0x6f3889603188ca002871e05d884e500416f706992a33e9b7d031c16e031800614b99c5031c00605b8bda03183461bba4223c58896430820e141a1a5031c16e00280c61c784e66f4960a6e0884e1c4a08d031c25a6f4816e002825a0818bda2259b0a5e984c60029d02031a071081cbda081827e3cf84b6955425b14b816d079c35a232416f0019cf21368006079992a53194be05b9cf105ddcf20969b061318175079c0062259c1a6f38cfa0029b7d056cb722e683a9037dbce2089929035c2e20cc94ba5309606706a7060ed8c563d4a3224d3836e3ff90062d18b4203780d642c82c242581e621d8ca61f3815a3b49039097d6b633e9651096dbce6c188b270642573159235094d18e93942433308795029cf160298845086cd4a353821a0e9422781387aa814422323d8b2e0738aca3b788f9086c0267a1420f232871e06542071fd8e4e0e740ef2f6833e31f99463c59676083820621180460298306ab940eb0cf841e36e8c7e03ba20203a413b003802604e421313d851907ece5e89f41f72dd8f1a34240c7a2184fa2bb80c507ac4e21b3a5fd079cc560dd41e3362998d045e9ce04540db17f80d9077c00a11941db08b8cc5075c6ce45841d300298f9073cbd224d41c7002976506ecf0a5e8419700288a9062c00a22b417b00288a1057ca266614157002907d050c00a308413f002857104ecbe20c441332e0905d04bc6f24de411f30589f503bc34658040eba738665039cf6687040e31f087c9036d37e49140cf3c49e0d031cf1233440bf2e280c502ee52648b40ab4fda5ad019dd7e13d8352931405b367899d00bca22281401f17f9ab5002c00a001801e707889271b401f002800671b800a0019cf200280066118c562279a9237e801e3d4886653394ca534830a1328bda73a9bd22b9891264ba876016960a10d830202eaaae72880661cb81e202a802e3de8b9e3c28f129558eca69d879e03e827e671a77e293870aa98a25e86b88068a940ab1cb80ba10d833631b8ae62f683b63158f5246e91ce32b95ce42ca7de403913ea25a33e21c81561d9859616880aa4d983a296283425dc8b629df869e1b840ab2ea8ae631582da1fc8b162f99e163b38f0624b8fa1019c0066a49bd264b805a5828336219a87631b83b631594ce5349b0a52c88d64c293da4438eca73789a678581e62e5865229d401f002800671b80060029cf2001800a3d4973a611889e6a4801e64b95fe6c28c56219806667c80aa6f4a8769518f9e406983a1698fee73140ab00280066118f16550825a9049cea2f499c65518959007c00a0019cf2002800661183b6315889e6a48dfa5ce8f5202f8f7a3b280aa6f4801e10a88c6582961a401906625280da07f80ce728974e7318e1a06fa879036c3320018bae0b99aa22c4ab723ce80d223899c68e39ca1007c006002973a6118c562279a923d48dfa02f8f7a3b280aa6f4833267c886653394d2036801e58f88ca1038486582800e1c98c1658699c6084900621592da73a40db00197a652c817a82140ab0028006611889e6a480aa430842a2f4960a72880cf1c380e62ab938502fc00a00198462279a9246e91ce42c900e586960a10a80aa0079bd25849b0902ec43677696821fc99f102ac3563c58846aa087de9078415019ceca3bba63e07f401f00783c1010c00671b403b0019cf1007c72aa74400b002804222780669eb94861fc88921fb80aa02e803a007a0e60e3a74a526921d00ec8c66aa8741007c0ba0028042224889e01994861fb80aa528a7ae839a6160e3949a00e801e06d921d02ec00a010806652187f2528a7ae4d99dda1a7a0e502ad4a2416a7ae3c38bda31ea62683983f6985877604e949a00d8c2654480be52b88c69d28499010c00671a8f0e002944651080422d8404b7fba2722c2a295010d002785402f3d48dfa5698f79002c02e002849e07f889202a800602e804a010aabe66294165b797ea6348c466898bae0b9832e0ec9bee03ba4f1012c0ba00b800a12781fe22480aa012800666296de6e397ea07198d1012c0ba00b800a1278f0e227889202a87763d6a0e6033804a0e3842a23183da04f8e3e0388eea1f787ee19aa6fa369840a341a74a20093d241240cf00b800a8398f0e1dd8f5a30d80ba127889e22480aa001a626033a67639083f623183da03a93462cc8ade2de841a0faa64604787ee3b0a1064c840bb00b800a22780aa00180ba06ea84a91b80425268d5a30b8f5a0368d5e0e68e521f687de1f59dfe48c8b721549d7a29d836a04b8dfa19fa85a5a8412f00188c6112829a10240db00b889e00280ba06ea84a526aabe02a804212781fe3c38892001a62604c83f60578eea5dc8d2a34ba86a48c9a2e1df84ea66fa72a232844a0f6840a8678c325408b0a485a21e86285de89c40bb00b80aa04b8142227800a12781fe02e800603696ca5a896523d496c5036cf52002849e07f8c460018892212814222780ba37e870a0628eca98f8f7a5f480da46e418b050889e))) (q (q (ReplayFast.packedGroup 6 0x5ce410b00280c60da810a1028d0606f87be30c93da41140fb016831e0c3800a031836a465a4e63c680fa04687a61ef810a9bea31630c411b03e805a0c7830e031836a9e8810b21e833503ec31e02ea4e68d5800a016830e0d4a186852a17e031836a2028802843a166075a7460709295016c31e001805a09580060319216031836a11f88c60c3a06102ec00a00191960df405b01680ba1cf800601d811a085405b002831e001830e231873e03181be02e80120429cf2078800e1c9805a2b8a5e63678589016c0060c7830e231873e03181be02e80120429cf20da80fa0168092085c3720dd410b031836a55ea35503edcf258298468d881920769eb102ec2ea231831e002801a00180fa02e82ce0c483222f0810a8c58cc233781ba0b5410b051a59e73c857e79740bb03e831e1cf88c6001810a02e821607685410dec1927b642d70949cf1085c37a2e7a37902ec0fa031831e1cf81be1c988c60c3800a001836a35d83129a08a72104854205fa74e29e80b9042c0c61cf81be1c988c60c3800a001836a2b68ae224c837a2e790868de8d7649084129d3821605f8a8103ec0c60c7873e06f8726231830e00280060da837238780aa0dd837a2dd8b9e2e08b8e2e5948a5d0841205f888a2218c3a3198b2294f810a263856620d93020e282d603e94690e2c0c60698b52202837f2189bcd0dee4e679b9cf10ddcae2076a0110dcc0c60c7873e06f88c60c3836a21e84110dbcc3286787c6341436799fa7e50c9c326180a29617d83250d6dfda17a9e990d5dfa27ee85f279d43530318a690d3c34e1ec87be9d885ee87f434f1ba85ee7f487a67f3434b581885e5824333031836a4da83324d743370cd82960d2834e180989e7c4434f89087a6897434b17d91fd0cdd20a47d43331ea85250cbdd4e47b9d090cac5fa7c343277d685fa7c9431f03181950c5e15e86487ae85d430f0318e190c2c27e34caaa243042937f1868a7fc41b74cc936102ed5ee02e8a9e57840bb57b9ca900fe1f27bf403702ea3e2853401b0068006510401b00193ba0c2830e031846a00f801a00d846e11daa3e0c581b620782920c4a0123a991f50c5c46a031836a33984723328e12102430b0c580c60da830a001932d0c5c006aaf93e90c3c2ea0018cee339803e006803633284f24fa80c60da830a001932e33280c6339873e38480c60da847211a830e9d286410c3c0c60daa74a11c846a11da70220086450c2c46a11b847611f884e85c939a8404303304a69d03ec2ea11c917900ac02a03e839e008c2ea00881390bfc58ea6385810bbc0060c742eb001a4650b0c62e916427b1bc827a0ac42bf0afa0f61a59f610afc6a21a29f6507ec1fa89da286399a28907ec1fa3a28e728a441fb07ea2790ace2f63a08e9a8c0427b39d8ea28bf426b1eda051098de260d18f160dc425f0649e9d096d0c606f40979138095088c7e29b1840906cd1ae52a40df2169171031c0de00280066e08006037826273c825e3c5825a09e973a0b888967078f520ed8c56088800a031992e53394d209aa3664c790a607f901206e8bbe474a9b60d38f7a13b8df64d181b273142230ac80c506cc1b23188221097c0c609782b310aaa41098c0de098425f001889609780df002919600284e6037425b3b28ed609640df09e80c61cea9d2225800a00180de610427ba9180c509ccc62acb41cf23d81cd09ad73a3e7992d076c1da65895d1081cd8aa6142030809b7d05bcd8aa6541033bf8f45031c00603140d70408a01031c0c61cc80d605b8f1608184de28788ca4948845081c26a22580d605b80c6081827214b800a3c5835620f874e9798c566e09c1e6c2973a58283b63d499420b88ffe402832642c8fda21d9ca21a390fd09cc20609a8896035852e4c7889e3159b825cea9ea64b420722580d605b80c60d18bda3c597927978f962118d4a15ba31d05bc00a09a889603580c61cc84e605b88ca1088c565ce9bd27079b820cc99420b888520ed87523ff90060db994a42790960348b4a20987ce130847a160416f22580d6083825d035c89e73c919609a80c614285da225816e6f39b7e5cd885203540df6f39c1a6df80de081416f0318732a87889605b9bcd09ad84614b9841096c48e07f40c700180c6671820e03199c1095d9c6086c86267040c700181e6031821a225820e5ce960a70783b6095800a6e0421b07980c6225960670683b60029b7e0959735031c25a73c8bda03183465e49e5e2258f96002821aaac8ebaa238d4e2bd83a6005898225d8c068a840c709680c61088896097dbd2707800a6e08cfa64b425b08380c6108825a6f3889e225816d079c00661181e6083c00a13941e7001984105dcf122f4a921031c1e605d80c6097889609a800a0838676001973a582800a4c79b8209590a24c6426b09782630019845097c176096c00a465417700181e609681766f4425b2258176031973a215825a1c7a08e1c49609096c8565e9a0b105dc52e05d42075b7800a0974177) (ReplayFast.packedGroup 6 0x2e48e5a5ce82e274a40e30ba800a00688de03882d259b837607b85ea1789d5107bd0ee74140e34d891f623787a61ea837100dc0c606580c602e8d323848dda374835e03e869a42b800a00d81ee61e835900dc00a03180ba34c8e123738dda09f835e00180e26c281f261199f23758dd203e805a0da801aa6081fe387887e0a48a2a00d88c61c98e5a67194ee5ce42930ba82fe0de40373b5803507ceaa635a86dd038c0e202e99f209f80c634c8e12373835e03e805a0da800a00181f20c28e1e4b7864aaa98d6a20c973a611983a34485e20a4430b02e80c634c8e123768dd20d780fa1a6819607bc2ea07b99f209f805a031836a002801a0d68b7622383ca0c441f30ba80ba0bf80c61a690ae016800a006819621f81f259ba3164ba831907cc2ea01680baa6080e20bf80c634c8e123758dd2373835e03e90ae0da800a006800621f984607f82f207c830a28a837b04c93823cf41f309f81f235a801648c87950c2c30a1a49fb23ca87c2809430b7a585ea7ef40e30ba80ba0bf827e0318d323848dda374835e03e869a42b805a0da800a006800606598460de966e07f82f2223837eaac830a48c831a35a856a7f680e27e8437f8c587967f49fda00587c207c9fa10dec2ea67c827e01680c60da800a006887e0f292ca07b835a2dd83130e28a2602481b60eb83120c888c603581b10d6c48e78583190bfcb6e45440bb03180ba06541d7075a2161e9a209075c7c21eda1fd02ec1d602e837e0019cf231e800a03190ae9b181c2016836a939a3560518f5e6108b762e78b823738e1234d838a8c5887e2ce8a0a07f82f23b58359075c1c2031836a02e847e0df800673c8c7a00290ae9b1805a37690160c7a4e68d5887a2e081d638799c216188c61858c620bf40bb0df800673c80c6070837a0e38dda405819603180068d580ba21e81d621399c216188c6196438f0df800673c800a03190ae9b181c20c7a4e68d581463d798422dd8b9e3738e1234d838a8c58b3a07f82f23b59fc10e2c0c60da800a2238e1e30583ca3fd8322452831a01d81b623183a90dfc2ea0019cf200280c61a6801a34e8e124128dce3e2437b0de80c60daa1360df88de37690163a7a1790dfc05a2868ea685d437b231a0510dddd1275285f676043737e885e279d435f0ba869a3848ce63738ea90c3c7ba830403f0c392a200f8b0a4aa430f17985f224540db0c383361ea80da7f243374b39ef10c3d27a17985f21ea9f0d082dfe217f9e89016c0c60da8dfa0ba8126016830e002801a00180c6082a3da3509a729668012005807a1b583360d782530ba801a139a8660944337049805a031820a8f6800a0c3a3ce232855e1c9883617292fd082c126042805a0c38336082800a00180c623281e204fa3b20e7a85a46597390d7e85a5ce420b0cd812604280c6002805a913830e00188ca04faaa60e7a85a09f973a58ba4e63e18b765948b3a07f820aad8435321e81e10cdc2ea049805a002801a00180c66c48cfe8c68cc2151831e73c9196000a4e68d5a3162dd82a622388ca04fa74e9558d750bfc0c645aa74e23242a70238c160f280960c8421f087924d076d24e07687aa08541e307882a68a787ba8b842d700285d10a9c1e21f187aa8af421f07687ae8a59f5a178a22d076e2427cc85e2881412700180c6485805a03181da0028d9a0018126231830e0da821e5ce93da61193fa582421f0878006049810a0b89845095c7aa7cc421f031805a076a59a005800e8f6800a02a8d4296d9a7236680060499cf24b788c60c3801a0da9d2e778927a7fb9e920929fd6582948e10d842a06586f63a98e9e39f9b0a80aa02e80ea3aa1708f32522821e0d78a5d076c0c6016800a001812673c92de231810a0c3836a09f99f234b8ebe12fa5f220c973a076948e61182e237e821749e9fd5076c0c6002805a001812673c827e34b84be07699f24b78ebe20c973a042830e0d491b6078e03e80187ae80541db2ef91a9049c8c604280c6002805a913830e0018196465820e00080ba939a3566108b762e58eb23c681da6338b3a3fda31a3afa316305888e075aa260bfa9761128d760a981261738a7e659857a3a5924a148880a87741db042830e002800603181fe0bc92163b5a2ea80fa3168b888028af41c300280066df41bf8618b5e17da26d04ad36a89085f67cc405b016810b031836a07480fa00280062189b7d03ec00a0019b81016c31e0c380c60da80fa01680ba2138109016c0c60da80fa11f805a001812a4f69846031836a06f904e582412b031836a0c380fa001973a216810b11f8dfa85f40fb016831e0c38006031810a03e921685f40fb001831e01680fa671830e73c810a07088ca04a888621e800a07880c6076829679a91f63a99fb5076c2ea00680c60da832e3ee936a1ea93724d7831a06e8ee633d412b6119cf2031836a10d812a06f960a2b881da0de41c303e805a0c380c60da840a06f93da016830e031836a1028006611800a4118c32046c2e2)) (q (ReplayFast.packedGroup 6 0x39a8e8e80ca2b21eaa2d9125e2d612587aa80b8e7680e44978ab8e768ae4493001820e71b446f031817a218846d123dece1eb9ee5122c39211544871e987c28ad447b07c810909ae0c209aa09d11dca1227e446f00184670319c6d116cede2cb444f37e977d0bec7c664440470be8045042c00a001810a6d044470f68a3d0c7c31e05e440b03984090dae03a3a59ff10acd2a28a585f27c9427b00f804907ec1fa09e8e8e0ac416317681610a3c5da0a342eb0ba83690b5c5da0b542a717682a5110c5da9ce40971768095031c0c60da402f176802d10fc5da36d425b176825910ec5da677443717690ad10cc5daa57442f176a989109c5da935442317697fd0e0c5da0e0441b176a49d105c5da3af440f1768d99102c5da198440317691f1099c5da09943ff4f183690fec5da36343f71768cfd0fcc5da42343ef17686c90fac5da96643e71768b190f8c5da8f641c717681c50f7c5da28143db176a44d0f5c5daaa943d317695a10f3c5da97c43cb1768de905fc5da05f43c317686690efc5da9c643bb176a74d0edc5da74743b3176a6390ebc5da968439b1769a710e3c5da411438b17684590dfc5da8f2437b176a3190ddc5da12f437318c83690d9c6260da435f18d83690d0c60e0da432b17684b10c9c5da12b431317685cd062c5da0624163935814245a8c6205841bf3cb9c6d007cb5e00781bd0a3c28e36d430b11f82ff37ea0610bbd2ee37ea0621ef9911075c1d6846a12e1eba11d0bac0c666842bf1ec812a18083290adc11a610419703181960da420737982ed065c3664d740fb08182ba2ad8e49019c00664b842a001802a5ce80c606580fa34692d2ab19bd2395988e21493ee01993ae87340ef0ba80ed07ac2ea07a42930ba91a1098c2ea616425f0ba90dd04cc2ea04c422b0ba966d089c2ea540421b0ba8545084c2ea98540ff0ba80fd070c2ea37741830ba83ad048c2ea8e440470ba804500ac02a1cf93d900ac006048802a6714123016802a9da821a0c7410f7709ec214a9ed1024cb6a2e183a900ac2ea03184364f6850a0028d46006805a001872e00d822a00a828e0aa8122043827608999ce024818200c916e248825e32fa58a73c85ce0b3868206541830ba810e002801a59782b64ca819631881c23be887a0c88e1d024cb9e097402b08a803603184364f6850a0028d4601680061cba5560e7802a084833a0d082020ba800a0068c2e30d91a65ac82860248046060888aa7b421303184364f6872e002805a1428d4600d822a00a839e95583aa2f08212098a42a5ac42630018201084c50a08a93da10d968236b80c61cb800a351839e95580260b3883e084425f469820100ac2ea0e7a556006850a61a914a00a98920ce883e5a084f64ea422b0ba800a00693da01684362f68e0608a828e540833a0ea422b00d93da016800a1cb850a10d80c608a8c12305819631882620978a360a08122043a756960827d0a0cbda955839e0ea9e160cea3bd097cbda0aa8aca194839e4d19e161f9916a333a90d08ac0364f6805a10d822a30b91a65acab7e0aa86520e7a60a785422b0ba850a4f6805a00d825ea4784362f68e06002801a24480c635180061cb836a2179b0a03e8e5611f828228e817e26f864625b822a1a986927d942834f6843638180c6142800a351872e0da82aa0a183aa9678b862e484f619882be25b425f2f68cce26eab7e28e86524d142270a38ce9080c77673c41ef0c9a71d04ec03605e813a21881ed07cc1f2453822507cdf8e7e487a67e241ef00d8099072c1567579dba1ed9da1055c1564579d71055c7a61f09da904ec00600d9c6d038cbda3d040bb002800608040b302c9f421ed9f2902cc7a61f09f3500dc0c61a690ae016836a002800602e8d320d78e1203e8dce3748dda00d815666b8bbe31880960c780e202c808207288c6125813a07b9b0a1c998aa671413b0ba8082318801a437a726058813907bcdca7619d9a74841cb02c80e20c780ba03190ae002803666b815634c8e123768dd2373835e1a688ca0ba80820168c62031800a006800609986e66c2867259ba72610da60102cc03603190ae00299ae0388b2a0b6800602e8d320d7831e6118bbe0168c620258e123768dd6373869a0da8a322a181ee23781f209781ca0a0960a02c94dd097c2ea47680fa002801a00186e66c28dca59b82d24d887a6097869219ea115097e12a1a39f7107ccbbe00280c60168c6202588d907bc05a03190ae002803666b8c6202e8d323848dd60388b2a28c80060d798462ef80963768dce03e869a0da801a23181ee671847e07c872e50982aa00882866c28f4a13f82be73e41f3097960907bc8c6031836a00187261cf9b0a58281927ae9ea21a49ea9038c2ea00180c602e8d320d7831e61190ae002803666b8bbe0168c620258e1237680fa1a6836a006a9fe1208a2603888c607b966e0f383ca0a486d604681f10a4d9c64d1847e36ca58a5ce41f3231800661180c60da873e4f0960907bd846) (ReplayFast.packedGroup 6 0x3183be3e34153103835d04cc00a0f6837102cc48e02c9ed1049c6ba06940ff8549d5a00840fb3278a81036c17e036844503cc3260ca801609040e301c80820e740db0e0801218840af3c6a316027cf0e07d408b11c80e101fc2d6585407b2e38131019cdc205485b5018c39a00283ea0f6807a01980da01f806203c9de101fc09e7fb40630e683e20028066018807e68ea99a0368cde03f83ea01e8012103810a0018d4211a83c202b81da092831204982120229c6e58283b603e8059049c17216340db002807e018810a001818a139815d01fc06200283da0e6807d022dfee39f8369018c06603f800a10383e20fa839a35087e23be8eb296ba866074808a07182f614da4e6a1a8061022c18a01e8012042846a07683128ea808a02b818a01882f62dfa935018c10a001806102bc2567a4408b07a81a1019c0da0fa807a00283da0f880060e68d4211a8eca02280ae163818a084805a055806502bc3ea00489b237c83e2042839a05e408b0e6810a0fa801226c8df20f8817a0fa8012002a8660c489b20f880fe8ea8eb23be80ae022840e042839a062819e00a82f6a4d9e7a1ea9ee9022c08a036cdf203f800a103810a0e68d420368eba088800a0e68d420f6a9aa01fd1de01f408b00283da001839a3b2818a06181aa13988ca049806747781fe611808a5cea36601941ab06184c203f83ea00489b220d83e201e858e002948a02b819d068c05a120a3a1067c10a0018776018c0625ce418713083ea004818a0f8807a163800a52280ae1dd815700a808903fc00a35081d2094800a10380f20e6812e06283ea004924e26c80fe0f8810a232815605ec56205cc3b21254157055807a002858e05c8f32a6685360494173042800605581ba057c1fe0bc9845055c10a00182b504bc20a80540ff0028d42062802a0748252022c00a103800658298461c3819202240f30e6800a0f6809f002809ea4c843647799ad038cd5a08140c3890860284c409f002a8660f0408b0e69e82042808a3ae9f0e1ea9f11022c00a0f9a99a318807f0168189017c1ce11680fe08a40573c580e1014c16297440230228e1e1e8802201590f20b180520c68bbe01781d201da602055801a06e80ce08a8059015c0560088e1e0e488c9014c0220148e1e01f8392813407f01580220178052001a04e01f844a0a280c101fc7a238780769808d760c6911a006842a0a4840293d848e2cba935018c8526f340230088057014807e0224023014805e008806204b8e1e1e8a16e77c831617592e60158f76859405701580f20e3405715289ca289a15a345805625388ea4328fc20279f6e099a04d04bc31617581b60ae83b63a0a169018c05e38787a20188426974916a35d81662cb8272057a6f9018c12e017402305c87a20558e1e0178022018805277c9f6e1238232001813a074a702222834905cc1720ab805281341731e88156387805e008812f01480c304e9369022c18a0174023006808a0a7829a00880c20a5838e9be80f300a81dd030c29e06a8a1627f8a1a089a6fa0b28c3a02bc88a0f2408b109a5d245a8d762838271018c05e01892e609b83ad018c05277c808a175854a017806205c8156123812e0fb862a0fea0fe160888a11da15620d880a65e819e5da408b017805201886b60a1807e1d14063018828602292e60eb408b04ea70101fc8c6813406306da6fa4b98a1a106405f0148006387813a859805e123977e0d985d60758e9a0c580623a3a162022a15a77c80561528e6a85a80c6813829a115836201f80c27db854e08f80f101fc5820ba406303183fe093405f014805e858813a3a1a165017c13a061805e4e281d6014a1660018e1e1e8827601f8e6285a817a05380c602ba15a01881a208b823a7db82320aa424f122a04d08eca621b1a07e20640af34a897a1a7873615f8ade77c8a620139f6e08c81a101fc05204ea16609d805e075814e061938a387831602b817a068804e0189df2856857e34a807d05ec05204ea16601781d605380c605e8fc502bc22e093823a77ca04e7db857e02b8ae909dce1e27289de09d42ab813848a77c4277276a15a6858315017c342175805204e8e9685940531f087a60b0813a47984aa014a20a0d084a5014c48e04e91e603187a61f0800638785964e2805278d805e09d8485017df7e12b82aa8aa805e39985128b0890e86e44af031848a82b44871e987c212191fa14285121d286be86e4487195874a15f8485014c14e04e91e60318051121ce86121405314f805240b817b8fb817a14044ab0b0813a479977e129ce9617542c31e987c205584a64b984aa17585fa177a2be88282c218a90aa2228a0912ac7a61f0818a231a0ad129c7a61f0848e180813a8af44a312887c21e99dad128dd761eb9d59123c0b212342a30a8828a4e241af8a687e606b417b2198179127dd3274e87a674d449b0608681125c496126a25e89087aa7fb449b126849e1ea9ff23979fe9127e25a397a261126e246397a23d125c496))))) (q (q (ReplayFast.packedGroup 6 0x35a3428de8262044a60a45a939206080a20c496b222340a7027813a0c7808e03d8bda002801a0018d9e15f8d96982812212480c6218802a1c988c63e6805a035a4228d0815a06b8b92014811e28da9722238ade303812603e409f0238bda0019dfe09f99f215fa3422319c6d023c08e2328491023c01e11b408b34981c101be0ea8369dee4e5a07900fcd7609c916900bc062042802e01b803d019cdfa01992ed01fc07e0229f9e1eaa0ad022c7ae1f19f8d021d9463c58bda0f1833e31f8aee101811602980be03b8b265e2407f827830e7e4406f21e807d019c2fa83c40470c18045013c00a0b3a7461dd404b0218d2e0dd402f078802e17f808a4e7403f018810a493814e012402f0578d11008c26a02ea0661e984a2008401f062803e00b800e015804e019801e1fe870e01b40670428e96a14401f0138056003803a00b803e0078166109822e01b401f0c7888a221805a042800a0018fba00780660238f7e4da880202780de1c3802a0d2409f002800613991966f3408f17d85fa7cf87a604a40670cc82be065403f00b803a0038056013803e062800a1fe808e00a84028a691961c38065023c31e1fe805a042800a001a40a30c81e60bc82e207f973a318809e939402f0138056003808e062810a002802e00a831e21e87fa341829a9028c321efa14a3a4a14100bc08e00e800e015804e0c7805a0b4800a001802e3be9cf2318a4e646580ad00bc05a042800a0c781e621e88821fe8d06456805230c87be0bc9d4e07f802e477408f00e800e015804e002801a0428006062831e01691f602a8082050806e08b843a1008426060a3fe45281660e5838622386823078f6273c80ce097406f020818a016831e00e800e015804e0028006023806e96b8efaa199cf25818b26939a35600a828a1f4948a9808e5216486821b3850d023c082062805a0c7803a0038056013810a0028006139960a00a829a0c6a6022c98b2a0238c1a28b40ab062810a07991f60c7886600280061fe9aba3ee801e22280aa03087a6200a14a0cb81920d2802a0c68afe2c98b2a052a13e19588f208d90d1037c08e73c40ab6279ec9023c01a0c6973a3b7822a03780aa671403b062803a0038056013810a175808e042800a0c7887a22087fa34187c21f19d527e980520b3802a8ff408f00fa19d00ec00e015804e042800a001803a062831e016808e222887a22181ca03f81ee0598082676802a0c68c6204b84a200b89263fda81273c412f86085fa8b840ff042800e0c7808e21e805601380ba4c487b63a5a17d02ec7c21eb80fd023c03a062805a0c7800e015804e042800a00187fa8678d0605080821eb87c2099a6fa62482ce220887e318a3fe09c802a0f78a0e0d29d660919d1500ec00e015804e042803a0db803f21e831d00ece1e042400f015804e042800a01883da062817205b817a0c781fe00e812e00385fe0d4403b0138056062805a05c831e00f817a00283da5ac80620fd808e105831a0a983224c5827ea5d82ce02e803a223a30a46586ce9b4412f042827a21e808a603812d022c08a1f187aa892408b7fd87ae7f7404b0ac87c649e9fc900fc17a05c816e00283da015818a01696b20138b761dd8b7600283da018810a0c781fe00e835a09f8bda34b803e01281e221e800d00fc31e01696b200185fe00f973a398984621e82e67fc8ec6022417b05c800a0f68056062805a5ac804e018800624980962dd820105cc18a016800a0f6804e018805600684420f3831e32e8cbe3308d2e086817202e8272318809609687d22dd829a9398e4a07e4097318809505cc00a0f38442013806234b80568c2817a88981723a7a29505ec61e0e2828a16341730188e86889416f0138062015816e05c92a24a782b105cc10a0138056018818a05b8172493800a00187c605e82167c09f227d183f610b84160b3865e330827e446879697b9b0505ed24e04287c63a59e821058e867c74173493821e18485e64b0833505bc04e0188056042831e21e815e344841605b81721eb9f323a19f2d05cdf3e3a19f3905bdf263a59f59057c15e7cd87aa7d0415f1f187ba7ca414f018810a003815e49e85e60539f59057c062003810a4a89e7e053c7c6493400f04285e217f800d015c036062400f1e8a22e0539fd610b8cc2105a22200387ae881a3160b3841602383da50683220158272a4d802a062414f1f1a211052c87a221840903dcbda05b40f3064870e5a640a32e78b7610f84260e9406b37e84127508421019c006582404f2318189003d24e190a2127cf8462053810a04f81324e8a2d2254804e2338d02003a2e2901839a142855e805a1ca0288066410818e43582de05240670288d5211884d611787fe167837e8a787561d68cb5003c1328b48d02042800a3b280f60fd832a0c9a0160788cba330800e005806a1e680f243488661ffa3d28fb84d687284fe77a86c27e180668b740f7254850a157a1ca3548d82254918246290d63efa1d206680f5055e4e6) (ReplayFast.packedGroup 5 0x95580d6013811212640131cf88c6015800e002801e0048d761098411007c00e042800a0bf84124bb87be9029911004c056003810aa14834e113835619087aa9c0400f01c818a00d801e042831e21e8012011800e0084013062831e222887a007800a231801231e81563e2885e2dd8b9e2e086ba0ee8efa3ac814a2c983a200f40130c7801e231888a21e80121cb86b21c986ba0f8805a042800a001849e07c8e7a05882da079960a2a1807603480f1004c31e016801e231888621e810a0028006004849e07c9cf20058d760c683122bb8c620394013007800a05480da0fa8c6200493920c4403f042800a35d81f100ec10a001811a611400f01180c600e800e232403b011887a04288c601f800a01180c60f684320de8726016803e0c44033031800a012827d009c10a008c8c600840170058f160d1831e11b808e0518846062802a23186ee90880b600c401f0288189005c03a027800a009a29a005a832a83887a007802a062813a8a6833a1f98bda06b82a20e9401f00e800a009a29a0ce87e601080c60078e59010c03a0028026010800611481ad010c03a0028026010a29aa83a68a21880a9010c0420cf8c7e009803a2f6800a0068f16797aab23498aee358831e04880862114043009803a00280ea10781ad009c02600e8f0e2d88d26002801a0844027009802a010402700984920838bda02780c6007a5560ea8b929088b6202480ca5dc815a0e7800a00e83d200d805a00680060c7828201e80e20eb99da014816a3ad8122022830205d99d501ec0c601dc10a0019846671960a064847e0434027009807303180470c7800606f4027062831e218809e0168036007831e002803a393800611e807200c802604193168ef8b26a5c4033002803a016809e00d831e01c803201d8e4e2f6801a04d817601192ea76c807a28d8d3e260810101ec01e001898a14699c500cc03245aa3be210407300e809e002801a01c840210e843e060813605a914a3b98b26aae807aaba403b0278bda042800a00180ae031802a5219e1609f99f23c483f202e803a007960a01683aa1c181b2175a756016810a38780c600281e600f828e06480b100ec0ae7858f0a67c80c65e4800a8c5803a39640bb027948600199c502bcbda0019dfe71b40ab001801e119409f124809e02988c66aaab29029c0c6028c01e232409f2f680060298f463c39c6e2f680a63d18f0a2e38b9e0279e5e1f9813a0c7808e03d800a00680c600a8726231805a)) (q (ReplayFast.packedGroup 3 0x3aca556025831a019400f005820e0019c1a004805a272801600d820e23180020dc800a0f5813204f800e0018dfa19fa0ea4bb940601b855615799c1005c00673c801223180020dc800a0f5801609f839a00d803a6444013000818a0dc400300080c60019c6a11b800306280a6062805600388c61048002231805600482ee04240130c788c6003800a00680060208012007805a00a829e0c6a6021a0888e73c8c1e0c08026017a609007c00a0428006100a3fe005830a6704013003800a220a40a624802a2f08069000c8c6003800a00680060c780120059cf293980022dda58a) (ReplayFast.packedGroup 2 0x1800e71b8036003800673c800a00080c601880320028002018801200b400f00280a60034013105827d003c20e026400b004801600d805a08388c6000837204f810a002800e9398b76))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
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
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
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
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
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
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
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
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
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
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3159:=zu 61 0 [60,63,57] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3343:=zb 2 2 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  intro h16 h56 h62 h64 h78 h92 h94 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33152 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 13 1 (by decide)),(zp false [9,24,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z750,(zp true [28,38] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1361,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u48 48) u78 78),Z1361,Z1361⟩,⟨(R u45 Z2312 45),(R (zp true [28,38,47] [] 0 0 (by decide)) u48 48),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z175,(zb 37 0 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z175⟩,⟨Z986,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1771,(R (zp true [14,35,62] [] 0 0 (by decide)) u63 63),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z340,(R (zp true [7,31] [16] 1 0 (by decide)) u32 32),(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),Z340⟩,⟨Z1114,(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),Z1114,Z1114⟩,⟨Z1975,(R (zp true [21,25,47] [] 0 0 (by decide)) u48 48),Z1975,Z1975⟩,⟨(R u62 Z2754 62),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z499,(zp true [14,38] [32] 0 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z499⟩,⟨(R u56 Z1211 56),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2169,(R (zp true [22,41,62] [] 0 0 (by decide)) u63 63),Z2169,Z2169⟩,⟨(R Z2998 u126 126),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 1 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨Z823,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u48 48),Z823,Z823⟩,⟨(R Z1410 u92 92),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u60 60) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.2.2.1,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u48 48),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z193,(zb 41 5 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z193⟩,⟨Z1004,(zp true [7,21,22] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1833,(zp true [19,21,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z360,(zp true [11,21] [32] 0 1 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),Z360⟩,⟨(R u94 Z1138 94),(zp true [11,14,26] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1995,(R (zp true [21,28,62] [] 0 0 (by decide)) u63 63),Z1995,Z1995⟩,⟨Z2831,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1250 u120 120),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u48 48),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z3102 u92 92),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 1 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z898,(zp true [37,41] [32] 0 1 (by decide)),Z898,Z898⟩,⟨(R u94 Z1499 94),(R (zp true [14,21,59] [] 0 0 (by decide)) u60 60),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨Z2476,(R (zp true [35,37,62] [] 0 0 (by decide)) u63 63),Z2476,Z2476⟩⟩,⟨⟨Z244,(zb 51 1 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z244⟩,⟨(R Z1036 u92 92),(R (zp true [7,25,59] [] 0 0 (by decide)) u60 60),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1879,(R (zp true [19,26,59] [] 0 0 (by decide)) u60 60),Z1879,Z1879⟩,⟨(R Z2652 u60 60),(zp false [20,23] [46] 0 1 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z388,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63),(zp false [23,39,57] [] 0 0 (by decide)),Z388⟩,⟨Z1159,(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),Z1159,Z1159⟩,⟨Z2048,(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),Z2048,Z2048⟩,⟨(R u56 Z2850 56),(zp false [5,9,23] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [22,37] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1284,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3258 u128 128),(R (R (zp false [6,27,30] [] 0 0 (by decide)) u92 92) u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 30 0 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.1.1.2.1.2⟩,⟨Z936,(R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u60 60),Z936,Z936⟩,⟨(R (R Z1594 u32 32) u63 63),(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(m.conC 7 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R Z298 u78 78)⟩,⟨Z1083,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1083,Z1083⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z429,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [24,54,57] [] 0 0 (by decide)),Z429⟩,⟨Z1181,(zp true [11,26,37] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2084,(R (zp true [22,28,59] [] 0 0 (by decide)) u60 60),Z2084,Z2084⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [25,59] [16] 1 0 (by decide)) u60 60),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1322,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),Z1322,Z1322⟩,⟨bk107.2.1.2.1.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3359,(zp false [9,17,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 13 5 (by decide)),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨(R Z774 u95 95),(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1371,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78),Z1371,Z1371⟩,⟨bk109.2.1.1.1.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u60 60),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z181,(zb 37 4 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),Z181⟩,⟨Z991,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z991,Z991⟩,⟨Z1777,(zp true [14,38,41] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z346,(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z346⟩,⟨Z1124,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨Z1983,(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),Z1983,Z1983⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [14,47] [32] 0 1 (by decide)) u48 48),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1220 56),(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2177,(zp true [25,26,37] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 19 0 (by decide)),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.1.2.2⟩,⟨(R Z827 u78 78),(R (R (zp true [31,59] [32] 0 0 (by decide)) u32 32) u60 60),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1416,(zp true [14,19,26] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk45.2.1.2.1.1,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u48 48),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 3 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1008,(zp true [7,21,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1853,(zp true [19,22,25] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zp true [11,28] [16] 1 0 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),(R Z375 u16 16)⟩,⟨Z1144,(R (zp true [11,14,47] [] 0 0 (by decide)) u48 48),Z1144,Z1144⟩,⟨Z2020,(R (zp true [21,35,47] [] 0 0 (by decide)) u48 48),Z2020,Z2020⟩,⟨(R Z2836 u120 120),(zp false [3,33,54] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1255,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78),Z1255,Z1255⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u63 63),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [5,51,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 3 (by decide)),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u95 95),bk65.1.2.2.2.1.1⟩,⟨Z907,(zp true [38,41] [16] 1 0 (by decide)),Z907,Z907⟩,⟨(R u94 Z1546 94),(zp true [14,22,41] [] 0 0 (by decide)),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2484 u128 128),(R (zp true [35,41,47] [] 0 0 (by decide)) u48 48),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z261,(zb 55 0 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),Z261⟩,⟨(R Z1041 u92 92),(R (zp true [7,26,59] [] 0 0 (by decide)) u60 60),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1885,(R (zp true [19,28,62] [] 0 0 (by decide)) u63 63),Z1885,Z1885⟩,⟨Z2668,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z392,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [23,53,54] [] 0 0 (by decide)),Z392⟩,⟨Z1163,(R (zp true [11,21,59] [] 0 0 (by decide)) u60 60),Z1163,Z1163⟩,⟨Z2053,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2053,Z2053⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [5,9,53] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z602,(R (zp true [22,47] [32] 0 1 (by decide)) u48 48),Z602,Z602⟩,⟨Z1302,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3263 u95 95),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z141,(zb 33 0 (by decide)),(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),Z141⟩,⟨Z959,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u63 63),Z959,Z959⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [14,28,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.2.2.1,(R (zp true [38,41,59] [] 0 0 (by decide)) u60 60),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z309,(zb 61 5 (by decide)),(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),Z309⟩,⟨Z1093,(R (zp true [7,35,47] [] 0 0 (by decide)) u48 48),Z1093,Z1093⟩,⟨Z1949,(zp true [21,22,28] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,62] [32] 0 1 (by decide)) u63 63) u78 78),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.1.1⟩,⟨Z1190,(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),Z1190,Z1190⟩,⟨Z2093,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z2093,Z2093⟩,⟨(R u62 Z2964 62),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [26,28] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1330 u30 30),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3393,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 3 (by decide)),(R (zp false [9,30,53] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.2.1⟩,⟨Z809,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),Z809,Z809⟩,⟨Z1383,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78),Z1383,Z1383⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z185,(zb 38 2 (by decide)),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),Z185⟩,⟨Z995,(zp true [7,14,26] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1781,(R (zp true [14,41,59] [] 0 0 (by decide)) u60 60),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z350,(R (zp true [7,59] [16] 1 0 (by decide)) u60 60),(zp false [20,51,53] [] 0 0 (by decide)),Z350⟩,⟨Z1128,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1987,(R (zp true [21,26,59] [] 0 0 (by decide)) u60 60),Z1987,Z1987⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [3,23,39] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [19,28] [16] 1 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1230,(R (zp true [11,38,59] [] 0 0 (by decide)) u60 60),Z1230,Z1230⟩,⟨Z2198,(R (zp true [25,28,31] [] 0 0 (by decide)) u32 32),Z2198,Z2198⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 2 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u63 63),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1438 u32 32) u60 60),(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨bk109.2.1.2.2.1,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u60 60),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 44 3 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1019,(R (zp true [7,21,59] [] 0 0 (by decide)) u60 60),Z1019,Z1019⟩,⟨Z1862,(zp true [19,22,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z380,(zp true [11,37] [16] 1 0 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z380⟩,⟨Z1151,(zp true [11,19,22] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2032,(zp true [21,37,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [3,39,57] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z565,(zp true [22,25] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1266,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1266,Z1266⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,37,62] [] 0 0 (by decide)) u63 63),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 1 (by decide)),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),bk1.2.1.2.1.1⟩,⟨Z924,(R (zp true [38,59] [32] 0 1 (by decide)) u60 60),Z924,Z924⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),(zp true [14,25,28] [] 0 0 (by decide)),(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨bk49.1.1.1.2.1,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z270,(zb 57 0 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z270⟩,⟨Z1051,(zp true [7,28,37] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1889,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1889,Z1889⟩,⟨(R Z2675 u120 120),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z396,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z396⟩,⟨Z1167,(R (zp true [11,22,47] [] 0 0 (by decide)) u48 48),Z1167,Z1167⟩,⟨(R u56 Z2061 56),(R (zp true [22,25,47] [] 0 0 (by decide)) u48 48),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [25,28] [16] 1 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1307,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78),Z1307,Z1307⟩,⟨(R u107 Z2241 107),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(zp false [9,17,20] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,(zb 33 5 (by decide)),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z158⟩,⟨Z969,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),Z969,Z969⟩,⟨Z1731,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z329,(zp true [7,14] [32] 0 1 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z329⟩,⟨Z1098,(R (zp true [7,37,47] [] 0 0 (by decide)) u48 48),Z1098,Z1098⟩,⟨Z1964,(zp true [21,22,38] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z471,(zp true [14,25] [16] 1 0 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z471⟩,⟨Z1197,(R (zp true [11,28,59] [] 0 0 (by decide)) u60 60),Z1197,Z1197⟩,⟨(R Z2101 u120 120),(R (zp true [22,35,62] [] 0 0 (by decide)) u63 63),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2976,(zp false [5,17,54] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1342,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3401,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 1 (by decide)),(zp false [9,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z813,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),Z813,Z813⟩,⟨Z1401,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),Z1401,Z1401⟩,⟨bk109.1.2.1.1.2,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u60 60),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z189,(zb 41 1 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),Z189⟩,⟨Z999,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),Z999,Z999⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z354,(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z354⟩,⟨(R u94 Z1132 94),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1991,(zp true [21,28,38] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2827,(zp false [3,24,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [19,47] [32] 0 1 (by decide)) u48 48),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1238,(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),Z1238,Z1238⟩,⟨Z2203,(zp true [25,28,41] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3092,(zp false [5,24,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 21 3 (by decide)),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [35,59] [32] 0 1 (by decide)) u60 60),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1490 u30 30),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u60 60) u63 63),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 10 (by decide)),(R (R (zp false [17,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk65.2.2.1.2.2.2⟩,⟨Z1027,(R (zp true [7,22,59] [] 0 0 (by decide)) u60 60),Z1027,Z1027⟩,⟨Z1869,(R (zp true [19,25,59] [] 0 0 (by decide)) u60 60),Z1869,Z1869⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z384,(zp true [11,41] [32] 0 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z384⟩,⟨Z1155,(zp true [11,21,22] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2043,(zp true [21,38,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2846 56),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [22,28] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1278,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78),Z1278,Z1278⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [25,41,47] [] 0 0 (by decide)) u48 48),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 (R u62 Z3160 62) 64),(zp false [6,17,54] [] 0 0 (by decide)),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 0 (by decide)),(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92) u95 95),bk65.2.1.1.2.2.2⟩,⟨Z931,(R (zp true [41,59] [32] 0 1 (by decide)) u60 60),Z931,Z931⟩,⟨Z1583,(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [37,38,62] [] 0 0 (by decide)) u63 63),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z289,(m.conC 0 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z289⟩,⟨Z1067,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),Z1067,Z1067⟩,⟨Z1913,(zp true [19,37,41] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R Z2680 u120 120),(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z400,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),(zp false [24,51,54] [] 0 0 (by decide)),Z400⟩,⟨Z1175,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z1175,Z1175⟩,⟨Z2077,(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),Z2077,Z2077⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [25,38] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1315,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78),Z1315,Z1315⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [26,37,62] [] 0 0 (by decide)) u63 63),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3339,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z162,(zb 35 3 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z162⟩,⟨Z982,(R (zp true [7,11,59] [] 0 0 (by decide)) u60 60),Z982,Z982⟩,⟨Z1756,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1756,Z1756⟩,⟨bk113.1.1.1.1.1,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u60 60) u63 63),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z333,(zp true [7,25] [16] 1 0 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z333⟩,⟨Z1105,(R (zp true [7,38,59] [] 0 0 (by decide)) u60 60),Z1105,Z1105⟩,⟨Z1968,(R (zp true [21,25,31] [] 0 0 (by decide)) u32 32),Z1968,Z1968⟩,⟨Z2734,(zp false [3,17,24] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z478,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),(zp false [33,53,54] [] 0 0 (by decide)),Z478⟩,⟨Z1201,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,38,59] [] 0 0 (by decide)) u60 60),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2992,(zp false [5,20,24] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [26,59] [32] 0 1 (by decide)) u60 60),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1352 94),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u60 60),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3436,(zp false [9,23,54] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 2 (by decide)),(zp false [9,24,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z755,(zp true [28,38] [32] 0 1 (by decide)),Z755,Z755⟩,⟨Z1362,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u60 60) u78 78),Z1362,Z1362⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [28,38,59] [] 0 0 (by decide)) u60 60),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z176,(zb 37 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),Z176⟩,⟨Z988,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1772,(zp true [14,37,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.1.2.1,(zp false [5,9] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z341,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),(zp false [20,24,53] [] 0 0 (by decide)),Z341⟩,⟨(R Z1119 u30 30),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1976,(R (zp true [21,25,59] [] 0 0 (by decide)) u60 60),Z1976,Z1976⟩,⟨Z2770,(zp false [3,18,39] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z500,(zp true [14,41] [16] 1 0 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z500⟩,⟨Z1213,(zp true [11,35,38] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2173,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z2173,Z2173⟩,⟨Z2999,(zp false [5,20,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 2 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨(R Z824 u78 78),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u48 48),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u63 63) u78 78),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u60 60),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩⟩,⟨⟨Z194,(zb 42 0 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z194⟩,⟨Z1005,(zp true [7,21,25] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1837,(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),Z1837,Z1837⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,57] [46] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z363,(zp true [11,22] [32] 0 1 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),Z363⟩,⟨(R u94 Z1139 94),(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2008,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z2008,Z2008⟩,⟨Z2833,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [21,38] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1251 u120 120),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [5,30,53] [] 0 0 (by decide)) u95 95),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 0 (by decide)),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),bk65.1.2.1.2.2.2⟩,⟨Z904,(R (zp true [37,47] [32] 0 1 (by decide)) u48 48),Z904,Z904⟩,⟨(R u94 Z1500 94),(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨Z2479,(R (zp true [35,38,47] [] 0 0 (by decide)) u48 48),Z2479,Z2479⟩⟩,⟨⟨Z247,(zb 51 3 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z247⟩,⟨(R Z1037 u92 92),(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1880,(R (zp true [19,26,62] [] 0 0 (by decide)) u63 63),Z1880,Z1880⟩,⟨Z2662,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),Z2662,Z2662⟩⟩,⟨⟨Z389,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(zp false [23,51,53] [] 0 0 (by decide)),Z389⟩,⟨Z1160,(zp true [11,21,37] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2049,(R (zp true [21,41,59] [] 0 0 (by decide)) u60 60),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [5,9,24] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z592,(zp true [22,38] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1292,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3260 u95 95) u128 128),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 30 1 (by decide)),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u95 95),bk65.2.1.1.2.2.1⟩,⟨Z941,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u60 60),Z941,Z941⟩,⟨(R u94 Z1665 94),(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 61 2 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z299 u78 78)⟩,⟨Z1089,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1089,Z1089⟩,⟨Z1939,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1939,Z1939⟩,⟨bk49.2.1.2.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78),(R (R (zp false [27,30,53] [] 0 0 (by decide)) u92 92) u95 95),bk65.2.2.2.2.2.1⟩,⟨Z1184,(zp true [11,26,41] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2086,(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),Z2086,Z2086⟩,⟨Z2942,(zp false [5,17,20] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [25,59] [32] 0 1 (by decide)) u60 60),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1323,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),Z1323,Z1323⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [26,41,59] [] 0 0 (by decide)) u60 60),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3372,(zp false [9,18,23] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 0 (by decide)),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨(R Z775 u95 95),(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1375,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78),Z1375,Z1375⟩,⟨bk109.1.2.2.1.2,(R (zp true [28,41,62] [] 0 0 (by decide)) u63 63),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z182,(zb 37 5 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),Z182⟩,⟨Z992,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),Z992,Z992⟩,⟨Z1778,(R (zp true [14,38,59] [] 0 0 (by decide)) u60 60),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z347,(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z347⟩,⟨Z1125,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨Z1984,(zp true [21,26,35] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨(R Z2783 u120 120),(zp false [3,20,33] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [14,59] [32] 0 1 (by decide)) u60 60),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1222 u32 32),(zp true [11,37,41] [] 0 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2178,(R (zp true [25,26,47] [] 0 0 (by decide)) u48 48),Z2178,Z2178⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u95 95),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 19 4 (by decide)),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),bk1.1.2.1.2.1.1⟩,⟨(R Z829 u78 78),(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u60 60),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1421,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1421,Z1421⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u60 60),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 44 0 (by decide)),(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),bk1.2.2.2.1.1⟩,⟨Z1009,(zp true [7,21,37] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1858,(zp true [19,22,26] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R Z377 u16 16)⟩,⟨Z1148,(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),Z1148,Z1148⟩,⟨Z2021,(R (zp true [21,35,59] [] 0 0 (by decide)) u60 60),Z2021,Z2021⟩,⟨(R Z2837 u120 120),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [21,47] [16] 1 0 (by decide)) u48 48),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1257,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78),Z1257,Z1257⟩,⟨bk43.2.1.1.1.2.2,(zp true [25,37,41] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 25 2 (by decide)),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨Z908,(zp true [38,41] [32] 0 1 (by decide)),Z908,Z908⟩,⟨(R u94 Z1547 94),(R (zp true [14,22,47] [] 0 0 (by decide)) u48 48),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2485 u128 128),(R (zp true [35,41,59] [] 0 0 (by decide)) u60 60),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z262,(zb 55 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z262⟩,⟨Z1042,(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),Z1042,Z1042⟩,⟨Z1886,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1886,Z1886⟩,⟨Z2669,(zp false [23,53] [40] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z393,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(zp false [23,53,57] [] 0 0 (by decide)),Z393⟩,⟨Z1164,(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),Z1164,Z1164⟩,⟨(R u56 Z2055 56),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [5,9,54] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z604,(R (zp true [22,59] [32] 0 1 (by decide)) u60 60),Z604,Z604⟩,⟨Z1304,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78),Z1304,Z1304⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3318,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,(zb 33 1 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z146⟩,⟨Z960,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u63 63),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,28,59] [] 0 0 (by decide)) u60 60),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z310,(m.conC 6 (by decide)),(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),Z310⟩,⟨Z1094,(R (zp true [7,35,59] [] 0 0 (by decide)) u60 60),Z1094,Z1094⟩,⟨Z1950,(R (zp true [21,22,31] [] 0 0 (by decide)) u32 32),Z1950,Z1950⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,5,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z455,(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z455⟩,⟨Z1193,(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),Z1193,Z1193⟩,⟨(R Z2098 u120 120),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u62 Z2965 62),(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 Z1338 94),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3394,(zp false [9,20,53] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 4 (by decide)),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.2.2⟩,⟨Z810,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),Z810,Z810⟩,⟨Z1384,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78),Z1384,Z1384⟩,⟨bk109.1.2.2.1.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z186,(zb 38 3 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z186⟩,⟨Z996,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z996,Z996⟩,⟨Z1782,(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z351,(R (zp true [7,59] [32] 0 1 (by decide)) u60 60),(zp false [20,51,57] [] 0 0 (by decide)),Z351⟩,⟨(R u94 Z1129 94),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1988,(R (zp true [21,26,62] [] 0 0 (by decide)) u63 63),Z1988,Z1988⟩,⟨Z2787,(zp false [3,23,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1232,(R (zp true [11,38,62] [] 0 0 (by decide)) u63 63),Z1232,Z1232⟩,⟨Z2200,(zp true [25,28,35] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 3 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,38] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1466,(zp true [14,21,22] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u63 63),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 44 4 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1021,(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),Z1021,Z1021⟩,⟨Z1863,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z1863,Z1863⟩,⟨bk113.2.1.2.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z381,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z381⟩,⟨Z1152,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z1152,Z1152⟩,⟨Z2035,(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),Z2035,Z2035⟩,⟨(R u56 Z2843 56),(zp false [3,51,54] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z579,(zp true [22,25] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1267,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1267,Z1267⟩,⟨(R u43 Z2225 43),(R (zp true [25,38,47] [] 0 0 (by decide)) u48 48),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 27 0 (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.2⟩,⟨Z928,(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),Z928,Z928⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),(zp true [14,25,37] [] 0 0 (by decide)),(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z272,(zb 57 3 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z272⟩,⟨Z1063,(R (zp true [7,28,47] [] 0 0 (by decide)) u48 48),Z1063,Z1063⟩,⟨Z1890,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1890,Z1890⟩,⟨(R Z2676 u120 120),(zp false [24,53] [46] 0 1 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z397,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z397⟩,⟨Z1168,(R (zp true [11,22,59] [] 0 0 (by decide)) u60 60),Z1168,Z1168⟩,⟨Z2062,(R (zp true [22,25,59] [] 0 0 (by decide)) u60 60),Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [25,28] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1309,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2242,(R (zp true [26,35,59] [] 0 0 (by decide)) u60 60),Z2242,Z2242⟩,⟨Z3322,(zp false [9,17,23] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,(zb 35 0 (by decide)),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z159⟩,⟨Z970,(zp true [7,11,35] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1742,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z330,(zp true [7,21] [16] 1 0 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z330⟩,⟨Z1099,(R (zp true [7,37,59] [] 0 0 (by decide)) u60 60),Z1099,Z1099⟩,⟨Z1965,(R (zp true [21,22,47] [] 0 0 (by decide)) u48 48),Z1965,Z1965⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z472,(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [30,53,54] [] 0 0 (by decide)) u95 95),Z472⟩,⟨(R Z1198 u95 95),(R (zp true [11,28,62] [] 0 0 (by decide)) u63 63),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,37,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2986,(zp false [5,17,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R Z696 u30 30),(zp true [26,41] [16] 1 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1343,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3432,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 2 (by decide)),(zp false [9,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z820,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),Z820,Z820⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk109.2.1.2.1.1,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u63 63),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z190,(zb 41 2 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z190⟩,⟨Z1000,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),Z1000,Z1000⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,21,22] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z356,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u95 95),Z356⟩,⟨Z1133,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z1133,Z1133⟩,⟨Z1992,(zp true [21,28,41] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2828,(zp false [3,24,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [21,35] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1239,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1239,Z1239⟩,⟨Z2204,(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),Z2204,Z2204⟩,⟨(R Z3099 u128 128),(zp false [5,24,57] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 21 4 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [35,62] [32] 0 1 (by decide)) u63 63),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1491 u30 30),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [35,37,38] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 0 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk65.2.2.2.1.1⟩,⟨Z1028,(R (zp true [7,22,62] [] 0 0 (by decide)) u63 63),Z1028,Z1028⟩,⟨Z1873,(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),Z1873,Z1873⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z385,(R (zp true [11,47] [16] 1 0 (by decide)) u48 48),(zp false [23,39,51] [] 0 0 (by decide)),Z385⟩,⟨Z1156,(zp true [11,21,25] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2044,(R (zp true [21,38,47] [] 0 0 (by decide)) u48 48),Z2044,Z2044⟩,⟨(R u56 Z2847 56),(zp false [5,9,17] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [22,31] [16] 1 0 (by decide)) u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1279,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z1279,Z1279⟩,⟨bk107.2.1.1.1.1,(R (zp true [25,41,59] [] 0 0 (by decide)) u60 60),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 (R u62 Z3169 62) 64),(zp false [6,18,23] [] 0 0 (by decide)),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 1 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.1.2.1.1⟩,⟨Z932,(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),Z932,Z932⟩,⟨Z1584,(zp true [14,26,37] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 1 (by decide)),(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),(R Z294 u78 78)⟩,⟨Z1068,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),Z1068,Z1068⟩,⟨bk109.1.1.2.1.1,(R (zp true [19,37,59] [] 0 0 (by decide)) u60 60),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2681,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z401,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(zp false [24,51,57] [] 0 0 (by decide)),Z401⟩,⟨Z1177,(R (zp true [11,25,47] [] 0 0 (by decide)) u48 48),Z1177,Z1177⟩,⟨Z2079,(R (zp true [22,26,59] [] 0 0 (by decide)) u60 60),Z2079,Z2079⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [25,41] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1316,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78),Z1316,Z1316⟩,⟨bk107.2.1.2.1.2.2,(zp true [26,38,41] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3343,(zp false [9,17,39] [] 0 0 (by decide)),Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z164,(zb 35 4 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z164⟩,⟨Z983,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),Z983,Z983⟩,⟨Z1768,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,(zp true [7,26] [16] 1 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z334⟩,⟨Z1107,(R (zp true [7,38,62] [] 0 0 (by decide)) u63 63),Z1107,Z1107⟩,⟨Z1969,(zp true [21,25,35] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u62 (R u56 Z2748 56) 62),(zp false [3,17,39] [] 0 0 (by decide)),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z488,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),(zp false [39,51,53] [] 0 0 (by decide)),Z488⟩,⟨(R u56 Z1205 56),(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,38,62] [] 0 0 (by decide)) u63 63),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2994 u126 126),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [26,62] [32] 0 1 (by decide)) u63 63),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1353,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),Z1353,Z1353⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [28,35,62] [] 0 0 (by decide)) u63 63),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3437,(zp false [9,23,57] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 13 3 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z772,(zp true [28,41] [16] 1 0 (by decide)),Z772,Z772⟩,⟨Z1365,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u63 63) u78 78),Z1365,Z1365⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [28,38,62] [] 0 0 (by decide)) u63 63),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z177,(zb 37 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z177⟩,⟨Z989,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z989,Z989⟩,⟨Z1774,(R (zp true [14,37,59] [] 0 0 (by decide)) u60 60),Z1774,Z1774⟩,⟨bk49.1.2.2.2.1,(zp false [5,17] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z343,(zp true [7,37] [32] 0 1 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),Z343⟩,⟨(R Z1121 u30 30),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1979,(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),Z1979,Z1979⟩,⟨Z2779,(zp false [3,18,51] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z501,(zp true [14,41] [32] 0 1 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z501⟩,⟨(R u56 Z1214 56),(R (zp true [11,35,47] [] 0 0 (by decide)) u48 48),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2175,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2175,Z2175⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z35,(zb 18 3 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z35⟩,⟨(R Z825 u78 78),(R (R (zp true [31,59] [16] 0 0 (by decide)) u32 32) u60 60),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1412 u95 95),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u63 63) u78 78),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u63 63),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 42 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1006,(zp true [7,21,26] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1849,(R (zp true [19,21,59] [] 0 0 (by decide)) u60 60),Z1849,Z1849⟩,⟨Z2575,(zp false [17,20] [46] 0 1 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z365,(zp true [11,25] [16] 1 0 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z365⟩,⟨Z1140,(zp true [11,14,37] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2017,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z2017,Z2017⟩,⟨(R Z2834 u120 120),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [21,38] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1252 u120 120),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [5,33,53] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 1 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨Z905,(R (zp true [37,59] [32] 0 1 (by decide)) u60 60),Z905,Z905⟩,⟨(R u94 Z1501 94),(zp true [14,22,25] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R Z2482 u128 128),(R (zp true [35,38,59] [] 0 0 (by decide)) u60 60),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z249,(zb 51 4 (by decide)),(zp false [17,33,53] [] 0 0 (by decide)),Z249⟩,⟨(R Z1039 u92 92),(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1882,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1882,Z1882⟩,⟨Z2663,(zp false [20,54] [46] 0 1 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z390,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [23,51,54] [] 0 0 (by decide)),Z390⟩,⟨Z1161,(zp true [11,21,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2050,(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),Z2050,Z2050⟩,⟨(R u56 Z2852 56),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z593,(zp true [22,41] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1293,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨bk107.2.1.1.1.2.2,(zp true [26,28,41] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z3261 u95 95) u128 128),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 5 (by decide)),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),bk65.2.1.1.1.2.1⟩,⟨Z957,(R (R (zp true [47,62] [16] 0 0 (by decide)) u48 48) u63 63),Z957,Z957⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(zp true [14,28,37] [] 0 0 (by decide)),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z300,(zb 61 3 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z300⟩,⟨Z1090,(zp true [7,35,37] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1943,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1943,Z1943⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78),(R (R (zp false [27,30,54] [] 0 0 (by decide)) u92 92) u95 95),bk65.2.2.2.2.2.2⟩,⟨Z1186,(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),Z1186,Z1186⟩,⟨Z2088,(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),Z2088,Z2088⟩,⟨Z2946,(zp false [5,17,23] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [25,62] [32] 0 1 (by decide)) u63 63),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1327,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z1327,Z1327⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [26,41,62] [] 0 0 (by decide)) u63 63),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3375,(zp false [9,20,23] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 1 (by decide)),(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨(R Z776 u95 95),(R (zp true [28,59] [32] 0 1 (by decide)) u60 60),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1381,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),Z1381,Z1381⟩,⟨bk109.2.1.1.2.1,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z183,(zb 38 0 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),Z183⟩,⟨Z993,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z993,Z993⟩,⟨Z1779,(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z348,(R (zp true [7,47] [16] 1 0 (by decide)) u48 48),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z348⟩,⟨(R u94 Z1126 94),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1985,(zp true [21,26,41] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [14,62] [32] 0 1 (by decide)) u63 63),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1228,(R (zp true [11,37,59] [] 0 0 (by decide)) u60 60),Z1228,Z1228⟩,⟨Z2195,(R (zp true [25,26,59] [] 0 0 (by decide)) u60 60),Z2195,Z2195⟩,⟨bk107.2.2.2.1.1,(zp false [5,23,33] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 0 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [31,62] [16] 0 0 (by decide)) u32 32) u63 63),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1427,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z1427,Z1427⟩,⟨bk109.2.2.1.1.1,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u63 63),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 44 1 (by decide)),(zp false [17,24,33] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1014,(zp true [7,21,41] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1859,(zp true [19,22,28] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R Z378 u16 16)⟩,⟨Z1149,(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),Z1149,Z1149⟩,⟨Z2025,(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),Z2025,Z2025⟩,⟨(R Z2838 u120 120),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1258,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),Z1258,Z1258⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [25,37,47] [] 0 0 (by decide)) u48 48),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z87,(zb 25 4 (by decide)),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z87⟩,⟨Z922,(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),Z922,Z922⟩,⟨(R u94 Z1550 94),(R (zp true [14,22,59] [] 0 0 (by decide)) u60 60),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2486 u128 128),(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z263,(zb 55 3 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),Z263⟩,⟨Z1044,(R (zp true [7,28,31] [] 0 0 (by decide)) u32 32),Z1044,Z1044⟩,⟨Z1887,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1887,Z1887⟩,⟨Z2670,(zp false [23,53] [46] 0 1 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z394,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z394⟩,⟨Z1165,(zp true [11,22,26] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2056,(zp true [22,25,26] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u56 Z2856 56),(zp false [5,9,57] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z609,(R (zp true [22,62] [32] 0 1 (by decide)) u63 63),Z609,Z609⟩,⟨Z1305,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78),Z1305,Z1305⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u48 48),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3319,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z148,(zb 33 3 (by decide)),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z148⟩,⟨Z962,(zp true [7,11,14] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [14,28,62] [] 0 0 (by decide)) u63 63),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z320,(zp true [7,11] [32] 0 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z320⟩,⟨Z1095,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),Z1095,Z1095⟩,⟨Z1959,(zp true [21,22,35] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z459,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z459⟩,⟨(R Z1195 u95 95),(zp true [11,28,37] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2099 u120 120),(zp true [22,35,37] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2970 u60 60),(zp false [5,17,39] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 Z1339 94),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨bk107.2.2.1.1.1,(R (zp true [28,31,37] [] 0 0 (by decide)) u32 32),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3395,(zp false [9,20,57] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 5 (by decide)),(zp false [9,39,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z811,(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),Z811,Z811⟩,⟨Z1385,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z187,(zb 38 5 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z187⟩,⟨Z997,(zp true [7,14,37] [] 0 0 (by decide)),Z997,Z997⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z352,(R (zp true [7,62] [32] 0 1 (by decide)) u63 63),(zp false [20,53,54] [] 0 0 (by decide)),Z352⟩,⟨(R u94 Z1130 94),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1989,(zp true [21,28,35] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R u56 Z2790 56),(zp false [3,23,53] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z512,(zp true [19,38] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1233,(R (zp true [11,41,47] [] 0 0 (by decide)) u48 48),Z1233,Z1233⟩,⟨Z2201,(zp true [25,28,37] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 4 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk1.1.2.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,41] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1477,(zp true [14,21,25] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u60 60),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 44 5 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1022,(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),Z1022,Z1022⟩,⟨Z1864,(R (zp true [19,22,62] [] 0 0 (by decide)) u63 63),Z1864,Z1864⟩,⟨bk113.2.1.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z382,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u95 95),Z382⟩,⟨Z1153,(R (zp true [11,19,47] [] 0 0 (by decide)) u48 48),Z1153,Z1153⟩,⟨Z2038,(R (zp true [21,37,59] [] 0 0 (by decide)) u60 60),Z2038,Z2038⟩,⟨(R u56 Z2844 56),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z581,(zp true [22,26] [16] 1 0 (by decide)),Z581,Z581⟩,⟨Z1275,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [25,38,59] [] 0 0 (by decide)) u60 60),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3153 u126 126),(zp false [6,17,23] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z113,(zb 27 1 (by decide)),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z113⟩,⟨Z929,(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),Z929,Z929⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (zp true [14,25,47] [] 0 0 (by decide)) u48 48),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨bk49.1.1.1.1.2.1,(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z277,(m.conC 2 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z277⟩,⟨Z1064,(R (zp true [7,28,59] [] 0 0 (by decide)) u60 60),Z1064,Z1064⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2677 u120 120),(zp false [24,57] [40] 1 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z398,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [24,39,57] [] 0 0 (by decide)),Z398⟩,⟨Z1170,(R (zp true [11,22,62] [] 0 0 (by decide)) u63 63),Z1170,Z1170⟩,⟨(R u56 Z2065 56),(zp true [22,26,28] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2863 56),(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u95 95),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [25,35] [16] 1 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1310,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [26,35,62] [] 0 0 (by decide)) u63 63),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3324,(zp false [9,17,24] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,(zb 35 1 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z160⟩,⟨Z979,(zp true [7,11,38] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1754,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z331,(zp true [7,21] [32] 0 1 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z331⟩,⟨Z1101,(R (zp true [7,37,62] [] 0 0 (by decide)) u63 63),Z1101,Z1101⟩,⟨Z1966,(R (zp true [21,22,59] [] 0 0 (by decide)) u60 60),Z1966,Z1966⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z475,(zp true [14,28] [16] 1 0 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),Z475⟩,⟨(R Z1199 u95 95),(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [22,37,59] [] 0 0 (by decide)) u60 60),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2987,(zp false [5,18,24] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u94 Z1350 94),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨bk45.2.1.1.1.2.2,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,⟨Z3433,(zp false [9,23,51] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 4 (by decide)),(zp false [9,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z821,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),Z821,Z821⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2328 109),(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z191,(zb 41 3 (by decide)),(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),Z191⟩,⟨Z1002,(R (zp true [7,19,59] [] 0 0 (by decide)) u60 60),Z1002,Z1002⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,21,28] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z357,(zp true [11,19] [16] 1 0 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z357⟩,⟨(R u94 Z1135 94),(zp true [11,14,21] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1993,(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),Z1993,Z1993⟩,⟨Z2829,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2829,Z2829⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1241,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1241,Z1241⟩,⟨Z2205,(R (zp true [25,28,59] [] 0 0 (by decide)) u60 60),Z2205,Z2205⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 22 3 (by decide)),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.2⟩,⟨Z883,(zp true [37,38] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u94 Z1497 94),(zp true [14,21,41] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 2 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1031,(zp true [7,25,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1875,(zp true [19,26,37] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2628,(zp false [18,20] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z386,(R (zp true [11,47] [32] 0 1 (by decide)) u48 48),(zp false [23,39,53] [] 0 0 (by decide)),Z386⟩,⟨Z1157,(zp true [11,21,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2046,(R (zp true [21,38,59] [] 0 0 (by decide)) u60 60),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [5,9,18] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z589,(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),Z589,Z589⟩,⟨Z1281,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [25,41,62] [] 0 0 (by decide)) u63 63),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u62 (R Z3183 u30 30) 62),(zp false [6,23,53] [] 0 0 (by decide)),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 28 3 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z933,(R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u60 60),Z933,Z933⟩,⟨Z1586,(zp true [14,26,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u60 60),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 61 0 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨Z1071,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),Z1071,Z1071⟩,⟨bk109.1.1.2.2.1,(R (zp true [19,37,62] [] 0 0 (by decide)) u63 63),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z402,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(zp false [24,53,54] [] 0 0 (by decide)),Z402⟩,⟨Z1178,(R (zp true [11,25,59] [] 0 0 (by decide)) u60 60),Z1178,Z1178⟩,⟨Z2080,(zp true [22,28,41] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [25,47] [16] 1 0 (by decide)) u48 48),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1317,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [26,38,59] [] 0 0 (by decide)) u60 60),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3353,(zp false [9,17,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z172,(zb 35 5 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),Z172⟩,⟨Z984,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1769,(zp true [14,35,41] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨Z2522,(zp false [3,39] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z335,(zp true [7,28] [16] 1 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z335⟩,⟨Z1108,(R (zp true [7,41,47] [] 0 0 (by decide)) u48 48),Z1108,Z1108⟩,⟨Z1972,(zp true [21,25,37] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u62 (R u56 Z2749 56) 62),(zp false [3,17,54] [] 0 0 (by decide)),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z489,(zp true [14,35] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z489⟩,⟨Z1207,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1207,Z1207⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,41,47] [] 0 0 (by decide)) u48 48),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2995 u126 126),(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1357 u92 92),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.1.2.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u60 60),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3439,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 13 4 (by decide)),(R (R (zp false [9,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk65.1.1.1.1.2.1⟩,⟨(R Z773 u95 95),(zp true [28,41] [32] 0 1 (by decide)),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1367,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1367,Z1367⟩,⟨bk109.1.2.2.2.1,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z178,(zb 37 3 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),Z178⟩,⟨Z990,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1775,(R (zp true [14,37,62] [] 0 0 (by decide)) u63 63),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z344,(zp true [7,38] [32] 0 1 (by decide)),(R (R (zp false [20,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z344⟩,⟨(R u94 Z1123 94),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1982,(zp true [21,26,28] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [3,18,54] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z505,(R (zp true [14,47] [16] 1 0 (by decide)) u48 48),(zp false [53,54,57] [] 0 0 (by decide)),Z505⟩,⟨(R u56 Z1217 56),(R (zp true [11,35,59] [] 0 0 (by decide)) u60 60),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2176,(zp true [25,26,28] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,23,24] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 4 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨(R Z826 u78 78),(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u60 60),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1415,(zp true [14,19,22] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 2 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1007,(zp true [7,21,28] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1850,(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),Z1850,Z1850⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z366,(zp true [11,26] [16] 1 0 (by decide)),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z366⟩,⟨(R u94 Z1141 94),(zp true [11,14,41] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2018,(zp true [21,35,41] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2835 u120 120),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,41] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1254,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u60 60),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3105,(zp false [5,39,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 2 (by decide)),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z906,(R (zp true [37,62] [32] 0 1 (by decide)) u63 63),Z906,Z906⟩,⟨(R Z1518 u95 95),(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2483,(R (zp true [35,38,62] [] 0 0 (by decide)) u63 63),Z2483,Z2483⟩⟩,⟨⟨Z251,(m.conC 3 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z251⟩,⟨(R Z1040 u92 92),(zp true [7,26,35] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1884,(R (zp true [19,28,59] [] 0 0 (by decide)) u60 60),Z1884,Z1884⟩,⟨Z2664,(zp false [23,24] [46] 0 1 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z391,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(zp false [23,51,57] [] 0 0 (by decide)),Z391⟩,⟨Z1162,(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),Z1162,Z1162⟩,⟨(R u56 Z2052 56),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),(zp false [5,9,39] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z596,(R (zp true [22,47] [16] 1 0 (by decide)) u48 48),Z596,Z596⟩,⟨Z1301,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z3262 u95 95) u128 128),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 11 (by decide)),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u95 95),bk65.2.1.1.1.2.2⟩,⟨Z958,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u63 63),Z958,Z958⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,28,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [38,41,47] [] 0 0 (by decide)) u48 48),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z308,(zb 61 4 (by decide)),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z308⟩,⟨Z1091,(zp true [7,35,38] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1944,(zp true [21,22,25] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨bk113.2.2.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78),(R (R (zp false [27,30,57] [] 0 0 (by decide)) u92 92) u95 95),bk65.2.2.2.2.1.2⟩,⟨Z1187,(R (zp true [11,26,59] [] 0 0 (by decide)) u60 60),Z1187,Z1187⟩,⟨Z2090,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z2090,Z2090⟩,⟨(R u62 Z2963 62),(zp false [5,17,24] [] 0 0 (by decide)),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,28] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1328 u30 30),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3392,(zp false [9,20,24] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 2 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z808,(R (zp true [28,62] [32] 0 1 (by decide)) u63 63),Z808,Z808⟩,⟨Z1382,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1382,Z1382⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z184,(zb 38 1 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z184⟩,⟨Z994,(zp true [7,14,21] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1780,(R (zp true [14,41,47] [] 0 0 (by decide)) u48 48),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,23] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z349,(R (zp true [7,47] [32] 0 1 (by decide)) u48 48),(zp false [20,33,53] [] 0 0 (by decide)),Z349⟩,⟨Z1127,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1986,(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),Z1986,Z1986⟩,⟨(R Z2785 u126 126),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z509,(zp true [19,22] [16] 1 0 (by decide)),Z509,Z509⟩,⟨Z1229,(R (zp true [11,37,62] [] 0 0 (by decide)) u63 63),Z1229,Z1229⟩,⟨Z2197,(R (zp true [25,26,62] [] 0 0 (by decide)) u63 63),Z2197,Z2197⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 1 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u63 63),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (zp true [14,19,59] [] 0 0 (by decide)) u60 60),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u48 48),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 44 2 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1016,(R (zp true [7,21,47] [] 0 0 (by decide)) u48 48),Z1016,Z1016⟩,⟨Z1861,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1861,Z1861⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R Z379 u16 16)⟩,⟨Z1150,(zp true [11,19,21] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2028,(zp true [21,37,38] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2841 56),(zp false [3,39,54] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z559,(R (zp true [21,62] [32] 0 1 (by decide)) u63 63),Z559,Z559⟩,⟨Z1260,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1260,Z1260⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [25,37,59] [] 0 0 (by decide)) u60 60),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 0 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.2.1.2.1.2.2⟩,⟨Z923,(R (zp true [38,59] [16] 1 0 (by decide)) u60 60),Z923,Z923⟩,⟨(R u94 Z1556 94),(zp true [14,25,26] [] 0 0 (by decide)),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z267,(m.conC 9 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),Z267⟩,⟨Z1046,(zp true [7,28,35] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨Z1888,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1888,Z1888⟩,⟨Z2674,(zp false [23,54] [46] 0 1 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z395,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z395⟩,⟨Z1166,(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),Z1166,Z1166⟩,⟨(R u56 Z2059 56),(zp true [22,25,28] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [25,26] [16] 1 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1306,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),Z1306,Z1306⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3320,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,(zb 33 4 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z152⟩,⟨Z967,(zp true [7,11,26] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z328,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [18,39,53] [] 0 0 (by decide)),Z328⟩,⟨Z1096,(zp true [7,37,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1962,(zp true [21,22,37] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z469,(zp true [14,22] [16] 1 0 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z469⟩,⟨(R Z1196 u95 95),(R (zp true [11,28,47] [] 0 0 (by decide)) u48 48),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2100 u120 120),(R (zp true [22,35,59] [] 0 0 (by decide)) u60 60),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2975,(zp false [5,17,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(zp true [26,37] [32] 0 1 (by decide)),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 Z1340 94),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨bk45.1.2.2.2.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3399,(zp false [9,23,24] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 0 (by decide)),(zp false [9,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z812,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),Z812,Z812⟩,⟨Z1400,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78),Z1400,Z1400⟩,⟨bk109.1.2.1.2.1,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u48 48),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z188,(zb 41 0 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),Z188⟩,⟨Z998,(R (zp true [7,14,59] [] 0 0 (by decide)) u60 60),Z998,Z998⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z353,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [20,53,57] [] 0 0 (by decide)),Z353⟩,⟨Z1131,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z1131,Z1131⟩,⟨Z1990,(zp true [21,28,37] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2797 56),(zp false [3,23,54] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [19,47] [16] 1 0 (by decide)) u48 48),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1235,(R (zp true [11,41,59] [] 0 0 (by decide)) u60 60),Z1235,Z1235⟩,⟨Z2202,(zp true [25,28,38] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3080,(zp false [5,24,51] [] 0 0 (by decide)),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 21 0 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [35,47] [32] 0 1 (by decide)) u48 48),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1489 u30 30),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u48 48) u63 63),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 4 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1025,(zp true [7,22,35] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1866,(R (zp true [19,25,47] [] 0 0 (by decide)) u48 48),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z383,(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z383⟩,⟨Z1154,(R (zp true [11,19,59] [] 0 0 (by decide)) u60 60),Z1154,Z1154⟩,⟨Z2041,(R (zp true [21,37,62] [] 0 0 (by decide)) u63 63),Z2041,Z2041⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [5,6,53] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [22,28] [16] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1276,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z1276,Z1276⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [25,38,62] [] 0 0 (by decide)) u63 63),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 (R u62 Z3159 62) 64),(zp false [6,17,24] [] 0 0 (by decide)),(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 27 3 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.2⟩,⟨Z930,(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),Z930,Z930⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (zp true [14,25,59] [] 0 0 (by decide)) u60 60),(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [37,38,59] [] 0 0 (by decide)) u60 60),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z286,(m.conC 8 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),Z286⟩,⟨Z1065,(R (zp true [7,28,62] [] 0 0 (by decide)) u63 63),Z1065,Z1065⟩,⟨bk45.1.2.1.1.1,(R (zp true [19,35,59] [] 0 0 (by decide)) u60 60),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R Z2679 u120 120),(zp false [24,57] [46] 0 1 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z399,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78),(zp false [24,51,53] [] 0 0 (by decide)),Z399⟩,⟨Z1172,(zp true [11,25,28] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨(R u56 Z2068 56),(zp true [22,26,41] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z617 u92 92),(zp true [25,37] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1311,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78),Z1311,Z1311⟩,⟨bk43.2.1.2.1.1,(R (zp true [26,37,59] [] 0 0 (by decide)) u60 60),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3325,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,(zb 35 2 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z161⟩,⟨Z980,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),Z980,Z980⟩,⟨Z1755,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z332,(zp true [7,22] [32] 0 1 (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),Z332⟩,⟨Z1102,(R (zp true [7,38,47] [] 0 0 (by decide)) u48 48),Z1102,Z1102⟩,⟨Z1967,(R (zp true [21,22,62] [] 0 0 (by decide)) u63 63),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z477,(zp true [14,28] [32] 0 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),Z477⟩,⟨(R Z1200 u95 95),(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,37,62] [] 0 0 (by decide)) u63 63),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2988,(zp false [5,20,23] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z724,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),Z724,Z724⟩,⟨(R u94 Z1351 94),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨bk45.1.2.2.1.1,(R (zp true [28,35,47] [] 0 0 (by decide)) u48 48),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3434,(zp false [9,23,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 0 (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z822,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z822,Z822⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2329,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z2329,Z2329⟩⟩,⟨⟨Z192,(zb 41 4 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),Z192⟩,⟨Z1003,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),Z1003,Z1003⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u95 95),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z359,(zp true [11,21] [16] 1 0 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),Z359⟩,⟨(R u94 Z1136 94),(zp true [11,14,22] [] 0 0 (by decide)),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1994,(R (zp true [21,28,59] [] 0 0 (by decide)) u60 60),Z1994,Z1994⟩,⟨Z2830,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,37] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1244,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1244,Z1244⟩,⟨Z2206,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),Z2206,Z2206⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 0 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.1⟩,⟨Z894,(zp true [37,41] [16] 1 0 (by decide)),Z894,Z894⟩,⟨(R u94 Z1498 94),(R (zp true [14,21,47] [] 0 0 (by decide)) u48 48),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [35,37,59] [] 0 0 (by decide)) u60 60),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 4 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨Z1034,(R (zp true [7,25,47] [] 0 0 (by decide)) u48 48),Z1034,Z1034⟩,⟨Z1877,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1877,Z1877⟩,⟨(R u56 Z2647 56),(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z387,(R (zp true [11,59] [32] 0 1 (by decide)) u60 60),(zp false [23,39,54] [] 0 0 (by decide)),Z387⟩,⟨Z1158,(zp true [11,21,28] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2047,(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),Z2047,Z2047⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [5,9,20] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [22,35] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1283,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3248,(zp false [6,24,57] [] 0 0 (by decide)),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 28 4 (by decide)),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk65.2.1.1.2.1.1⟩,⟨Z934,(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u60 60),Z934,Z934⟩,⟨Z1589,(R (zp true [14,26,47] [] 0 0 (by decide)) u48 48),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u63 63),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 61 1 (by decide)),(R (R (zp false [18,27,30] [] 0 0 (by decide)) u92 92) u95 95),(R Z297 u78 78)⟩,⟨Z1077,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1077,Z1077⟩,⟨bk109.1.1.2.1.2,(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [24,53,57] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1180,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),Z1180,Z1180⟩,⟨Z2082,(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),Z2082,Z2082⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [25,47] [32] 0 1 (by decide)) u48 48),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1321,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78),Z1321,Z1321⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [26,38,62] [] 0 0 (by decide)) u63 63),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3357,(zp false [9,17,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,(zb 36 2 (by decide)),(zp false [17,18,24] [] 0 0 (by decide)),Z174⟩,⟨Z985,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1770,(R (zp true [14,35,59] [] 0 0 (by decide)) u60 60),Z1770,Z1770⟩,⟨bk49.1.2.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z336,(zp true [7,28] [32] 0 1 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z336⟩,⟨Z1111,(R (zp true [7,41,59] [] 0 0 (by decide)) u60 60),Z1111,Z1111⟩,⟨Z1973,(zp true [21,25,41] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u56 Z2750 56),(zp false [3,18,23] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z495,(zp true [14,37] [32] 0 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z495⟩,⟨(R u56 Z1208 56),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2155,(R (zp true [22,41,59] [] 0 0 (by decide)) u60 60),Z2155,Z2155⟩,⟨(R Z2997 u126 126),(zp false [5,20,33] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1360,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z1360,Z1360⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [28,37,62] [] 0 0 (by decide)) u63 63),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3451,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
