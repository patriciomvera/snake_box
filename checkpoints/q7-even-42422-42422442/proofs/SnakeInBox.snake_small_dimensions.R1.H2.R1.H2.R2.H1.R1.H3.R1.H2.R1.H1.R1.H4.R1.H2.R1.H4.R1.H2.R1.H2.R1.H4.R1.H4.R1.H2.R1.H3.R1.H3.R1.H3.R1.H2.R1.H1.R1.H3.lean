import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106334) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 116554675683395) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 122608163455012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 8707745989688981749780) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3326245) (lf 11476787339) (lf 11476787339)) (node (lf 16174669969) (lf 12214255644) (lf 16174669969) (lf 16174669969)) (node (lf 8117504253868195217548) (lf 1062972121565462608) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 1153019369732063270) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957257) (lf 3391829) (lf 5435957257) (lf 5435957257)) (node (lf 16577454263) (lf 100067638165556) (lf 16577454263) (lf 16577454263)) (node (lf 942163) (lf 1062957271447273480) (lf 942163) (lf 942163)) (node (lf 13577380161132323242064) (lf 1153019369732505650) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 85231410240267290920763402) (lf 3506557) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 17046683768) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 7674728317161321299980) (lf 761939) (lf 761939)) (lf 2056315))) (node (node (node (lf 1597575) (lf 70926621089889) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 94567664025616) (lf 33538124898317) (lf 33538124898317)) (node (lf 972891882211819716) (lf 122608163455014) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7852564517) (lf 140746078601252) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3457327) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619602099) (lf 113256140750876) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 1062926485121237000) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 8707664936990316838954) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 12214599734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705007206597) (lf 6936615359831718608908) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 8707800054874742849596) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563215) (lf 10939990040) (lf 2080563215) (lf 2080563215)) (node (lf 105015911243935) (lf 114354779979784) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056415) (lf 1062927584633061390) (lf 2056415) (lf 2056415)) (lf 16846250171))) (node (node (node (lf 4630814725) (lf 3227913) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 79172891050000) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1098994318964588586) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 855787287454646308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81604190059559036492267526) (lf 3440955) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 139648580960286) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434569) (lf 6979616776) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834670) (lf 9445615764733333897258) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087250813074) (lf 3195245) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001528610987) (lf 116561655005256) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 1062926485121433612) (lf 974871) (lf 974871)) (node (lf 112434676557187077582389300) (lf 9445669818923978719294) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6509813777) (lf 918841538447507508) (lf 6509813777) (lf 6509813777)) (node (lf 1663171) (lf 846753702135431180) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 8707800029585975410702) (lf 6241820701) (lf 6241820701)) (lf 139105067245805))) (node (node (node (lf 79791760533807327459983364) (lf 3293467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 131951596797976) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323595) (lf 1062972120223285308) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 1062963868517138468) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198828687) (lf 3424585) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443220149) (lf 138550008840236) (lf 16443220149) (lf 16443220149)) (node (lf 114912858317001) (lf 855781789896425480) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855513644349823500462) (lf 7674692309255023198258) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282224791) (lf 3178869) (lf 12282224791) (lf 12282224791)) (node (lf 33538661785629) (lf 13825409102) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076798002143725928598) (lf 7010564465713276665868) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 8781713142954398154832) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773348927598900822020) (lf 1335392) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 116008409137172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8657838161) (lf 8707628896098669903892) (lf 8657838161) (lf 8657838161)) (lf 9335178535360133824700)))) (node (node (node (node (lf 90119) (lf 9445881518900173848766) (lf 90119) (lf 90119)) (node (lf 129204361732267) (lf 684626310076760080) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874309) (lf 116012436029476) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 9002947938064399990804) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3260711) (lf 1155085) (lf 1155085)) (node (lf 1974417) (lf 13690830876) (lf 1974417) (lf 1974417)) (node (lf 8707854109071898083468) (lf 1099008066416705644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623227781164) (lf 103361072824358) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14026940557) (lf 3539285) (lf 14026940557) (lf 14026940557)) (node (lf 12282405017) (lf 113261777895476) (lf 12282405017) (lf 12282405017)) (node (lf 1990867) (lf 1071971067906097160) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 9445831941913494585394) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550627475) (lf 3408255) (lf 12550627475) (lf 12550627475)) (node (lf 34638576082975) (lf 8855365006862502707272) (lf 34638576082975) (lf 34638576082975)) (node (lf 680011) (lf 9445669791436188024844) (lf 680011) (lf 680011)) (lf 8523833451))) (node (node (node (lf 1335443) (lf 141304291885296) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 102264245534736) (lf 59927477723173) (lf 59927477723173)) (node (lf 118761216090308) (lf 950357389318963242) (lf 118761216090308) (lf 118761216090308)) (node (lf 16443547845) (lf 936842186350477348) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 3277107) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816619585683) (lf 95668115193886) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 936826793187459080) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368015970476) (lf 7674692304856976687146) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801187861) (lf 3162467) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559979) (lf 139650191573046) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002018649834406084) (lf 666609713080860684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 1071960072790016060) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014032031887) (lf 1335324) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551833775) (lf 14160822280) (lf 140200551833775) (lf 140200551833775)) (node (lf 1728667) (lf 6936741461720796839950) (lf 1728667) (lf 1728667)) (lf 70926889558077))) (node (node (node (lf 107762072780933) (lf 3195149) (lf 107762072780933) (lf 107762072780933)) (node (lf 25841409253391) (lf 86871619387416) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 1062965522482430002) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040712) (lf 1062952873400696868) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365063) (lf 3277117) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299813) (lf 9371729710346070769708) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843434513) (lf 140746078584840) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735783) (lf 9002947950159027896362) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 138551887888456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777863) (lf 846753699786440716) (lf 1777863) (lf 1777863)) (node (lf 139104664576181) (lf 9002947964452679057476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6509764625) (lf 13087752250) (lf 6509764625) (lf 6509764625)) (node (lf 97926681115941660810297348) (lf 1004417075508805644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 801722100888141844) (lf 14832804045) (lf 14832804045)) (lf 141304224719037))) (node (node (node (lf 9740205143287027277828) (lf 3473693) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040583343) (lf 8855337958876459368472) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 1153024867290472508) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 129749620686884) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574581174406) (lf 3375437) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1499191) (lf 9297969756748374245422) (lf 1499191) (lf 1499191)) (node (lf 114912858284177) (lf 1071954575231434760) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 9002857882564526833714) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 3408249) (lf 1677893641) (lf 1677893641)) (node (lf 11658900734477227950124) (lf 131955623329876) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8120901717) (lf 8781451896792614846476) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 9445831958406169002064) (lf 16577880247) (lf 16577880247))) (node (node (lf 10846928735012479320070) (lf 16107462768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302198343) (lf 950362885400789012) (lf 5302198343) (lf 5302198343)) (node (lf 876647) (lf 7010564470111323176980) (lf 876647) (lf 876647)) (lf 115457138711704186634747998)))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 783705503086903312) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57730333745161) (lf 129756532932644) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 1153002877058088980) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217707533) (lf 3195179) (lf 42334217707533) (lf 42334217707533)) (node (lf 63225610018867) (lf 16107044892) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929465414) (lf 1153055659991761012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 936856480001851430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812127763) (lf 3473751) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 12080578612) (lf 1531963) (lf 1531963)) (node (lf 64327135043605) (lf 140746079141896) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347153) (lf 9445588753031174275132) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 33537051025421) (lf 79169333723152) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216672815) (lf 139646433427552) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608356753915930) (lf 9003074034455920082956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114833147))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 12684992683) (lf 116557896908816) (lf 12684992683) (lf 12684992683)) (node (lf 7181295691) (lf 950363986388828202) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 1098971775351734308) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3506485) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273753084066) (lf 109961766567966) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125265038) (lf 936830091722391560) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856929871) (lf 9002857878166480322602) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190675) (lf 3342691) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648923) (lf 116560715481146) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002017000365523092) (lf 9445399575458545303564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159669) (lf 9445795918614033694780) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 999903581552459918) (lf 116559171977244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1144019321196298414) (lf 1004384090159480844) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9224371956932425629850) (lf 7231970431693979353102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114852675792889672658419772))) (node (node (node (lf 4764803079) (lf 3162383) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 810731502253277208) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 950367286131720252) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 936853181466918948) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 3547567) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950764785684) (lf 102266124582956) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 62128917192781) (lf 846770192460890120) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191861423) (lf 1153014971685994538) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3691175943) (lf 3342703) (lf 3691175943) (lf 3691175943)) (node (lf 9224227823600260169882) (lf 13690994764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 7010528436916257636364) (lf 2023635) (lf 2023635)) (node (lf 1135041812513980628) (lf 1153029265337155652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 417827) (lf 13423370312) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 1071979316256817164) (lf 112713432342661) (lf 112713432342661)) (node (lf 794719) (lf 1062930883167944724) (lf 794719) (lf 794719)) (lf 139104664527069))) (node (node (node (lf 2885787659) (lf 3440927) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 1080950779503951900) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960662733) (lf 1062972120357503038) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1099008059235991588) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3359055) (lf 1140973581) (lf 1140973581)) (node (lf 11437260579116744491030) (lf 112161863598126) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178579089) (lf 936852081955274760) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084202601) (lf 8707718984583891894322) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118757524684948) (lf 3506553) (lf 118757524684948) (lf 118757524684948)) (node (lf 139100906021045) (lf 16107044960) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288921) (lf 7674692288364302270476) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280365750) (lf 1153055653616320616) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88859811120685952352403462) (lf 1335416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302181895) (lf 1062972117538930708) (lf 5302181895) (lf 5302181895)) (node (lf 106994141370981130044981282) (lf 9445534687845413175316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1597573) (lf 70927023743073) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 79172890492944) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 140751649374244) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 9445831925420820168724) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000833945388945089052676) (lf 3375405) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92484965266054652776169490) (lf 918844280247222300) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644899552838074382) (lf 846753699786227720) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 1153055653616320550) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 109963377180726) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510599237829) (lf 1153052355081388040) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731837136) (lf 8781532987974186729532) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 33537050976269) (lf 9664225296) (lf 33537050976269) (lf 33537050976269)) (node (lf 96114251522628260181950494) (lf 116009885581320) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2056413) (lf 765690004797423630) (lf 2056413) (lf 2056413)) (lf 17114816755))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 138548129792016) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 116009886089258) (lf 13758980235) (lf 13758980235)) (node (lf 135255904018630) (lf 936846584397053988) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 918828891648401540) (lf 3424567) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 10603986974) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 97859890610184) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324271) (lf 8781505956480817807402) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136316053) (lf 3260777) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 138550948364346) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 855760899175383052) (lf 729111) (lf 729111)) (node (lf 66528306045013) (lf 936853183077679166) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080612369) (lf 11678277678) (lf 2080612369) (lf 2080612369)) (node (lf 581699) (lf 1004396184787566604) (lf 581699) (lf 581699)) (node (lf 8389402717) (lf 8781496933888400261134) (lf 8389402717) (lf 8389402717)) (lf 114852675792886373586534460))) (node (node (node (lf 13355835527) (lf 3227925) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585039) (lf 112160387203096) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827885064449117683724) (lf 1004417078730031164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7181262891) (lf 107759119400996) (lf 7181262891) (lf 7181262891))) (node (node (lf 113811198697611) (lf 3293509) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443154611) (lf 116559775957036) (lf 16443154611) (lf 16443154611)) (node (lf 53331750363153) (lf 1062942977795899400) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 9445804915917683802154) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282175639) (lf 3457393) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860085) (lf 139651667968076) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826967) (lf 8781415867995595816972) (lf 1826967) (lf 1826967)) (node (lf 9298262528114529304756) (lf 9445804930211334963268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 55528894341157) (lf 13826023502) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 116008006483982) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 6567806583544469602324) (lf 1827023) (lf 1827023)) (lf 9445872513900345131228))) (node (node (node (lf 10403029131) (lf 3195173) (lf 10403029131) (lf 10403029131)) (node (lf 11745468561) (lf 11677319196) (lf 11745468561) (lf 11745468561)) (node (lf 121509793800333) (lf 1062965523690389572) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 801734195516096550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957263) (lf 3490127) (lf 5435957263) (lf 5435957263)) (node (lf 12819292339) (lf 131953073193006) (lf 12819292339) (lf 12819292339)) (node (lf 1080978823360118928) (lf 1098981670956531720) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129722695761) (lf 9002947954557074407474) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378251) (lf 3375485) (lf 1946378251) (lf 1946378251)) (node (lf 1135011022429913260) (lf 16107110512) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564368585) (lf 9002857861673805905932) (lf 14564368585) (lf 14564368585)) (lf 13872528070710259515480)) (node (node (lf 32438747488267) (lf 17046986878) (lf 32438747488267) (lf 32438747488267)) (node (lf 13490512007) (lf 116009885581348) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 8707709960891962720276) (lf 1876163) (lf 1876163)) (lf 141304358887615))))) (node (node (node (node (node (lf 90117) (lf 9445881521099734106302) (lf 90117) (lf 90117)) (node (lf 90068884532266470469812234) (lf 1144030866671910996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 116011227922468) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 9002893894868871446548) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3162407) (lf 13624270987) (lf 13624270987)) (node (lf 1417361) (lf 954863182198259740) (lf 1417361) (lf 1417361)) (node (lf 8707800064226900869260) (lf 1071972723750453328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 855787287454646310) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956877) (lf 3424597) (lf 9731956877) (lf 9731956877)) (node (lf 105015642841239) (lf 102266661453876) (lf 105015642841239) (lf 105015642841239)) (node (lf 679955) (lf 1098986069003108360) (lf 679955) (lf 679955)) (node (lf 13577380161132323209296) (lf 9003074055346641010738) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10671579283) (lf 3539325) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 139654889193596) (lf 34638576148527) (lf 34638576148527)) (node (lf 761931) (lf 936825695286984716) (lf 761931) (lf 761931)) (lf 8523849851))) (node (node (node (lf 1204363) (lf 141304359002353) (lf 1204363) (lf 1204363)) (node (lf 59927477723179) (lf 95667175669776) (lf 59927477723179) (lf 59927477723179)) (node (lf 114362699792580) (lf 116012436029478) (lf 114362699792580) (lf 114362699792580)) (node (lf 6778560549) (lf 801734195516096548) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 3506479) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617462112403) (lf 1080980466318344220) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717255) (lf 1098955282677071880) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167116) (lf 9445534699940041080874) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 29139004497941) (lf 3473761) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330671253) (lf 8707502790911056789516) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846332147) (lf 8781587031169715273788) (lf 16846332147) (lf 16846332147))) (node (node (lf 4228112399) (lf 10201096216) (lf 4228112399) (lf 4228112399)) (node (lf 140200551866543) (lf 116012436029448) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826971) (lf 1071934784022020110) (lf 1826971) (lf 1826971)) (lf 9372081034555501134010))) (node (node (node (lf 10000375941) (lf 3293449) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 810731499300290584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921925) (lf 1153037514493132842) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 882808885621522468) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723237347941498886) (lf 3506491) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987412517) (lf 1134993975838244894) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523123217) (lf 129749620129800) (lf 44535523123217) (lf 44535523123217)) (node (lf 110620845065368920025317422) (lf 936842187961401386) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 3244397) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816351084699) (lf 13422559304) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 1071933684510392332) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434528969722038816768052) (lf 9445795919713545322558) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1946361873) (lf 12215148598) (lf 1946361873) (lf 1946361873)) (node (lf 1613893) (lf 1004406080392364044) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 8781587005880947834894) (lf 8389369933) (lf 8389369933)) (lf 139105067180221))) (node (node (node (lf 9740205138888510980100) (lf 3375389) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 10201530392) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082829) (lf 1071979319478042684) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 1071971067906097188) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 3457353) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443154581) (lf 139649520484396) (lf 16443154581) (lf 16443154581)) (node (lf 132505178595533) (lf 936846584397053960) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762365821102) (lf 846774593460338738) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282159239) (lf 3277173) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810925) (lf 138552290541646) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777753) (lf 7674647252368028483596) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 9003074071839315427408) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274414894044026257412) (lf 786499) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 116008409153556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194929471084095537232) (lf 9002776801278559600660) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 9445872510601273245884)))) (node (node (node (node (lf 548875) (lf 9408965512754617893054) (lf 548875) (lf 548875)) (node (lf 102815948431499) (lf 6641512492847125954576) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 122609505796132) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 9445669795834234535956) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932939) (lf 3309863) (lf 42333143932939) (lf 42333143932939)) (node (lf 131953073684624) (lf 13825064988) (lf 131953073684624) (lf 131953073684624)) (node (lf 1695823) (lf 1153051261139943532) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1062952873400696870) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114358941237388) (lf 3359063) (lf 114358941237388) (lf 114358941237388)) (node (lf 1499289) (lf 116560312827956) (lf 1499289) (lf 1499289)) (node (lf 1728659) (lf 1098992666072973320) (lf 1728659) (lf 1728659)) (node (lf 16175194349) (lf 7231979464182001549372) (lf 16175194349) (lf 16175194349))) (node (node (lf 12550627467) (lf 3441023) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 1135017065582624840) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007699) (lf 1062926485121990668) (lf 1007699) (lf 1007699)) (lf 8523833403))) (node (node (node (lf 1597587) (lf 17249059056) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 109960827043856) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 846770194004541482) (lf 1663051) (lf 1663051)) (node (lf 134156258156740) (lf 93465468026916) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 112711552868493) (lf 3375413) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213631667) (lf 98966650126366) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 1062927584632881160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 846770195413827626) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83417800140907063963435012) (lf 3195235) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 109963645616186) (lf 105016045559963) (lf 105016045559963)) (node (lf 8117540287063797563540) (lf 6272559594774731063308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 1098981670956892220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 548892) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551833759) (lf 129756532932616) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 8707628892800135020558) (lf 2056395) (lf 2056395)) (lf 70926889492541))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 94568200896536) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 1062972119552196658) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196222757368004680) (lf 1071960072789655588) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 96216999387271) (lf 3211583) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299797) (lf 98967589650476) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750395977) (lf 103358119854088) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 9445669807928862441514) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 3211631) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 139651399532616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023641) (lf 936825693676027916) (lf 2023641) (lf 2023641)) (node (lf 139104664461525) (lf 9445669822222513602628) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 13422362659) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 116007872823308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353237) (lf 846758097832935444) (lf 16980353237) (lf 16980353237)) (lf 141304224653533))) (node (node (node (lf 1138699) (lf 3490077) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 783713199668314140) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 1153037515701092412) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 130849266532388) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574514024582) (lf 3391821) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638307680295) (lf 100067235512366) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595473) (lf 1098976173398310920) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 9445579740334361378866) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573011789929414664) (lf 3424633) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 95509714816837451367415836) (lf 14228062292) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 5973385241) (lf 9445534683447366664204) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 1099008059235991656) (lf 17114783975) (lf 17114783975))) (node (node (lf 10847144912193109418018) (lf 16107044931) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6912811079) (lf 950373880517230612) (lf 6912811079) (lf 6912811079)) (node (lf 942187) (lf 7674647256766074994708) (lf 942187) (lf 942187)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1138821) (lf 70927023841377) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 9663905808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 129757338239012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 9003074038853966594068) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932933) (lf 3244331) (lf 42333143932933) (lf 42333143932933)) (node (lf 32439284424723) (lf 983068) (lf 32439284424723) (lf 32439284424723)) (node (lf 100948774286038799349235726) (lf 76968229961736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 114356189265958) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638710399027) (lf 138550545711156) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632900) (lf 1071986461069115400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952557) (lf 7674728343549600366652) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946329101) (lf 711647910458277904) (lf 1946329101) (lf 1946329101)) (node (lf 69823216672799) (lf 116007872069640) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827037) (lf 9445795892225754628108) (lf 1827037) (lf 1827037)) (lf 16980599027))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 9664462864) (lf 11611234445) (lf 11611234445)) (node (lf 99740291179273090748661770) (lf 950367284923760682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 1153014971685486628) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 3522869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092016033906830) (lf 1062930883167813640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 9445579735936314867754) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235091) (lf 3178857) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001394393267) (lf 12483035194) (lf 138001394393267) (lf 138001394393267)) (node (lf 729171) (lf 765688905285795852) (lf 729171) (lf 729171)) (node (lf 64329148440629) (lf 9445804925813288452156) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 999903581552427150) (lf 10940039198) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1144019321196232862) (lf 116007872266252) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1810525) (lf 7674692289463813898254) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700))) (node (node (node (lf 2617368583) (lf 3293455) (lf 2617368583) (lf 2617368583)) (node (lf 34637770711055) (lf 100065759117336) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1004410481660166204) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1062953972912341028) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198713999) (lf 3178821) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950764670996) (lf 109962706092076) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 53331750395921) (lf 882798990016725000) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485263) (lf 8781713122063677227050) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893331) (lf 3375473) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 131955086458956) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 7674611223571009454092) (lf 1728663) (lf 1728663)) (node (lf 1135041812513980596) (lf 8781713136357328388164) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1400995) (lf 13691543628) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1098994316951322636) (lf 125908377215173) (lf 125908377215173)) (node (lf 778319) (lf 1098959680723779604) (lf 778319) (lf 778319)) (lf 139104664527037))) (node (node (node (lf 2885804043) (lf 3473695) (lf 2885804043) (lf 2885804043)) (node (lf 131404458745999) (lf 86869471903772) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301325) (lf 950373883738456132) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722712141) (lf 1153051255569743908) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44531361898509) (lf 3408207) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503578662) (lf 113261375242286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132505178546321) (lf 103361072824328) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913489) (lf 7674728338052042227762) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 983136) (lf 139100906021037) (lf 139100906021037)) (node (lf 8120901705) (lf 846753702739410956) (lf 8120901705) (lf 8120901705)) (node (lf 70926621122665) (lf 9445804952201567518828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1400875) (lf 1597560) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1098994317488193556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 7010609506107596963860) (lf 1892581) (lf 1892581)) (lf 141304358985919)))) (node (node (node (node (lf 1138823) (lf 70926889590897) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 1134986279256293392) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614661) (lf 140752454680612) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 103358119854116) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3506477) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031319406406334308386) (lf 927851479636181020) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967755) (lf 855760899175186440) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 6936777505910978658346) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 112162400469046) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704738771141) (lf 1153055653616320520) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 9002893916859104002108) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663780156267462668) (lf 13087408144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911309487) (lf 116011093688328) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810587) (lf 846754799298052110) (lf 1810587) (lf 1810587)) (lf 17114816747))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 139647641436176) (lf 12684992653) (lf 12684992653)) (node (lf 15772278987) (lf 1062965521945559082) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642343) (lf 1062947375842476068) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3506487) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 131951999451166) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434573) (lf 103358119837704) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291503) (lf 9445588743135569625130) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283269) (lf 3309929) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 139650460008506) (lf 105015911276699) (lf 105015911276699)) (node (lf 680007) (lf 882782497342259212) (lf 680007) (lf 680007)) (node (lf 66528306044981) (lf 8707800055974254477374) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6509813789) (lf 13087653934) (lf 6509813789) (lf 6509813789)) (node (lf 614467) (lf 950357387305697292) (lf 614467) (lf 614467)) (node (lf 6510321693) (lf 9445579720543152078862) (lf 6510321693) (lf 6510321693)) (lf 141304224768245))) (node (node (node (lf 108861718642823) (lf 3277077) (lf 108861718642823) (lf 108861718642823)) (node (lf 11142112669538808283150) (lf 113259898847256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 116011094048828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 1062957271447273508) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96217938911367) (lf 3342661) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460787) (lf 11543511084) (lf 134702859460787) (lf 134702859460787)) (node (lf 62127843385361) (lf 1098971775351734280) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773255855) (lf 9445831937515448074282) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 33539064438813) (lf 116562057658446) (lf 33539064438813) (lf 33539064438813)) (node (lf 2023623) (lf 9002776796880513089548) (lf 2023623) (lf 2023623)) (node (lf 1135041811574325428) (lf 9445831951809099235396) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10773132750418740527108) (lf 14228414548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 122605076250638) (lf 125907840311429) (lf 125907840311429)) (node (lf 2089183) (lf 6936741465019331723284) (lf 2089183) (lf 2089183)) (lf 9445872513900345131196))) (node (node (node (lf 11476770955) (lf 3227941) (lf 11476770955) (lf 11476770955)) (node (lf 16174669997) (lf 918829986595848220) (lf 16174669997) (lf 16174669997)) (node (lf 130305886822541) (lf 114356189290576) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 846770192460890150) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140957193) (lf 3244369) (lf 1140957193) (lf 1140957193)) (node (lf 12282388631) (lf 11677925422) (lf 12282388631) (lf 12282388631)) (node (lf 1080978823360086160) (lf 1153024867290284040) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 70926084186193) (lf 9445669812326908952626) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3959660571) (lf 3391869) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198964) (lf 138554572243056) (lf 138551150198964) (lf 138551150198964)) (node (lf 14564368537) (lf 9445579719443640451084) (lf 14564368537) (lf 14564368537)) (lf 13872496543863466164312)) (node (node (lf 58827831894059) (lf 17047249022) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503843527) (lf 122606955348004) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 9002857866071852417044) (lf 1876131) (lf 1876131)) (lf 140204578889919))))) (node (node (node (node (node (lf 155653) (lf 9445881521099733975230) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 8053850179) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453701) (lf 122608297689124) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 936830093333495828) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3211559) (lf 11476885643) (lf 11476885643)) (node (lf 1974445) (lf 12482723868) (lf 1974445) (lf 1974445)) (node (lf 8707854109071898132620) (lf 129757338239080) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630434348) (lf 882808885621522470) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 114908697059469) (lf 3473749) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974220161174) (lf 109963242962996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1745107) (lf 114356189265928) (lf 1745107) (lf 1745107)) (node (lf 13577380161132188991568) (lf 9445795913116475555890) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10671579275) (lf 3359103) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 7600977402648716738632) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 8707800028486463782924) (lf 1007709) (lf 1007709)) (lf 8389615675))) (node (node (node (lf 1335435) (lf 141304291885296) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 98965710602256) (lf 59926403964941) (lf 59926403964941)) (node (lf 118760746303684) (lf 14160822310) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443613413) (lf 846770192460890148) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3162419) (lf 112711552835723) (lf 112711552835723)) (node (lf 133602945179827) (lf 116556286296092) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 1152998479010824200) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 7010609518202224869418) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 12214796342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134705007206549) (lf 8781289767206029213708) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 9445669817824467091516) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572064459407374) (lf 13087473688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866527) (lf 114355585286152) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728715) (lf 1152999578522648590) (lf 1728715) (lf 1728715)) (lf 2072701))) (node (node (node (lf 13221601413) (lf 3326217) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 10200776728) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 1153044111562899498) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820872) (lf 936852081955274788) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 87420906365067) (lf 3522875) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412501) (lf 6641611587432091074604) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192783) (lf 130849265975304) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 8707800044979138199594) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 3309933) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001260109995) (lf 131954818023496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 1098955282677268492) (lf 1777875) (lf 1777875)) (node (lf 112434676543674628493180980) (lf 9445831948510564352062) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6509797401) (lf 13087719478) (lf 6509797401) (lf 6509797401)) (node (lf 46734412161093) (lf 950367282910494732) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 8781713106670514438158) (lf 6241755165) (lf 6241755165)) (lf 141304224719085))) (node (node (node (lf 9740205143286557491204) (lf 3391773) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 1098981670956720188) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 1098992666072973348) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842263877932630150) (lf 3244363) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859460757) (lf 98967723868206) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858316945) (lf 97863514603528) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762097385646) (lf 8707709977384637136946) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 68723570810909) (lf 139651802185806) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510288981) (lf 801717706465624076) (lf 6510288981) (lf 6510288981)) (node (lf 8523800631) (lf 9445795929609149972560) (lf 8523800631) (lf 8523800631))) (node (node (lf 30239724199943) (lf 1597536) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 950352989795991572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 9445498659048394145812) (lf 843877) (lf 843877)) (lf 2089087)))) (node (node (node (node (lf 548883) (lf 2105473) (lf 548883) (lf 548883)) (node (lf 129205167055019) (lf 83572547584016) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259970569) (lf 14160822308) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 1062930883168501780) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3326247) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 14227767324) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 1153051261945249900) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057873101) (lf 1071960072789655590) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 1482905) (lf 12080382004) (lf 1482905) (lf 1482905)) (node (lf 1744981) (lf 1153035862406725640) (lf 1744981) (lf 1744981)) (node (lf 17248952559) (lf 8707718990081450033212) (lf 17248952559) (lf 17248952559))) (node (node (lf 837756402512576650) (lf 3473791) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 8855365009061525962828) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 1152998479011577868) (lf 1007691) (lf 1007691)) (lf 8255332411))) (node (node (node (lf 7158066364012550996100) (lf 17249042672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 112159850332176) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 950362886877184042) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1062942977795899428) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3391797) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213598867) (lf 100066161770526) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191291231262545068174) (lf 1152999578522468360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007367613317292) (lf 8707709972986590625834) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980840614172431630340) (lf 3228003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001528627387) (lf 112162668904506) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003002018649834406036) (lf 6936642381429482881036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1153024867290644540) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 1597468) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551768223) (lf 129757338238984) (lf 140200551768223) (lf 140200551768223)) (node (lf 1663131) (lf 6936777490517815869454) (lf 1663131) (lf 1663131)) (lf 68727329366077))) (node (node (node (lf 1006706695) (lf 3293453) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743823) (lf 95667712540696) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162629) (lf 1153037515030003762) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044872) (lf 1098981670956531748) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 113809185431687) (lf 3244351) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 114354578309128) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 1062942977796407338) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691175955) (lf 3244399) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 113263388508236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777815) (lf 6567806579146423091212) (lf 1777815) (lf 1777815)) (node (lf 139104664461493) (lf 1062957271447568452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 13423108168) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 1062965519932293132) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 855765297221894164) (lf 16980353229) (lf 16980353229)) (lf 141304224653501))) (node (node (node (lf 1006739467) (lf 3522845) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 10603446300) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 1153024867290570812) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 140746079141924) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 102266258800686) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579145) (lf 1153019369732063240) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202605) (lf 7674701316454277955634) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893333) (lf 3449251) (lf 10268893333) (lf 10268893333)) (node (lf 11658900734476825231388) (lf 138552693194836) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510288969) (lf 7010609501709550452748) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 1153051255569743976) (lf 17114783927) (lf 17114783927))) (node (node (lf 10847144907794593103878) (lf 16107724912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528711) (lf 116008409694228) (lf 4899528711) (lf 4899528711)) (node (lf 876611) (lf 8707664924895688933396) (lf 876611) (lf 876611)) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1204357) (lf 70927023808625) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 927820693310242832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 130856849883172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 9445795896623801139220) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3260715) (lf 42334217805837) (lf 42334217805837)) (node (lf 63225878470707) (lf 16912449564) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465358) (lf 765688905285599240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 1062963868517138470) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399019) (lf 139650057355316) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762089264516544363790356) (lf 1099008059235991560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177937) (lf 882808888037507132) (lf 16175177937) (lf 16175177937))) (node (node (lf 4093878293) (lf 9663963152) (lf 4093878293) (lf 4093878293)) (node (lf 69823216607263) (lf 14160265224) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810643) (lf 9445804899425009385484) (lf 1810643) (lf 1810643)) (lf 16980599019))) (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 131951059927056) (lf 15906218155) (lf 15906218155)) (node (lf 13893214411) (lf 950373881993625642) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 846774590507466788) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401546) (lf 3359031) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929061900174174208146) (lf 113260301500446) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1712209) (lf 1153002877057400840) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 7674701312056231444522) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190661) (lf 3211625) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916399583387) (lf 131953878499386) (lf 103916399583387) (lf 103916399583387)) (node (lf 729159) (lf 801717702841630732) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 9445831947411052724284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019320927797406) (lf 122604942032908) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321749) (lf 846754802251038734) (lf 6510321749) (lf 6510321749)) (lf 114852675792889672121417788))) (node (node (node (lf 2617434119) (lf 3424531) (lf 2617434119) (lf 2617434119)) (node (lf 61027123585063) (lf 102264782405656) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 936852082156765244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1153025966801928228) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911371) (lf 3195205) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058227) (lf 112161729380396) (lf 12685058227) (lf 12685058227)) (node (lf 62127843418129) (lf 936842186350477320) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 9003074050948594499626) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 3408241) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504365) (lf 13691191372) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827015) (lf 765688909446594572) (lf 1827015) (lf 1827015)) (node (lf 1135041812513849524) (lf 9003074065242245660740) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1466531) (lf 13691805772) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1153037512479866892) (lf 117111478853765) (lf 117111478853765)) (node (lf 1040479) (lf 1153002877057531924) (lf 1040479) (lf 1040479)) (lf 139104664395965))) (node (node (node (lf 5033517067) (lf 3490079) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 11543085084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 1004417079266902084) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722662989) (lf 1153052355081388068) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1140973577) (lf 3440975) (lf 1140973577) (lf 1140973577)) (node (lf 11437512784544503578646) (lf 116559910174766) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1080978823360118984) (lf 1062952873400696840) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202577) (lf 8707746006181656166450) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2080612379) (lf 3187075) (lf 2080612379) (lf 2080612379)) (node (lf 139100905971885) (lf 16912449632) (lf 139100905971885) (lf 139100905971885)) (node (lf 5973286937) (lf 8707709956493916209164) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 9445831973799331790956) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 32438747504683) (lf 16912769148) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 1153037513016737812) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 7674692292762348781588) (lf 1925349) (lf 1925349)) (lf 141304358953199)))) (node (node (node (node (lf 1204359) (lf 70926889590881) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1143993478645252112) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 116009885581350) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 114354578309156) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136196747268) (lf 3359023) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 92487031301390908245950482) (lf 954873077803057180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858300559) (lf 882782497342062600) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590605) (lf 7674647268860702900266) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013756563) (lf 3375457) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 113261912113206) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311307415701) (lf 639588115316588556) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679219) (lf 9445615774628938547260) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302559) (lf 79171280199696) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 122608163454984) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827027) (lf 936826793187639310) (lf 1827027) (lf 1827027)) (lf 17114816699))) (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 15906349229) (lf 7527172381168909221904) (lf 15906349229) (lf 15906349229)) (node (lf 13893197963) (lf 1062972119015325738) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755017) (lf 1098976173398310948) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 43433863553039) (lf 3359035) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834773) (lf 10604183582) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523155985) (lf 107756703219720) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438094895) (lf 7674728333653995716650) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 810731505810817156) (lf 3342697) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001528610995) (lf 112163608428616) (lf 138001528610995) (lf 138001528610995)) (node (lf 974919) (lf 936825693676011532) (lf 974919) (lf 974919)) (node (lf 66528305913909) (lf 8781587032269226901566) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080579601) (lf 12080930868) (lf 2080579601) (lf 2080579601)) (node (lf 1614019) (lf 846753701330124812) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 7674728318260832927758) (lf 6241820749) (lf 6241820749)) (lf 141304224768237))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 116558433779736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 122608163815484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1153029265336860708) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 3293511) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573461) (lf 131952938975276) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192721) (lf 1153014971685486600) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 7010609522600271380530) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159251) (lf 3506545) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 13825212494) (lf 68723570860077) (lf 68723570860077)) (node (lf 1630359) (lf 9445498654650347634700) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 1062963868517335120) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927599370608674) (lf 14228676692) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172896167502018) (lf 950352989393338382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 7674611227969055965204) (lf 1826975) (lf 1826975)) (lf 9445872513900345000124))) (node (node (node (lf 13624254603) (lf 3260709) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 927837185984806940) (lf 1433745) (lf 1433745)) (node (lf 130306960629901) (lf 116012436226128) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 1098971775351734310) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 3293521) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388723) (lf 138550143057966) (lf 16577388723) (lf 16577388723)) (node (lf 1080978823225868432) (lf 936853181466918920) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 70926084153425) (lf 1062947375842918450) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3959676955) (lf 3416479) (lf 3959676955) (lf 3959676955)) (node (lf 138551150198956) (lf 139654083887216) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564270233) (lf 7674701295563557027852) (lf 14564270233) (lf 14564270233)) (lf 13872528070710259417176)) (node (node (lf 90067113590792198824411146) (lf 954873085252239432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165191) (lf 116010422517796) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 9445579723841686962196) (lf 1925351) (lf 1925351)) (lf 140204578824383))))) (node (node (node (node (node (lf 548869) (lf 9445881521099197104318) (lf 548869) (lf 548869)) (node (lf 102816082665643) (lf 1144052856904466556) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 116011630624804) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 8707800032884510294036) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3227943) (lf 13624500363) (lf 13624500363)) (node (lf 16174653585) (lf 13422362652) (lf 16174653585) (lf 16174653585)) (node (lf 8707854107422429315212) (lf 1099008065611399276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824868412175078228012) (lf 936852081955274790) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14026940559) (lf 3490133) (lf 14026940559) (lf 14026940559)) (node (lf 1499317) (lf 112162266251316) (lf 1499317) (lf 1499317)) (node (lf 1728707) (lf 1062963868517138440) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 9445804920315730313266) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550660251) (lf 3383707) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 8855355999663247949896) (lf 69823216705591) (lf 69823216705591)) (node (lf 778315) (lf 8781587004781436207116) (lf 778315) (lf 778315)) (lf 8523833459))) (node (node (node (lf 1597579) (lf 17249059068) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 100065222246416) (lf 33538124849165) (lf 33538124849165)) (node (lf 118761216090310) (lf 129756532932646) (lf 118761216090310) (lf 118761216090310)) (node (lf 15906676933) (lf 855777391849848868) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3195187) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816485367955) (lf 94568603549726) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717199) (lf 846754799297871880) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 7231970447087142141994) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559987) (lf 138550679928886) (lf 105016045559987) (lf 105016045559987)) (node (lf 134704470204565) (lf 9445372553860781031436) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1062952873401057340) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421577519247) (lf 286748) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015642808479) (lf 122609505796104) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056403) (lf 846754799298068494) (lf 2056403) (lf 2056403)) (lf 70926889558125))) (node (node (node (lf 13221666949) (lf 3178765) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743847) (lf 900803493189877784) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388921869) (lf 950362887414054962) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044900) (lf 103361072824356) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 113809185431691) (lf 3244349) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538661720085) (lf 95669054717996) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412305) (lf 134148203511816) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192090831) (lf 8781587021274110623786) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087250813060) (lf 3342701) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7010609527555859234970) (lf 13422755912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827033) (lf 1152998479011020812) (lf 1827033) (lf 1827033)) (node (lf 139104664576213) (lf 8707800059272789360708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6509797393) (lf 12483584058) (lf 6509797393) (lf 6509797393)) (node (lf 97926681079912863791333380) (lf 950373879980359692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369885) (lf 765693303332306964) (lf 8389369885) (lf 8389369885)) (lf 141304224719069))) (node (node (node (lf 9740205143287027277830) (lf 3440925) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226767) (lf 139648178307096) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 1098981670956818492) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1153035862406725668) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842271574581174410) (lf 3293515) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1098981675319574676) (lf 7822230230848925761582) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 132505178595529) (lf 1062947375842476040) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372022478413690945710) (lf 8781496953679609561138) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 14227865684) (lf 68723570745373) (lf 68723570745373)) (node (lf 5973385289) (lf 8707664920497642422284) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 9445804936808404729936) (lf 17114783987) (lf 17114783987))) (node (node (lf 56628540203047) (lf 16107044899) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 950357387842568212) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 6936777493816350752788) (lf 876645) (lf 876645)) (lf 70927023726655)))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841401) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 774698303697944592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874249) (lf 14966128676) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 1098959680724336660) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3162411) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 786460) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806735) (lf 1153055659186454644) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 1153024867290284070) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422724115) (lf 3424599) (lf 3422724115) (lf 3422724115)) (node (lf 12215287960) (lf 131953475846196) (lf 12215287960) (lf 12215287960)) (node (lf 64327672045589) (lf 129749620686856) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194321) (lf 8781505966376422457404) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093878299) (lf 3506559) (lf 4093878299) (lf 4093878299)) (node (lf 34638307647519) (lf 1144026463994839116) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007643) (lf 8781713105571002810380) (lf 1007643) (lf 1007643)) (lf 8255266875))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059404) (lf 113259361976336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7181279307) (lf 1004406082405629994) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 1071950177184858148) (lf 7047274567) (lf 7047274567))) (node (node (lf 774698310208405636) (lf 3424565) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6863008549520194945170) (lf 102265185058846) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297806) (lf 765693303332175880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 8781496949281563050026) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 3309923) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399648939) (lf 113262180548666) (lf 103916399648939) (lf 103916399648939)) (node (lf 9002984002601856041108) (lf 8707529812508821061644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306159701) (lf 8781713131959281877052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 999903581552459926) (lf 109962102112284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 860289795624386718) (lf 950340894631034892) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2056347) (lf 7010609502809062080526) (lf 2056347) (lf 2056347)) (lf 114852675792889672658419804))) (node (node (node (lf 2617319431) (lf 3326221) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585067) (lf 98966247473176) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388872717) (lf 1153044112099770418) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860028488) (lf 1153024867290284068) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 96217938927759) (lf 3350935) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363464594523139899412) (lf 100067101294636) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 44535388905489) (lf 801734195516096520) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 1098971775352242218) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691241495) (lf 3285391) (lf 3691241495) (lf 3691241495)) (node (lf 9224218816401005428890) (lf 116561923440716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728711) (lf 6936741460621285212172) (lf 1728711) (lf 1728711)) (node (lf 139104664330421) (lf 1098986069003403332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 13422362691) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 1062972117002059788) (lf 125907840344261) (lf 125907840344261)) (node (lf 138553297895628) (lf 936830091722522644) (lf 138553297895628) (lf 138553297895628)) (lf 141304224522429))) (node (node (node (lf 1812045835) (lf 3359007) (lf 1812045835) (lf 1812045835)) (node (lf 131404458746027) (lf 900806791724777500) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912724033677) (lf 1153044112770859068) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1071986461069115428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3490125) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 109962840309806) (lf 65424633258023) (lf 65424633258023)) (node (lf 114912724066449) (lf 882808885621522440) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946257) (lf 855781792715096114) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563877013) (lf 3473785) (lf 14563877013) (lf 14563877013)) (node (lf 103916399665325) (lf 139652204838996) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120967257) (lf 7231970430594467725324) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 1153052355081388136) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144912192639614982) (lf 983075) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912860231) (lf 1062965520469164052) (lf 6912860231) (lf 6912860231)) (node (lf 942147) (lf 9002812830075578630164) (lf 942147) (lf 942147)) (lf 115457138711701987074490430)))) (node (node (node (node (lf 1335429) (lf 70927023808609) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 79171279880208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877768) (lf 134154579509284) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 9445804903823055896596) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 3326251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 63225610002451) (lf 17046683676) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644900102929432590) (lf 801717702841434120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 1153035862406725670) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232307) (lf 102266795671606) (lf 67624059232307) (lf 67624059232307)) (node (lf 102762974726248130400632852) (lf 1153051255569743880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952529) (lf 8707746011679214305340) (lf 17248952529) (lf 17248952529))) (node (node (lf 4093878285) (lf 10939924496) (lf 4093878285) (lf 4093878285)) (node (lf 11732412989545260630046) (lf 14965571592) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810635) (lf 9445831921022773657612) (lf 1810635) (lf 1810635)) (lf 16980598971))) (node (node (node (lf 1409392645) (lf 3326211) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884139) (lf 9664659472) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 1004417077522071594) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 855781789896425508) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3408183) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929061901273685835922) (lf 116558836432926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 93461307228168) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 8707718980185845383210) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235077) (lf 3228009) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001394393259) (lf 12483231802) (lf 138001394393259) (lf 138001394393259)) (node (lf 974937) (lf 846753699786424332) (lf 974937) (lf 974937)) (node (lf 68727597867061) (lf 7674728344649111994430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080612377) (lf 900809546275553310) (lf 2080612377) (lf 2080612377)) (node (lf 565315) (lf 950352989259120652) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 8707709957593427836942) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276))) (node (node (node (lf 10134610055) (lf 3522835) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 109961363914776) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 950373883201585212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 936856480001851428) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 3227973) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170901) (lf 113261241024556) (lf 12148170901) (lf 12148170901)) (node (lf 62128917192777) (lf 93465468026888) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 9445795908718429044778) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893319) (lf 3441009) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 138552156323916) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023647) (lf 8707628891700623392780) (lf 2023647) (lf 2023647)) (node (lf 1103514964915290292) (lf 9445795923012080205892) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078338053) (lf 13825761358) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 1153044109549633548) (lf 125908377247941) (lf 125908377247941)) (node (lf 778271) (lf 765693303332323348) (lf 778271) (lf 778271)) (lf 139104127525053))) (node (node (node (lf 9597722763) (lf 3178789) (lf 9597722763) (lf 9597722763)) (node (lf 1433773) (lf 954857684640038940) (lf 1433773) (lf 1433773)) (node (lf 130306960629957) (lf 116011630919748) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1153055653616320548) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898505) (lf 3457359) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503480342) (lf 11677728814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 941365585509941392) (lf 1071960072789655560) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 70926084186217) (lf 8707800049377184710706) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946378259) (lf 3219847) (lf 1946378259) (lf 1946378259)) (node (lf 103916332548268) (lf 17046683744) (lf 103916332548268) (lf 103916332548268)) (node (lf 8120901657) (lf 8781496932788888633356) (lf 8120901657) (lf 8120901657)) (node (lf 13872528070710259515496) (lf 9445831974898843418734) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 58827831877675) (lf 16913031292) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503794375) (lf 1153044110086504468) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 846758100785922068) (lf 1990885) (lf 1990885)) (lf 141304358953151)))) (node (node (node (node (lf 1335431) (lf 70926889525345) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 86871082516496) (lf 59926403964965) (lf 59926403964965)) (node (lf 972891882211819716) (lf 116011093688358) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7852564549) (lf 129749620146212) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098436) (lf 3408175) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 92487031319405306755432466) (lf 1080973869248479260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967751) (lf 936825693675814920) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590573) (lf 801734199140040746) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 116560447045686) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704738771093) (lf 6272532573176966791180) (lf 134704738771093) (lf 134704738771093)) (node (lf 111830139851395719213236274) (lf 936852083566051388) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080595983) (lf 10200834072) (lf 2080595983) (lf 2080595983)) (node (lf 140200551866551) (lf 116011630624776) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827019) (lf 78072305188878) (lf 1827019) (lf 1827019)) (lf 16846315707))) (node (node (node (lf 4630683653) (lf 3211529) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 8855355968876922372112) (lf 15906218125) (lf 15906218125)) (node (lf 8634004080183119200394) (lf 1071972721200316458) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642341) (lf 1153019369732063268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863667727) (lf 3391803) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299827) (lf 138549069316126) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412361) (lf 114354578292744) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834702) (lf 882798992432857130) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954846693886673028) (lf 3391851) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 113263120072776) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 76972793561100) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 9002947961154144174142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509813785) (lf 13087703092) (lf 6509813785) (lf 6509813785)) (node (lf 1630403) (lf 950362884863918092) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 936826794798612494) (lf 8389369941) (lf 8389369941)) (lf 141304224768189))) (node (node (node (lf 9739988966106397196292) (lf 3424537) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 10201333784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 1062965523153518652) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 114356189265956) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198697607) (lf 3408201) (lf 113811198697607) (lf 113811198697607)) (node (lf 12685058197) (lf 11543707692) (lf 12685058197) (lf 12685058197)) (node (lf 101553901283135817486237712) (lf 846774590507466760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762366017710) (lf 7231970451485188653106) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546503) (lf 3359091) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860061) (lf 131955220676686) (lf 68723570860061) (lf 68723570860061)) (node (lf 2023575) (lf 6936777489418304241676) (lf 2023575) (lf 2023575)) (node (lf 8121147507) (lf 1153035862406922320) (lf 8121147507) (lf 8121147507))) (node (node (lf 10773348923200854310916) (lf 786467) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1062972117136277518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510288977) (lf 765693307493105684) (lf 6510288977) (lf 6510288977)) (lf 9445872513899808129212))) (node (node (node (lf 10403045515) (lf 3309861) (lf 10403045515) (lf 10403045515)) (node (lf 1974447) (lf 12080021532) (lf 1974447) (lf 1974447)) (node (lf 8707854109071898132676) (lf 1062965524495695952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 846774590507466790) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5435957261) (lf 3375445) (lf 5435957261) (lf 5435957261)) (node (lf 12819292311) (lf 139649654702126) (lf 12819292311) (lf 12819292311)) (node (lf 696403) (lf 936856480001851400) (lf 696403) (lf 696403)) (node (lf 111225898279995991999184976) (lf 1098976173398753330) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3959644179) (lf 3441021) (lf 3959644179) (lf 3959644179)) (node (lf 138551150149804) (lf 16912449656) (lf 138551150149804) (lf 138551150149804)) (node (lf 119311240331416) (lf 8707718963693170966540) (lf 119311240331416) (lf 119311240331416)) (lf 13872528070710125199448)) (node (node (lf 90068884532267570048622626) (lf 1135017070347386952) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503777927) (lf 116011093688356) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 9445588731040941719572) (lf 1990887) (lf 1990887)) (lf 140204310388927))))))
set_option maxRecDepth 524288 in
private def p36719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412410786ad0cd2403e1318d091952400e319874380a607c21b6c247062a07fc0fe85e9001207c2151ccbf0396188415c803d03c621f44a7885b03aa043408e82a306360654097431b805600540118ba3174e14342888cff06da33540ca831a86db08cc8248fcb0bea19ac1f284790b610c6e2888cff197e072c310803d03c621ec4b288c712860c6c3138d051a0e1eb47ca836b206e1bdc18a8d091a1a33f413490028637144467f850d0056005465f862107ca403c2208d070f5a0c6632a86868017002c64f42a588820f92005c2d719620b54678819900aa32fc0e582d91a16188415c803d03c621f44a7885b10f62594425887912ee24d443b8975125207541838d05199a0adc318801500560434097850d0a2233fc15285f50ca20f941f1844108060274325800b0e5e17c2152c51119fe14343188199197e072c310803d03c621ec4b2884b10ee25d4441904d013a11041f286271a0e1eb41b64055997e072c16c8d0b0c420ae416b8cb1007a078c43d89651096250c16a8cf103aa17dc302860b0e361ca43a18d050ee6343481f904b1a0e01543d286a30d4a110411a823f208901560ea82b905ae32c416a8cf105b2342c2fb86050c161c6c3948d05199a1d0c3b98d0d2096341c65f81cb0c4200f40f1887b12ca250c81f8631054a21f44a78963118e212c43b8975111e220c14687452072327c0cc836b209a027422086a7046a09dc66a831b062a0c6467e80550762092c3fc8d08a09b32fc0e5806b001201c40f68cd5048a085a81cc5112071412e65f81cb0c4200f40f1887b12ca250c43e894f12c62e8c5d387ad0e8a14342888cff06da327c02283e5088211e43438f7f0caa3354824c23304290db665f81cb007a078c43d8965118e06641b650378dd640da81fccbf0c421ba43868713207d411e1fc802c8e871c6c30285f7197e072c310803d03c621f44a7896310f6259442587410e861e943d487ad0a2234346838cff0e261a8c352844108f608d4822cc9f19aa0664821c071013941063d48d0ca07f342468387ad206d3df632b8f7ca0170b5465f86211a161c9465f860f0c3a341c3e98752974b149c3ab4ba18c4a32fc0178041007a00e467f8cb1193e0ef4293900a8a1f072c31082c903b9015665f81cb007a076c43e894f12c618845d28ba1207e08042f485eb0cb207ac0f687410e8a01543b1850f05ea164445b897d122d40fe65f81cb001240f60f6903b8c62341281cccff008a403a81bc6530d0140d6447888303fe07f42f4800903d940b667f902ba00a0f92418c071197e33f40e58831040207f432a83152056341a418c877197e00e40e581db199a2244418888510ee32fc01c8cfd205a341c819c61d1a7540b615c8cbf039640b468586251a7617940f582e905d6338c0ea87251ef61d4c15883731f8540c62bc8560a05b40b465f502f808e149c0a2502d859240ae11e8cf0a053011c7d6493792ca24da813c65d0d4940960c581890059408e0e78883111e07b40048200909325dc4245021912620cc7e2501f8cae34224e0cc9f1a0e0ef467f848308a6270280ec82f001d406e3928d0aa03304ac80bc167061d06ae0d580e2a02b19ac2d8501392ca250a808c7d70f863dfa807c50d0a2233fc806c3bd201711ec1f25009876e187c28883caa00f15e4296500588ee11942d848a592ea2292801c7f907611f8e2d584848fb71f6c2cc87e2a00301642b04fff877a0f927fec94f12c520e641c89469ff725d44414ff99fc2080a419c833110d3fde2f8883912613fd61df8059095218dc2004fc99f9233527f9c65503fd3fc632f86610b613fbe3d287529fdb008c10582b49fd722144bb88909fd3043c14c4fe780e2081432886570caa3424683870b1fcb1f4c35246ad848e3354122825504a61ab27f1c7f910553f864ba888e9fbf2214244c977114d120e244859709053f7600e83f902863f6e2be8426909b246c4264fd990963f5e4b288d69fab1c9415a4fd384c2083a7e8c9431f9f259443d4fcd8c3a00f40f14fcb8cda021c10a4fc9865e33c27e3c833125a17c2356cca91a12020433482128d531aa42fa86ac9f8b073c029824903d921be4c3886e81d3189c3ec40e781ce006c0744fc3997e33c41638cb09f83013c31881ec9a070edc02083cb078e340c20485111961340e68584091a053efe04385b09f7b25bc471c95b11c53eee2ec8fa09f7301ec11980ae9f6f19a43704fb58cd6084a7d9c7a10f3e18327d8cf91036a3ebe0c2802c885318c40f74423885215242114fad877a149c31483e48ccf1fdc41546658cce19942d84fab923e193e4be89008c9b193c2f2864c90cf240c4b688669f5325f448f4fa7885a115a47cc43d09651fee2ed85610ff616c241dc83b11f13e962ec83f5086a13842564fa38f2e081c1b9834c9f430fd42584f9f8f3a201a7cec7970fc13e6e21a847e8dcb19a410b46e38dca17f43714f998eda0eca7cbc17b06ae0c8a1a4c66d0b610d1e1a485af068d3e5632a86809f2718b432b86c29f23056c0c181b49f1f1a3c34e860c9f1b1a4434f860c9f17061c0d74f89851e0bd27c3c55b0a9610927c2c3b709ae13441e34f838aee1de27c0c6f30dde3c9a7bfc07900fa16c27bec1cf049e0c540ff4f7b82320aca69dc1cb03bd327669d80390066327269dcd3b006232f27bcc0430161) (ReplayFast.packedGroup 6 0x223c46c8f7d1a121c2c507823f193e29dc15281fc941f32fc68586210d4a1aa4313844119fe340c682431b8056002c18881d5197e072c5d18ba70636110480282ad19fe327c311804114ee2b9c564819719e20b541978327047a0acc1bf8cd50bfe181439387d70f9a1a5c2d88805141e10d407686dd0136342442386571ff1407e48d88d895cf32fc10e82271f912b2665f81cb013a41144254a7780d601c40368cd5195208d4331880384c6084a18dc02b00160c4465f81cb0636086411e8235047e33c41a68cd5193e00e403888031592407c10186510cae34246828a7710f625944638ae7203640b60cb836aa037075465f82b90592406c1594ae78f4a1a8c2f986250dbe342c3fc9040959332fc01c889312ca21ec4964803846a335411f8c9f00e232fc01c8219209d0c6e00581d5197e2e8c5d3831b065e0ce43318cf119fa200c109807b0102021c64f8ca90b62089c01c8ae70e261c2c6868d091f3e09643f38ac895cf33c40058311197e1aa449687a50fa221ec68589650592231c1b448038cc600ac0ea8cbf039609141328263199a3424654863300a609fc35385f70c1e189c1598cff057201040f081ed0a1f3fec43b431b8056002c0ea8cbf1746335418d80130a1e086c10e8cf1193e0b54193804500860acc67e8cff196217dc3028725054a1aac3538d0b0fae0b3428880b50a620a04573450f863600bc66a800b062232fc0e5850f19e20d344018ccd125a21dc43d897512ca223c425901f051603b481a82491952040c64f8071032e025a80fccbf03960914134901f03fd24b653b8d04900732fc0e5870b1a0a342453b865710ee25d444781ff04963332287c02b0016075416a8327056633f42fb86050e4e0a9435586a70f9a1c2c68688031a121f9c13f8ac886373354015800b03aa32fc5d18ba70636143c16a8327056633f42fb86050e4e0a9435586a70fae1f34808870b0b6234344018c9f1a12020c3f3821d04ea2b22287c31b00d63354005831103aa32fc0e58cf10436143c354870b1a0a342430b86570c5a080c449896510f624b453b8007007a17c4658871b05ae3dea53bccbf10b3185c69d450f8016335465f8cf104360c6c1888859193e414465f831b19e2335410d800b069a21642874a0f997e072c14582451a0a07f430b90488a1f327c66a8cbf19e2086c0cb850f0516099c65480f1141d143e64f8197197e00e40358ba3174e03b408580970106212c2d889650fa221ec2878d0a90b332fc5d18ba71efe1f4468582c914ea2b2c0ca82d719610c6e66a831b016e327a18dccbf10b233c410d800b0622072c01c8071063640b4354431b997e00e442c8cf1043600ac005831103aa2e8c5d387a520a2414c35386050c0e198415985b105ae0b642e58cb11a160c6c0ca8a76a0a700ac005831103aa32fc0e585f70c1e0acc15c82d703c632c443d819512ca231c1b5505180e232fc01c8cf10436413e0e5902d8e16342415386572033412410148598056002c18881d5197e072c16a8327056633f42fb86050d4e1ba4389870b1a0a343468480b70fce18b432b824f193e1b0410e895103fe233c44b402b801632fc5d18ba70046005408e802b04322164678832f0666335410e821f193e11f468348598432002c65f8ba3174e089c10d8229193e3354683834508fb02dc156c46908fa16c2153ccbf025f185c682402b997e0464658803d00160ab4153811d021a00ac00a831103962e8c5d3904f19e23f0c8288d07032a406468586250ea61e943cb836b118e259443d885903c604bc311850d2059406665f803d0396188480c50518232413c7e18cb119e2002c153810d202e32fc0e58fcd10fa253c42d803d032a04aa827ccbf023232c401e800b054e0c440e5900b065e0c9c66a8cfd054a258c1668d0b2072341c7f99049912641164b2887b03bd40e611e902b8fa60dfa4b1ccbf0396078c43b8975111e3fcc0ff81fd1a0e195c039823d1a1232a41358ac486372e8c5d3850d0a2233fc313902a854b091c666400b83aa32fc0e5800b2072412415882af0bee182c38d8725002a04646858cb10c4200f416681e310f621f44b2894f1286258c18d8cf106ee0dec118823d0f4a335468387450caa14342888687054a33fa18dccbf0016075482482b10e4a342c157811919620b3481c81cb0c4200f40f1887d129e216c08e810d208a0c3c0cc8167193e0c6c0965049a072002c65f81cb05f233f4666904906ee08ec118823d193e335468382470caa01c44188fe10401412666682f919fa0ba481c800b03aa32fc678904f1a163f54011811919623f0c01e8d05197e072c30b863103c641244ba8876a09f33c417c8cfd2072002c65f82c914fe33c465f82c916062b2c18a8cd50466065c64f504d8232412e021813ca09332fc0e58883111e07ac1b6824504aa33543728d08a08b40e400581d5197e072c15882af0e4a043408c8d0b1962188401e82cd2033078c43e894f10b6406281fc6310c9540e600581d5197e08641518cd5043640e2151c219054640e61bb8cf0854732fc11382290546327a005c1d5197e0b54678800b044e086c1148c9f19aa0a8e683805580f6198c824400b997e0b64685862105ae32c401e82d519e20ae40ea81cb03c621dc4ba8883111e015400582a3056e0ba417c8cfd199a0db466a823300f6)) (q (ReplayFast.packedGroup 6 0x782105c36d19aa3f0c6588cf1062232fc0e5839710ee21ec4ba89651106231c1058d0b06d61ab45628265201d0dae11a82331a0e327c3d6819906d5082e6588311197e072c682863103d607bc356804b046a08cc1058c9f138200b40cc804906d618a47f74397997e32c401e892c86db32fc658803d19e2072c10d836d12ea21dc4964333854a33c40158ccd05f233f41748cbf03960ccc1cb8219046a08fc66a8c9f048e0db44ba8830872f0ccc1528cf1001632fc5d18ba7072e33fc1f28cd504362e9c5d1800b054a0ccc1cb8cff07ca33540ea802b199a0be467e86ad19e20ba41888cbf03960db44ba8877125a32fc0e58003007207f464f889108f625dc465896287cb011c31383bd06860d1433190050d560f947d686a70b961c4c3ee4397854a33c40158ccd05f233f41748cbf0396188c020839719aa086c3d5887712ea0db6441888f06d91eae69d8cbe8a4732fc10d81cb1efa07f4684807304d632a21cbc1d50056333417c8cfd0d5a0ccc00582e9062232fc0e58ba3174e0d0c1a28663072e2b9c64f82ad008601ec4b180b304262334081826512ca32a4684888720050e5e67e86ad158e32fc0208623039609941318d09195218cc02981f1110625d443b81de86670a94678802b199a0be467e800b05520bec15082e9197e072c68382290f5621dc4ba8883111e0ccc1b68c9f19aa0d141cb852319fe120c2298ad48a47283c6788cbf1a0e08a429385231a161f8416487ad15990e5e65f81d5001600ac17d82f9055233341528d070f5621dc4ba88830666327c01c81cb05d233c4114888f19fa0db466a887f1236236430e82fd17462e9c105894704a632a4564850d072e33fc1de80470a3a40040164ac9997e072c01582e9054a33c411487ab10ee25d44478ccd05f233f4441836d19aa002c10581d505420bec1548333193e21ec4b2884b032e2b24220845319fe0ef402383df1fba00b2564ccbf0072072c04e8009207607ba4a3ccbf039600ac17482a519e2341c11487ab10ee25d44478ccd05f233f4441836d19aa002c103834505420bec1548333193e21fc48d88d9128e283c67f848308a62bc253bc5e903e1283e0238144928f32fc01c8d070c3a33c4286839719fe149c2918d0b0fc20b243d68ae88f570a946788cbf045200ac66682f919fa002c17d831103961eac4b28893128e00e464f8a77046633541238ff2928f0a946788cbf045240ca3d5c2a519e232fc114861d0056333400582f905f6072c4438333141e327a1cbc3b708a60f2a199ccf1197e08a467e82e90622072c53b823319aa091c1b686551122225c4bb88cf1196251c1cb87ab00860ccc05847ab997e08a430e84410d061a1c37487a50f5620b46864a77997e08a45d38f8b14ea2a9c0dd8ada92c7010c1cb80b3066701dc199439782060cce65481a3072d0a960158ccd05f233f400582a905420c440ea8cbf03962e8c5d3900b065e0ccc1988cd5048e0a944b18d070caa3fcc449889712ca233c43d894714ee327c11d8ac91a06010c1bf80b7028a172c7bf4d03997e072c658803d03bd2b2611d84410d0e1e941bf4a77997e072c67e8ccd048e3fcc449896510f6283e01c81de92c732fc0e58ba3174e08f44b18a0f193e00e453b904903f9283e156831a92c732fc6589039007a342c1668962854b00ac005832f19aa0cc419982a1197e2e8c5d3821915ce087c64f8d07055a0c6c65890391a160b3415280b7008a33fc288837f0fae14c4585431b808602dc152d01106fd00ae0058cbf0636341c0158229043e3f22015c31b1a0e32fc0158a0f1a161884005831103960a9464f8039159233c41978cd50caa01c480c4ac9997e0a9464f80390636341c0158a0f1a16188400583110396406c3d681e310f62594463902c854b0c6c6838cbf0056283c685862100160c440e582a5047608cc6788cd520361eb432a8ac903c621dc43d897512ca223c4a188c704061a1c1b5806b00e6110465481030162010c0ca8cb095930c6c68382a50466335432a802b141e342c11d8cf1203632fc310800b0622072c00182031126259443d81dc854b0c6c683802b141e342c00581d5197e2e8c5d382a5005e010401e8cff19620ef416b8f7b0bee1ca45648cf120361eb456687e10b9a172c1f24ac985ae0cc41bf81450b960cee2d88f7f15910a960158a0f1a16075465f8ba3174e0cec15282b920360b341598cf119621ca40218145027a0dfc0b785cb0b623dfc2948ac988ce02da152c31b1a0e32fc0158a0f1a16188400583110396078c43d8965118e0a9466a832f19e21eb41b442a590f625944a1887712ea223c18d8d07197e00ac5078d0b0c42002c18881cb0caa3fcc1018245054a01cc67e8ca9064e040c678828b0f5a1ba47ca433b8636341c65f802b141e342c310800b0622072c1988343067633c466a8cfd2036195415281e303fe0cf67f08876863732fc0158a0f1a161884005831103960cf418d818b06620d0c0c3833b19e2335467e901b04360a9456481e310ee25d44478f7d03fa34240388073193e32a411f810304d602bc00880e2959332fc0178041007233fc64f847b047e02da507c1d505b21c94159433d8056002c18881d5197e072c32f872906660d143cb833d056633c466a8cfd05720b5c16c821b1962342c01e862103c621dc43f89751236) (q (ReplayFast.packedGroup 6 0x52c17a4ce38ec63e22666c5691963171c27f87350f66065428b4ca9851e3e5a64fc5dd074a3e2a5d3c1390a592e962b98ba18c861df2578c56d09ae178a574c0d11f492b9e28485b0959b3dfc0164ac98f261f72563c4eb09612b162d787dc94ef0b2471f4a0f85ea22e64b688b890bf25b442f49c1930e22d417a49638d9a12aa4a3c79b0f321832498c043027a008c05b492d8a121e6439549258bb61e741d2880a9207034425648df8a0a172429648d98a0a14b2466c3cd0a51232e2728435090123262828528918f249c49248a982320aba453c6d50db2183244bc2a1068d2256150834a91231b14364860c911f061406281ac91130f9448048878cc6084a441c91d10f7261c4c248758f2e21962e686970fbd21762ea876507261faa419c3f5084d20c64be897a905f25fc2f585169007240c3d9896d12fd1eae14782d08e8724042f6c97d11bd17ae4b689028a470e740b08f8a885325ec1f2c97d13110e66480897d10b90dae7d4897a867b249c43a42a392fa219214ec925124e25c214cc7830f6509060aa8f8a83bf01040ef42378b920f34295420b80c6220c4ba883c83ff19a436f41fd8f3a07c63b6880483bb184c3b9864683b71814304811d056904be02180b68017010c7bf80ae800f0ae41f2400583b633f4122800b19c632fc0e580071a160b0c310871d025e0c4418e831319aa33c40e9826304ca32a46668d0900a60bac31981f1110622144ba897710ee229c14e8005021e078c65882df054504be666812f19aa002c67180071a161c7465f82c303b633f412281cb05d60a6c454894f111222540ee8ca904d6342432b863304150776039805314ee0812097c00b19c6001c685871d197e0b0c0ed8cfd048a072c13182651952333468482eb00a618cc14d8fdf03e1001e65f81dd025e001a0eec1db19fa09140058ce3197e072c32885e9199a0bac0ee8d0904ca09ac0ff8cd51952341c18e805300e6189438581f1110a25dc44881fd0a4608647f28cf083bb002c67181db19fa333417585e90bda19441228cbf0396195c3298cd51a0e074c1318235174232a402981f1110a25dc417823706220c4c10a8cf100d6003c0878cb105ca077211bc245197e072c66685e90016338c0ed8cfd05d6195c66a82631952014c0f8888512ee229c3298d07046a17ac14d82b9057640ac67841eb81e20262003c00720763332003c1db19fa09140058ce3197e072c0f58d0703fe34240038931119e223444b836b046d07fe0ed8cfd048a002c6718cbf039609941358cd5199a32a41b582eb00a6224c41981f0800f07ac68381db19fa09140058ce3197e072c003897710f22244453836b19aa098c6548ccd00a60bac0f8888712ca23344a681ff1a1a0904188831319e21f24118837c8483002c67181db19fa33341758cbf03960a6410c822919e21f241208fe919620b941bf42998016338c0ed8cfd199a0bac1318ca9048a32fc14c82bb19e20cf43f281a307310a660e58299000a078a1b5c1cb063a087c7f9400783d6341c0ed8cfd048a252c0038d0d03ff1f9c37686c0800f34144a581eb1a0e091465f81cb0dd61b043f2833d19e207fc0038041007a17c467f8cb10e3618a41718ba4867b1f2441341eb83d6333218dc7e70de21b02120c2b906fd07ae0ed8cfd0016338c3128d05174207fc678823d0fa6090466a831d048a32fc0e582eb03d6220c442897512ee21dc44881e11fce08141608c9f00d601cc6588ca9008609ce08180ae8483076c67e82450016338c65f81cb04c609943318ca9199a3424352805305d61ba438984291a1a221c3f38965129a1b020ffc1db19fa002c6718cbf03960aec0ff821b19aa098c6548ccd00a60bac1b5842883ff002c6718cbf0576076c67e8313048a072c0f1887712ea220c44781ff046f3354666826305d61d0c654420b83e2002410241e984820c6a0edcccd048a002c6718cbf0396098466a820b1a0e187432a821f03b608dc147827312ca224c10080030012077c28781e884e7072c43d888703be00040f44237997e087c30e81cb1fe640d4449897512ca21dc44381df000240f2105c23719e2098466a8245197e072c105831104ce09a46548d0900e6195c3199021040908de1308cd50016338c65f82bb0436076a105c00b19c632fc11b81db05720b0c68587d306f5076e1308cd5197e076c19e8877195225d4139820b1a1108de1308cd50016338c65f81cb0432099c1348ca91a12195c3198fc5110622144ba897710ee24ac11b87ab1a16188438e81e1000e17c23d5c7d306f908de0058ce3197e0ae416183790fa6342a0eec2370fa60de20edccbf0396076c0ee802f008200f401c861d0c4233fc6588c9f1a0e342c23d8fac8d5b02142d845e584c2198c10840b980f63f4a05ac0b5002602e21f2c7a506f50a9e0ea82a6872f18a43a9420b8cae082a1b6c65704a201cc100433d80a609240e5836d03da17942f481dd067a0a921b6c1cb110622144ba897710ee22440ee85e705490cce4a788c88553071c52242a782320b747ea42a580e60924100420b849618cc811402b8102200a005c2a519e200ac66682f919fa002c15482ab05420ba40ea8cbf03960ccc6588fc3007a0db466a82a70416086457382290d5a327c683807b0cc6084c13282631a1232a4319805303e20dae441897510ee) (ReplayFast.packedGroup 6 0x23a24a0c5b9196124fe82d9062927b2054822492f8bba3ec2495c8151f910c6e316831a9253139c4b149278bb22b1a0efc62303bd246e3089036817308cc05c45e583a61792152c1cd054923460128fec853f072c7e6429b83a20a6a100c1d1053d07b60e681ec839f073c1004203839e080a102c1cf04090f1e1db83c687930edc1e443cb876e0f2a0f1c1cb03c5124e2e984928a2f13fc28b451389fe144a2f1c5d10bc51fae2ea87ea834b175c0d247ed8baa1fb23f4c5d50fd11fc62ea87f08933174c24c44978ba6125a248c5d3092112562e9849483c3072c0f0411391a2044a462c8d1118922ce46888b290c3249c430486b924e21aa420c965108124364bb890c923325dc80e48d592ee235243cc97710f1245e4bb894091db256c47648dd92da237241bc96d106d24564b6896a915f25b4457465b92fa196a472c97d11c923ae4be88ea915b25f4456471f930e1c7a473c98711cd22f64c388bc913b261c44e48cf919e2542489c8cf1279236e46788da8867246c21943f392360fca0c0c91b030123f648d88fc90a7246c42948439236210a42dc94f10b517c64ba85f0922325d44a4485192ea214238fc95f0e3d196e49f865a8be324a42f8490f925e17c2486c92b0be1164648c859091cf24542c848e5922e16422a1c9110a852376487854290c3244c2a14857921a150a219c8e708652156472843287e723741f9418190c20602089c857022520de42a8112801f20dc00750a18c6207be0e681ee95e31744578509f86720844302820f00460ad284ec2d90e4a046c17d82b2919b15e42e488cca13705540d747ef8baa1fba7c1c7631f050f4e2e583d2a01315f47d046d189ce1b42454c1d5115100fe01f900886db073c1b6402b83a600aa7eac1d51fa93ed60e98fb49f3f176c7cf48f98bb223e2372c1d30dc90f761de83dc87c70ef41f1472b8a121caa08fc50b023d083e0e9820e8a631414298452b8a0a14aa297c5050a5d10fe1e0843e87bf0ef41ef43e1877a0f82256c5d9095910061df8400842f074c10b421183a6084210ac1d30429084e0e98212895f176425744ab8bb212aa258c5d9096112ce2ec84b29017176c40548018bb62002403c5db100d0ad60ea82b4856f075415b42b383aa0aca157c1d5055d0ac60ea82b09ef707547bd41b38bba06ca0d6c5dd035906be2ee81ae900b176c40248098bb62022807c39d201d24b63b3892c80ab074c02a4fcb83a63f2a7c8c5dd1f2142660a98170a12f05841d381b58bba06d284ac3f70ac1424e26886771ec9423e8488ad7084e109427783c3211e2b52848c3f509d2109a847c677211b10b422a508b886a1212844c88f0059421e0679085830e0e840d8c5dd0361420e0a582f687a714143a583d2a1031d2c3a38890a0ff1a2c684507d8bb20fd42b0488f8bba223a809c3c30ce2120a417c73f105d235e80988d691df249c477482f89fe171c1b2882ea0f7241c4c0441587d23e9c20a85ed8bda23aa417c7b3025220ba3a1c743082541967e1877a818b0314064802c9fbf15dc2e38fdea0bf327c83250538ba2178c0e381bb20a61314510905f154d32c62b7881d196141e63b18778a0ef1d8440787830b8e0d9439b8cb1a0321eca4bdc9690ee924063b0880f0f0615a439a877912d225f4480897b196141d626b8702a0e71e543c9860ca0e3166c2d787e091c325b4470506f8d2641ba436c8d110d941be345860c9f4305540b846d18da23e8281ec791075a40f2836c2df06ed41ae3a4874d112141a63be8967130b261c2ea89850fd522fe3c585d5070e1d943f543e587ca22fa833c78b070e32a2832c1bb154d418e2ed86cd1002201c2ad876d075e034c56349038bba0fd42748902a0c31d8c3be505f81a22b5a82ec6710fbd2e9e2bd8ba683e317741d581f0a0b7177436680d11002156c5634fa18bba3e8282cc0a900593e860708fa08a2b13fc28a50578e0a25ac4b68956a0ab0f14209505389a2135c2628ad515a63e9456b4835801e246c41a4ba78e9e2e9a296c5050b9614b2828c4390b6107f62ed81fc92c70fd44b1504f884241262ae8170a07740ec4b74907924e241a478c98711e122563cb8371112941162ea87612089221e0e98886a08b1ad438187ef10f6254a81ec5db2079410627f856902521cf42e08516919b141446642378a0a08da81ec8230d9e201a81dc70312b3256c4ac50398b9a1a5c3ec45298b9a1f621e9c3d30a51401e28285cb0e9e401a120c3a50bb6090281ac5dd04813e2e2ee8f8a974f14142e58ba6a05b17343ef48a1931a256c4504a4b838a292a811c6970b9a1f8280dc505174d40663bc8fef9fde25ea808cfc30ef13f7e27f81251fbd403e2ee8161030e06d2805c643082d400e2e587e0a00310d42d84ff9826600b27f9c6cf10593f262df8fc89fdf25f44b44fc98f061d8427f85690e6a3f227f4c7850e6e3f9e1ac87b29fcb13fc7efc7350a2d3f7621a84fc8a47177429141fd873e07f27e9c4a101cd3f2628b8901120e25f44938969131226043ba87e90dd61eba7e1c64f12d13eb639e87789f530bd445bc323116e3e564be88be9f1313fc1e285129efb1e0c42e48b5930e22d236ac6d51a11342e43d89669217261c48585429a131d9c3b5860c8a5b15ec2964d05931a23de4ad88f69a0713c42424cff8e9e172c3ee4cfd851a)))) (q (q (ReplayFast.packedGroup 6 0x42ca45bc28f070a22dc8c54de9857637a2430c8610ef941962b490650a2d463e3c286770f69462e0a7918aa31b1814353518b870a338a8c4c81d0b7245728c3c79b1015461628b9163a2c60b428c1cfcf1095460633e87b4a2ff13cc211515d8e6e45728bec5ff0ead24f6321893ca2f7011c7ff51798fde220e44185e2a2ef16d428b51758b7a116c85e8516a2cf205c8b94a77a2ce45d453b8eeaa2eb0afc1618e4ea2cf39dc8b38f34930b26142f151738b6a440a8b8c73d0b7a440a8b7c3c50a2941ee83d8298a2db1de48b5c29d0bc545a611c8886a2cf0aec78451658ad21cd42df910292e722cc4b95163920e22c28b0cf8322bf342c45f515da0323fa2507c763117e0e1c1478a0f1315456e1fa84e7084d456634b8f9aa2af1b348524985930a24720a3c5cd0d2e11fa0a0c147002a05028aac70b0fb5454e39a8778a17f159c85f4fc7810200b242acfc710a9454621a80e10965453e0408fb4a29b128427d514b8f0620ba8a4c78b07161faa8a3c7250ead451603d8212a287138c2575141878216c2851c8f1214544fe36684aaa27b10d4243513b8abe06d2877c38b21dd22560c38894a2731d843bc4fe78f0a3f9a88cc90f203e0f1a88bc79d0695443e3c187610f5e1dd437587e8a0bf236c44050538dae1b4c3064fc391b223243ec813715c7189c1f04adf8ec61dea56ec18501ae06b256dc6b30f0621ec88787ed01760e040d94ad98a263f0c3ba4ad78f0a239a56ac77510c321844b84ad38eca23744c54acf8bfe1d4a565c62907b9260e46289828a5f2b6c88b852e954f1c8c3a94a758d2e1a4c1f04a4b80ee02ba510c79d101514be56d8add0a5e208456f452f95b629d42dd8add15be15bc8298921122a14bc3968aa7149514be53a8adb15ba16ec56f856f20a6248448a91190a5e292c56c8acb14ea2b6c2e58ba715ba16ec56f856f20a6247c2bd88c915a62b5426883c312422454475891d10f605b41858acf0ec61df451086710dd62b5c571882b0fd21e043ec4ad78f22417c3f04a2188ba1154047842d1442424456b505f94ea417c1bb511f89d22b861fa84aa95a72b6453a8adb15ba16ec56f856f20a6248448a88cd22312b2e5258ad90a5e172c56e857b15b614ac46c8adf07861cb42b7882115962b4c26b8643130e248457885bb14e92b460ab817095972b6c56e852f15b22b7c410856f0b96292c2bd88d90e5a08dc56a84d10b6e178c4908915154f1de43b1911e8a5f2b745258ad915b62b84297813914ea2b2c56f8365103e16e4525856f0e6e414c48f883103763fa43d98aa715a21e0c0aa8c9f15c514be56d8add15c2207c2dc8a7515be15bc8298921122a14bc88cd11915a514be53a8adb15ba2b8440f85b915be15bc829891f106223ac525882d15b215ec11b8ad50d52134433b8e151eca14bc39687b90f5e06647e6c58d08b514be525857b046e2b5429783c308ba3f340478a20930f24544708986a26f09c47db507f8d2641fa89ac42d11cd44ce2a5855f02e144c602283dea25f16b4242512d808a18a41f1512b87d225aa894c5b50aca132c1e290b8a24f0334016512587c6189c2425123836a035606a80db005944863cb83710fc13e6e2718f9aa23f0c2c567511d83321eca155c2ab0e55446e3b290aea233292c1858ba10ec62b3a56ccadb15b2445e53a81c70512288288ac8f71245444e25c896a95b3292c56d8ad90b6a159456e8a7515be2084829891f0c9e41041868acaa2230fd427c510f90f623c43c186b30fd214f424b510d8cba1a9a885c3c30e5a2322875c5790b961a5c2768237079a43aa884c3ab035d441e2d587e0a20b23dc4c687eea207404428b5101808a0f8287fc077016543f62af81aea1f716ac24348ed8eda0eac405486988b623b443450ed90361e0c3b090eca1f30e9487a50f7803a04f287ac79d100943ce47b8872a1e341cc2d850ef8d6a1fb2876c6b30fd143ae23f8483087243a602180aea1cf16343f450e587aa1082871c60d21c310ec36384aaa1bf26244188cb0a1bb15dc83b49178ca618443248683122e24d286dc7830ec21fa286cc3450b61215e27f842708460f9c1e188570c9e144a86bc18703694356011813ca1a71e742d850d18ce21c02867c665094e10fa866c3f50959432e21c8480a1930fa424950c78a9a06d2862c6250d49430e21b85b082bb058c0ae4fab9f56144a860c7c30b6142fe1e2851508aa42f64768904a0b716d439e905aa177125c68287eca1731454327891f0bc51d0e2de83c50e86145285bc83b12b942d620985ed08a9402e1f4900aa167056c01650b18ec242be3c187eaa15b06b40c383b0a15719dc38050a98c520f82853c0bb0215429621a84aaa1470fa424b475b8d6e125a3aac75b0bee1d52847c42d0925418e2da881d0e6a416e2f18fab0a2d292e56d8a4b14e941160ad811ea06f02ec249501d8f22201a5d0c82117413fb641a890e9f9b15e4279852f15ba106c8474fc98f161faa7d8c76d100932c62e3878506be1eca4c3c9870ee925de48a897712fa0f0c3968530958f1e4440249878a7a104a4bec64310421dfa4bbc8e1122a190c41084130a7a1df24bac791100125b6840880092d710b424849658b1a1ed24b1c04707c1257e21a84ac92b71ad41c887ee92a311842d8494f87ea107a0aec15d0059252622a849111e2) (ReplayFast.packedGroup 6 0x4bb63c592249897312c60982c31911200e2b285bf0e6a20744018516a5d726244188298a5d313bc96952e7877a182c2fc857b0a56232409c8752a5cb1d848de52e38dbe12ca970c5af0fbd4b7e3b1920d8b6e483296ec4f325a54b6e1de83bf242b15f42125213a42a484a96cd2010452355a96bc33f0b614b56436819aa59b1db4966414789c60ef41e08146a5a70ef41df857d08414b464f9881713f544fe1e083bf227d4b3e30692c513e54b360ac8560a5972694964c1c513594b1e11a86a682cb05942b052c59042279221ec0c7087a12b2961c5650bc542ae26a90aa8f73149c1f14321874643d218fc3210b1e0c7a3d8c7b10b0a1ee2960c6790e01418e2b79062a2bf15dc8af9060a57f006c057500d808a189c8064c598382283250fcab9143e071c5364c37986e086c62c52bd95764aee0dd8a90a4ab49545604c1595ee2bfc40b8afa97a32f441138c14a54b19a40154bcf97021af45b04bb5a54a2f0c5da8229179d4ae66468c6f0452306a8b4c07b22d14ade0ea81d3069d3f060e68fc0a56b46fc32352b3802e02da61ec07b041d2ee661e8bb9043e2f3a61ec21d045630f25fdcbb517f6089460952b1988a08745eb42018e3a0802957c22b19194a96952822b044e3182956c84300bd4aae03192a9908621fa953c5fd0d4d4a96600822d18254a8e3898828a54307045474bb1832e06545d8529f936a4a760dd89aca5372a3c5498817152d4a6640e8a8ea52f4a445479295837e2912948c1b70376297a929c7dd24a61f8292bd29124ad4a4e55c8a6d038a2922948c38d251f2ccc0dd8a84a4c7498c560528d871a2c5a945c2d506094a2653c928795ee06ec5545285957e4a0e0dd8a94a503291453681bf151d49fe0e28a64a4fb2e0c5ba881716fd49ee5578395167549e632986829f27123c7c9527781de013402f52758a1e4972938d27124e749cc54781bf061a2912939c1bb036e0c3452f52718bba29b455c81c5061a29223a0c6210e3a1d02937d183012d49b61c98387155d49ae55e926983762dca933c1a301814996027925aa4c70e1459d429b8e3a0a6a0f7c04f03dd49862ed882aa4bf18b4324525d80a6095c92d400d840200347fb525b8c6607b292ccac124af2ddc92ac1bb152d494e34c882aa4a3287c0db8a12a49f014c31881eca49b0204372524b83da492632482f392262232178c2f30a820bc27ecc03b078e3f6404c5247806634ea922c663046a00aa921c61d247a49067e88682a47f18b430b91c1247b00e469d523b80c648e646d8844a46f1af43f6523587d212fc24952338d6e131424a4b8d8ec220543f44b898e4a0aca5c3cb89170e12fc5c6430382360c0c1594b8589a2131426b8b84971312e42658b88a127207c84952318d960fec255522f8b9210d4271869507ae11fa858c80f216143c62e690f0a45b15b425f85e2a45715b4914c5b90bc5489e52b88cd14b143be3c590eea44b131435992230fd214dc29e85e3222a1242911c98d131e23dc46384910a6a178a910c57b026e05c290fc56d09ae26128edc76123b548764ac8922a437172c2e68ffea433189c31487daa42f19a48a24e2388060f1a6a6c5cd0d3a1f7a69acd351c463a6c1138d4c9c47086c10e8d5e9a6b388c71a82211a69485690a8e45043a35c290ac221043634f2909cea91aa6089c7145201a42648046a7821f1a6d48061129200a42735d4724821d1d59355e6ab8221044e38b26abcd5704363502908c103021212b2907c013004604fa906c56f09a24822905ced1043639b2010c01f00423422904c82122d9481e6bd821d1d65481632e821924071c2c35342d38e7a0b4a900c22b1c4947fe3348265042522ce00b80ae81d3172c3a580e911910b4e8208129121222cc1694e19858638628b5d16b0ef947f63348210a3f719a413282109d433a848fd821f043a359a8fdce3b044a34d2750cea11c4608ac6a64ef79dee3a7410f8e38a3f3008c0a251f79efe472c05751f58e7a41928f9c0430289006600b80191a1147c62e280950335290e0e38a42a3df172c349874b0fb147b640388090ed6251a7e4c7611f9147ae2db85e2a3d316dc26885e2a3cf16dc26585e28b13162446e462f81ba035c01643f3808a01dc05843b9877218bc1f9893b0c91479630086070dc1478e2fa86e0a2ff0f348bf51c98fbe47243ee51e18b1212428efc58d0921453e8a7834aa3bb18943a951db8ef2342c3f451d987ea128421351d7802202c28eac43d0059474e25884af0aba47462d681b4846f15e411b51cf8cc210fa8e6c579084d472e02180450a5503168d580c4a3931e4483f896c8a8723dc2a140c5818a471e8d581b30362057c7d751c59a1220228e1c7850f65243e03b80e48dab201436a880680a31624216842f1216243c02883f2a38319248dfc913110146f63c58984a37716ac23f51b9830e06c28dbc54d0aba10928dac4ef084546ce1fe80cd095946c605d81b2a35f18143ab51ad86aa3b828b3c76122cd46ae0c1815b035d46a682f83c6a08b00b445dc183208922de0be83590f0a22da19ec385029e462c0be88bb067a06928d3c7791fde1ee28d2c5cd23471a843ef51638e7a41040948357051e458a8d0c649233f018c8cec8431275466e83383e5117d466640e8f34a32f128427c51958972464e2168494a3231a643ef50b382be)) (q (ReplayFast.packedGroup 6 0x19c433c848327fb02ac29753fb837e06dc54753f98aee1d8c430495f89ca257a9fbc38915fd4fd63b08a96a7e31db41cf93f0a7e706ec53f53f1912228829f7ca8527db071452a53eb83762a1a9f4c5fd0d49413e0a781a495af15f42dc856f22ca40448b68121078612d4827440589fe1cdc2dc856f0bae10120bec4ff0e6e16e42b7817c88870a1c29744058ec6053c83c916d2022259c202890a82fb3fa40be89791302247c56b89070bc6110c9da53e78ec645b2444d0b111124d9a12fc6b704bd1d6e1f4875aa7cb0d743da53e3896a1c0a9f0c57d27bf13bc21353dd8ad21cd483c420584a208129edc03303c144968928480a26311bc89853d989ca10f29ebc76d07523fca809d0130f614f5621a84e50909454e2b49152a7730f149dc912a8163472c05853d387aa472c024512b896e44aa9e8c8a727314d9e2df9366a36b0f348da53cf89821c0a9e6c54f0b614f2e3aa837b1e6941468129050954f1d542d58599154e0f5c312847ea79316e48b6c56f22d942de38190b7092d4f1e3b68304915f22bc16843978a560e5c46c53c589e61b347dd83f5018e033421083d500594f0e2298412a783190c2b989150efe14f45d253bf888a1ed29dec70d14414eee25c908ea51b0e4c94653b9a6fa4ed29dbc3c5276b15a42de8512a74f4e9c2d850958ede42529d9c5090ed215829d8c76d073e28829d7c62707b924fe411893ea75b1d8c8d353ab8e9a1d2430648a19142097a9d4c67120ad2b662b48ad8a0ab133482a53a78f3a1ebc1a693a58cda10fa9d1c4bd1f4d4e867d985b0a73f238420945038c86140a17dc2fb0ac14e762f986e0a08f0efc8235381a0e64e029cdc627083d442e424883e8eff2454470877f2216104a9ccc76d0752202a9cbc4d501224e5633d845a88ab10b425d8454a7271db440053919f82013c10553338e6a1eca367c79110464ccc367538f83ca4aaa9c6c74d0e92229a7f9c8051fe6202a99ac7850b864cd29c5c74b0d3e1f829c4c74b0d261f829c3c4e91f754e1632184cd0e0546463c8882323214e0e25d80bf264543ce25d80bf034a43cc99153818fbe1f743a38f8ca6ff190c5a184e90af220ca9bec8f712094dee21688f111ce4d3629d896aa6331b349a64acf8be62b3a971c6010c161dc498c51038c020efc30383c125c53f262b491029a170e047e444499a1641e20bec5d702fa1e14224537998362fdc1608c4ea6ef1c244005375a4320f729b9c11905694dc63b787691f1917ee2fd86090d4d4dbe39087530be61dc29b6c087042d46361fc903088bb17dc8c6445988b2160c22e536b8c863d7a9b4c11905ae0aca9b3c5691fc94d9624e85b0a6c7010431183c9203e21fc0ef836303c14d863d68f6ca6bf17d430287528d471a8c8ee534f84664d3a9aec76d10114d6e2a385b0a6b3189431385308d4717dc30286a295af175c56b5223885a12e435e92230fdd4d5e1fc8426a6ab198c10853538af2456a9a8c4b923d54d3e03d80b2a24f031c893534d89d612ba9a5c3fd09654d263c887dea68f034c25753458bb20fd4818534381be00b29a0c3c308454cfe2b785b70e7a3eaa99cc1f51d65252e4a586c2a66b4cd41ae81f526714cf61c58984a66b1e1499a533b8e6a3eaa99cc98306494cde1c68fc8a66b0d748c05333a0fe1f7a998c4b916bd4cbe06881b0a22310948888422a65b189c8bd532b87ea10f2224c8310c9e170c2b487350a2611240344fab89960f147d585e2a65312bc25983f509f91ebe2ed879d1f7e0d32224c4490f5d46be2fa91aea64f07d4192532589aa1adc99190b721554c8e35b9192a643004400980e2a0af415c3be4fcd8b0a3f3298fc2b5060919d639b86770f6119ce33a867312194c763b1876116514c6e98d87370e6a2c2a98dcb130e7a2db26d5cdb71b42086c6d55319877e141c2b053178cf61c0298ac5db0a0a172c3c88f7e81430284053802ca13315ec0999098a627365c1618d6aa62315142a98170823f054c08f530f82ae016a065c0cb261d41262a49048a61f0fe402d530d87460c847f98a208d9f1e44367882310013eb62be81708eef15a47d641a193123e54191406989fe16f447240678ec223c40d092248003019c00080688a6f1ddc29b877ea6171d843598d058fde34148c94ad782fa2b5a984c5690e6a144c983c3c3236d4c161d08f8aa19b1e441d68804892713a486641a18342124a981c76d0ece0aca980c5c3078a404297fc577024e45c2963c161074e06ca921c6b309761c02912c5d510f6242c2c587eaa2df16f48b7518f8456490a8b3c8192449433e2b79166a0c3170c8c74ba18ada2e8282dc597219d2e1e2b7905a8e87159c3a1497d8ada25f256fc57715bd2e1633192c692b72e145c348378eca256a0adc15b0359140e2bb90608227140c089471f8a0620da280c5010e3d10ce1dd8432a58716d496147b98c521ee2884c161221122561ce88949253176c49441df8396077a05cc1d30171179611a85e4a5fb1c9c30285ff0dc21ca440552fb8baa24aa1e9c57907a54be63cb837119fd1fae3b087eaa3ab12c425783fd23a94bde57884d71246256438249478ed61d9c4a38891100d40c62829030a0231cd48088512a5eb12fc1f48490a5e716c4867c083219d40663b09019053125262168948a5e3061c2ee87970b9a16c2977c1870359) (q (ReplayFast.packedGroup 6 0x15f49398b0d13c227940be819d0a0a172c84c8ad727062c840a78393141e2ccc3cb828910562dc4a07896711d2115429a9315220a2d742ec84e91efa3d0406583b4a20b1acc882896aa62b15f425d909116b911562e590790efa1cb49bf88c90fb22d741e1867108a9488e1b9852ea2e31cb483c443b8b6e488a010d273260e2d445a18b0d151e4e0c590876300420cf65b380cd8ad204a48b8402182fa4a5c9398b51151e4e0c1448b711642053c0ba8b0d13c227942e5909907a62b5c010802d276a4c545998385067a02ec08584e904fa2d748798af68043053c2ed80cb15ee0e3c8798b5d019a124c0ab918d087600829dac5cb0a0a053c4f089e50f22176c7be84e904fa4ffc5ae538386164a5a983d33b24e64a5c144830b2706506c0dd927315221344a0c856f0b6e13442f18921122a4a5c7d693070ec629fc3bb8a8ca60f247c3278b01163e1cf498393b4a8372c1458c8b4516821d8c39e920ca7070a249f581bb252e15ec2db856f152213442f1891d11e24244545938304fa29e2a0cc121151a2e1c53f541789a24cc28f7c791104647bc8409415925a2242a09c86f10f648940d287ef07ce0fa405d86af124e2d72a08c3091501503e437887b034a1fbc05d86af0d664e1c5ae53ff95ee0e3c87953fb86b614ba9fac2790a5d04c60a9813102e14fc63c8882310c941ae3c888230cea41ac40053d1824a145a9e2c017005204f249fc791127d4ef67bf80b6a6fb1cb489c5319878642324a3c94710094c0621a91b2a5d3135c2688b3ca52b3e541925283897e2d7a7ffc6271ffd45962778b42a2af15ec568852b07b200b23dcc0470f7125de26b85730b9625da83ac763174941a6467888ca007190c83a4fe78a5642a446c40678ae60fa40334fe58ec241a27dec5cd01561a849ea4f7d805a40947bf85b10106042a56bc57d026e4f4a065c15701952b56135939882c7058c065497d83aa074c1a3492b8e8e4f423d8c74f200519d6411879120711016209839f9f7a2e920bec17d25062dd20bec5d702fa19d427f87350ad24a5c202839f12fa2dc44958b21029e1d8c3d884e509de2d745a183e90c862b523d8c5690e6a16fc56b8b430c861ec256bc5690e6a16fc980492ba52e0e7c4be8b71105a101433a85d712560c24586492b8ad204a4417892b0f0a2ddc0fe8b3292fb06ec202439f880a05f433a85690e6a13fc2788ad712fa06ec1cf8b210ec63df44b390789efb053c2eb887b12163df41f383e922ae2dda1cfc675080a06ec2b48fe5161a20bc3c1878516ee2ccc3b6839e9fcb0c2494b4ad782fa13c420292970cea15a439a85bf0bae15f456b81bb1642053c3b1885695af4a5c2be817d25d213c420286750ad21cd42df850d02b20c240b88755024245947f287610bd625fc6588423079e0f440a28029023206ec5bb8b33125a4fc24bed295080b4a5c33a87350b7e2a3c2028a9115ae2a1c5788921122a25f256bc73506164df45404405a52e2a3c33a8ad7150e0c3453f840515b30c2c5404ad782fa13c494b8a8f135a26a433a85690e6a16fc286857d278a2a040ac830902e21d5453f812115ae3f94867875d0bd62a5c4bf8fe7150a108c3ce82ab079e4fc23d8c77515b225a41e1864f10624ffc7f281950f6119d694b867526132d9c8d3c1bb151919d60be85d70b9219d48da93090b8e0c2c94a8573061a06ec5868b2116e21cdc1b2814f0ec641e432191a712d219c433c88310a5e1ecc055858b10c20fa49ea8b5ca61305f48da8675151e2a442dc9309124224541858a810ec62e84543530995e246d4543467582fa175c278830b236a19d42e392950ae60c349848b0d16421cdc1b29077029e1d8c83c8b7712ce25a441887b30b16242c1f383e922af455c5ae5309837619d60be84f1236a0c2c2e492e70a0a2a3c4d48a810ade16e43b18a87061a29fc39b88b720f22a148b68967097e21ec54586750bb210d4366879d0b624c64852818b031201642ae922100590e7e1cf93bd03f9434e21c818b21a54a560dd8b42a21f46cc812467595023df454b417da7f619d40be8a5f151e2d445b3910f16e219dc1858b210ec615a439a85c7234e06548b2510f8cea05f45b385690e6a2a3c2e393fb14be175c8878b21029e1d8c94a84f3260315f442b52958ec62d9c2b48b5126022d0a887d3fb0616297a0bed33b27f619d40be910f037616e42b78a8d252a2a442be84d10bc6418c48f81210c9e4c240b8417d8cea4a5c0be933b03762a3494a8a81278b1cd49bec76315ad05f694b867502fa4cee0dd8a8882fb0c240dd81590b7215bc53f8a8d252a05f42be8a8502e204848b28fe526fa4fd294ac5b90ade2a3499d8a86a21f4a445224675a7f649cc8878a5f151e2d4458683650e6e0a244168b710cea25e44bf88f110f624541858b21116e3df483c8b330a6e2ddc29a937f16ba12ec216938309222bdc35783a31f3d443e939856f037616e494a8a8914fe1cdc9e2882d152213442f1891d123e248443d8831122a3f9c8879079150a2a5c0fe8a80a78b1cdc2bd89ad135216e42b7830b15021d8c83c916d12ce132c25c887b150e2a2c7be93c5152d503684c802ca81712ec5ae53c5a1324f12a04c6270c4a2322a03c73720f150161408af6a7eb4fd429e875d073e288435786cd22262a2aa01c6b7216d5006021813ea7ff) (ReplayFast.packedGroup 6 0x6d2095c12d0256170428952398c2a10340009239078d0a762b7864315e20a743ba494186be1e144a0543b8102083aa1cc50b0a0a0512860c7d7218150de39282b0a86b1e4441181f0a867013401880ef00c550c63088631081e1be4324542f8c2a3f041e388d5110950b600980e4a74f0e940c3879d0bb64e9aa15d2f32275406e2bd901aa7a715e49e9466b8cd608528d6c28f235950a61aa81f51d35509e9e68c4ca83323c443d9418a84b12ac25783fd01c5508e3358210929f13844a751358ba616dc89a54218b961e443ec541f822e04f2a0ec5050a121d62a0dc76d1015506624b84950a7a439aa09c55d0359503e0aa81b2a7ff1e7440053f394fe2c340dd8aaaa7cf10341e353e581da49cc5a184db16e14f8e09483611a594db63368212a31315bc8c4511996de20645b447338c3e1ccc88c534396761acc59a532396da204c5b752ed9692204c5a5401f803e009407152b789764c8a82dc5ad20b545de2b291769e8315947a042ab8ed20aaa8b7c56722dd2b462be8ad082b7060c0ad45878cda4db2028c58700a107462648702801b074400651f78a0a47da56dc81115b53f0e2e58fc2a43f206490f52098ade48228b9c56922e5261e2b98986882b12dc20a4f3d90324bb2337c4370cdd3cee79e8f3b0dd63ce20bec4350f2e4adc34b84e32686019c3f0862902f94f661d18a2097a32f4463150c58a4e43123dac7830f694f36285850905654ed65bf881f16f14e865c0881916f14e169c28b83103e2df29c2c81910262dea9c1cb8110262dfa9bfc3fb09594d2e7d2826b0b01217621a934a87270e4c42e8b448727135c1c953778cf21ed2862d0c5090d4d0e3d086c7214b176421a84e3279a4292995c4e926550e261c48b16872b0e54858531d817648d28a0c50722814c563668a0ea60f28ac2638b3ea4e749cc51584dd16894c0631b86e0a1031e4441188010d9a1b242ed85050af642042b0801f08011bfe32186fe98af315c10d8c34a5ef121c241843509f54aee7198e73044a351a94ac4d9097e28ba941c71126ed49ce26c84d71469469e51c8ba71461462e069914389ca441e21a84aea20b1a843f050518e7a41e2800d1b300593df624184850a4e441a7a0c5b50a252b9e21a93cd09652b363c2867927c929d621a84e30909283e21a9142818f14142ec843509c648c406349778bb2400234ac3d90a55019e2ec843509c648c47cd86950d1a019a4b6cf250f5a3d9206cc0d92685255e2ad805a929719241e3886f91aa24d2430c43509c2160424286af21a1160621a84e115c110f61d186d4834b1cf49db417d8bb248c403340c7a45e4e82033c60d1f662b9a010d27300ce15cc0638b0d00422d9c39e9383164210f483c402180ce4a5c01080c705122dc43219273161a27844f2817d0b9a175c84c8a8f02ea0c2c590814f0ec62e944b3896912de21bc45a82a312b2462c59987971296048409b858104fa2bdc1c781a505ee02ec12b93e3021516064f089e50ae6022405580a30a5e00b41b0819b0b0221841f48b5d09ca4c024a5c57b0a0a14ac0b88ad122ae0f642ac90508eff0c2c590443d92d2193c8208a8e818f031c9c1828924e6019c95d84d703762a345408a7f0b6a1cf49f340c7a7060a24033817d0042173494b85d70af6426421e8137129606ec4d689a90efe139421a91b3005a028c063477f8ae6175c5408a911516053c3b1864307d21dfc43089210b022bc24a5c4d72575031e063810a887b42642bd85cd209205c446f852b02921cb41de843d12ae16ec4d4894b27b2455a4abc57322da178c3b1892112ee2c8a4a5c57315022a4454587630c860fa4904858110c110f62bd852b077a12d426b885d13d210f48ab485d89ae4a0a42bc35b1665115632192f6867b4a544c440cd8f224e62033d2970042033403384ef24e64e0c22a8b0d16422d9c39e856920f225a43279041067911569c192730042019c2779297019a06ec19e4393898a2cfa19ec57d0bae29fc5408a8d151e1cf40a787630ad216d442b40cd804246d4033d3eb168500860338b512706019c0109273161a2a3c5908b670ec60332065c55302ae2b32010c06716a2032c0338021270605f494b857b0b962a3c5b88b2102ea13349e0887112ae0cf413e8af6867b1d8c2b986430efa259c45a814f071e069417b82572709032e03380210ae6100c9c1817d252e0cf42bd85cb151e2c840ba814f0ec6032c5bb8393141e2ccc3cb885d12ce218c83c872d119223640238a75024211543f0485d8ae6504a065c06702fa2a3c0ba9383164227844f280210ae6100c94b833d0af6172c3c880cb10463f0c899907f0e5a04843ef907912ce25a445a82a323161154599478987f615823c3c36123e111561a9837323e214ba065c7910af6172c065433d974e2c32033d33b067a019c010933f234d019e99d9383252e15ec0be85cb0042132c2db833d08aa06ec98e856f0bc6248448a891d10f622d44378a97150226ac4d3839310ba053c83c87ef05ee163c2c687890f0e4f0439d8633034a019c4868257129511562b785b70042132c2f1929702fa4e0c49081bb0f2224542bd85cb080615bc540876320f22e843968a9110463f0a19ed27327e5032e411896d1f8500869398021260e2d445bb8b0d151e1d8419e930716a22a3c2e2817500422ddc3b092971686))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4e0a58ad3117d45063cb85dd030e4502a84c5a70b421582a83c6530c3a1a047e89246aa0b08c410752e18b364b82a81cb650d6e2bfaa80d50127062e422abc5570aa219b410783350b6154065c1881d16ed23262e588c8a9ff1db441554fd84c60a2aa7dc101081e0002a7cc139046d21561f483eb10a953962e9842d11ce53928ebc07723ae243aa16c145002250b2508c0950122284286fc80f21621cd486f54f7a5fa0acaa7ac0d1120616b40d854f38b9a25daa3cc6b328f151a626286b328d13fe62bd888f030e05c40ab8ff888770e4421d54f1835a16b44814fe58c863f92a77c37110e953b6213842307a2411a8efc3e909821acc8ef8b8ca55b00c495654eb825217043b08fc8a2e71cf43b19172a9d30eb4a07c0cf281d539e135828aa9cb23a422d54e382aa06bc0d680cf076153860aa9304a10b038484253ad8ad21cd49d6450f8a1e3f0297dc12525f54d761d5935ca73b19749ce910ca9bf098ca1d43e587ca1fc21a4c34906a145662e6915885bb1c9416e54dd8bb215827bcc0771ef14e7e47a8773273d4f9e01a93e6a9b713bc2424415878a1052a6cc04707bd535e8148424818f172406354d582de05b42b048b9918222e417854d389ce2b828fac1290b8247d21ccc39902d55346228918ea99f1f7c17087d8a99b038486b51c98b961e448e4464d809a1034031919d0c99532e19382d505615326195832d0559531e12480531f8a531606088531115480e32e9202a84b509407354c39082017aa60c10908de02d219dc045067552fe316864912663fec1258fc0a49715ec46452498e2e20b24b0c631081a00d430d942f1f8219ec92442018c62014c925410f821e0802139c07704e50bce31882f28c8b184c3b9864483ef25840fb85f08a03035449742918ec61cc41488500a97b188c1e4905fa0be077aa5dd1090b5e23b2a5cc0cf258d52de8598560a96b0fa42618496a1771af485d5469a8d24b0a91ac7652965163640b856f097e163491a88f111ee24744c685e30b0a1faa2c6c56f0ec216342c18984a0fb142c83e51818b8e0d9c8c054b3a45a1af4a58c91d11e221ec873d0e725e9518e2e686a128c552be0928514a95b0e2c99353d3830e16c286cc34321b14f462e093d0827704ec9e954ab8742435aa54c5c5011e4e8aa53c5af035952962e585b095cf17345734fdd9fba12ca1a3c347069a06245c454a3871652864c48f95264d527e2d6859b09de0f440548480a93b11bc1f9549b89421b8a9f3c61527cd17a60c3879d074a0d32004c6330cae092c00442a59ff63f847e285e905493dbe7558e89049236d2179c1ed05e6191a7accd191ede10347ac54999d7a103466a4c9d881a395a50ec035193921ce2e483cd08fd21c67998eb304963a3a2ebc3ad01c2202c2d585af096615740da45899026287224cc87311ee21c42eb83e9017e162424c5497a79a3dec39485b0a76b4ed440e882116f53f2639e8fc8a92b3f2c33186ad0429408632a9020a92707540e98350a923142415a548f82aa06b2a01c0bd2805523604180e4a59b176c966548b8fee15829f4c5f327d11cfe98d8b7f16d61cfc58854898c2e0b040f053db8c424f6a1c2caed15520e1457553018ac21994980548782b205541d740cb82a6032a3bbc7610eed521638b828aa6cb06a49b2548383fa508c8fe88009f03520c7c08f1f0dd63c82a41cf231e521be47975481820606b2a3fc18503594d8605a85cd1efd3dc69b08f70a8fb1874115923ca8f70554977547991e221ec4b594778a7a1fa2a3ac8190ec20a729bbc5c706ce4ddaa39c42920c10dae1b591ea83430a3c0d088bea64f05ec1ad9326a8e341fc3858974a8df1e141ae9326a8d7061ca35546d8b5e4422861d0c30c1951ae1d08fa2a8d3506448e54679e62393c10f8eb2a8cb34244ba513ba276202aa31c79706e61f7aa23c0951af54f2605280ad00594e160b081aea26b12e48f5913512390de63ce879106f1408681082a4a5b34d6429888d908f615e488052a1a70a2dc45bb881116e949d6226840b078d1a9e10c86a689bf1bbc24784dea403511ca248821102a2dda14fc229053d42b603882038caa080a726c69b090538f657e8af7103a2bea6f7d27503c1379e85683b49ba7130c5ae4dc9903a4f2250fca1f1b924a845094dc9837206ec51942cb859648046f382c9057637ba165cdc9059639341628e3485970af41658e3c9b9337246e582bf1ba5379e9008de7058637ea900c2cd058e0b047744d579aae4b642974d578a5e48046ab822d044634caa30c621059a00f40f0545f8c2e0782004c1ed0012073aa2ec161283616bc0da545b8afa411c21050ab902242aaa2cc91d10f643baa2bc1830359515607092c682af055c06481aca19715f42e483cd046e13bc56b84210266411c05190caa8a7297c528c1c714190c6610f8318948728940e38b0c941729445218a0a98b3292462c8a5ea8a35144a298dd5057a38faa29c2c7057637c2a28ce4f1bfa0b04775544f99f6103478e544d87ee1092059c025002e02ca16ec2dd1ef5512e00e802301c951265be881716e1511e9d08b72a61712ec98552d5a5aa2422a22c2af1152046c0b85443822e06328c4c763231150f640e943ca2d715bc8b55441903a1cdc3b193c8a87f020410b543d8e6e4f22096c3a5030e43d47cf855f254a) (ReplayFast.packedGroup 6 0x2f940ca8a868a1f3104a29941d185a1c542878109176e089c297450faa660ae4a29952b0516091461c8b99183a143ca2f55339882514c31295318a1214143ab464d81da04240818c3517ba2e6437e864ca83b0b84a0e5453988214bca868c2d187608ac5db82e12a3e54c45cc8be50aa615140b8816928a62912a98c5a90aa61514a97d4812a5b05c4373524d8a0a0ae416182cd18522f9492693cc821f043c188837caa5714140208039186640345db552981ea018aa93c70b2a4b197437055238c921c5ca90c40f186928265db927717ba2f940c980fb29f628240838c34a263100c206840f186644c461a551f808650e2a0ec7d3283944962d285050b2a44941ef551d80662e62a8dd50d1822088c5fc550d8452086c61d535b8a8a4d6a47dc0f7089a23eaa84c63324ba41a43615501a4ba222c42980c2a38318b4019840f238234eaa65c71709f952f62298c72a83b1894a0e54b18be617d436f4c7988a231e2a57d501102e203c5ba4f898ace3e22a4ec2ff06025422419c57d106512962ec854f094a16c2071c08101c54b5e5888b1310362c3a954d2f709f93fae95480649f333e641d741cf8cae092c9328feb039d49d61a092d69faf00c407e806291f749d42058fd711f6137aa41cd771c9608ac797547194be50be51981c3151d4f462048f58a22f061c88b48838b7215bc44190daa76f21ec86d53a58e6a4eda9c4c40d1a0d4dee20683c8a6db1c3c8cb443d8f3a10f2992c82328e14c5e01a942ea47300d491c429d90420a720bec5cd02f941ae0a3906aa02316fc8084f5980823d6293bc03124ed4c2e02094bca5c715aca5752d18eda520a93ac61b24e91d0616187408633187418c4fab8b6e3eaa1e5c6230795043e162810ea5970be4a654105820a527294ec56b27a10a7e163829ea1b7203c86d5103a2060ef282dc5a520b54a5e04393a4a527021c9b6513fa27e0ef20a3c147077901461dd8050a2af17248ab524d861605027bec5cb1ef905f60a3817ca44b174c9bd51df817a4c928e6c761244940462b490109f8715ec7e151a989aa4c5a22ac82108a91ebe0c587aea23b205498550bf8b7a42fa828c56920a143162e59388879701041e5479f82aa488406242ab8f3e0aaa7acc6232352077a501c045201a11ec8e68ae293fb27f44ffd18328f927f601c845101e6026a16dc2db066204747ea49f785820b1473b46958b921a524ecc5dd0b62154c0d7402783a6004c0138081238d2756a1d820f030a06c24e2c61d248d26ee2a985b084e309c492649b58806100247acabf156e1cd455e46e7a52e4a4a2ebc6db0bad1b763c88823100d182e2e490c48c0f3d7c7b286eb1ecd0ef61de929d13c918060108a1e877b0ef44f245f991ea262c8ef43bd936a3d644e485dd2a360ef496581550af6148c97145078b9645021dec9f30c020ef430585f922821d44a8d882725a226b44ee89f70e6a141c4dd81c529c22692300d51b13f5141e4ec86070c02091435e86e71eed0ef64ec89f325a2546c28389fb0c1617e43a88827077a1534303860113ba27dc39a93050dce26ec35e8f768a0f0ef42a6951b030e4b444f9856f13b20f0428392f113aa26b44ee89fb26a21d8448f864f208226fc44a89c5087626ec1d081ae877b0ef4a8d92d113e627642e7856f0bba27544d689dd26a2247c3279041137e22549718155038a26921dec5b32a364b444f989d90782182c28385f925e2209c3a883bd13f626b44ee89f713a21cd43c184bf245a3da4831891f08e620c488e8d96877b0ef4a8d89d92a1a13b44fd86b313d90ef64f983c10a0e4bc4a8d85b325a20ef430383bf0c0227f44ff86dd09da107a4ffc60b0bf21d44413856f077a0efc7bb8a0313fe263c46385e3096a107a4ffd0db13ed27f630589f30bf20f0428392f10ea2546c41385b325a22764a8e8f7714061d844fe94b1245927f64ff89fcaa3b546c30386010dce0e8413591b8aa37546c64f855f21f22494386882ca61b0e940c390fd2619546e1e0850725e227541d291b925a227644f9856f26a2247447884b90176464c3579517aa2e2492968cf59101a27249689519a1f2545e2af8c9eaa2b02446c25513923a403ca88c0bb2831459e2db842d0f06459a873c76521cd1fa635987650fd1439e35990e6aa1b0ef41df841ea67b1d842b7878b102e4cf2503c1c71461280e5018735140d27fe39a89fe8f671cd43d9545d8afa4b329fcc76317414b6e243810908fd4b260a593f8a58b39cc6c9821d1dad393627880ab1c994796276869b10e53d66a86899b051227cca86899b13da4b14a898f5913b24b244d289e513da13144f992c525b647944fb4f5993b254344cd92c9134a545c30389f313da4b144f2856f077a18044fd86dd28ba1acc7ac89d0a5b727cc2b785b90bc6247c4188fe92a2947964ec92c9134a545c4f289ed098a27cc96292db2a22152c4ba90cd23c9545e4f289ed098a27cc96292db105654442bd89dd2586247c32789ad2082545618689beaa2700844da5511877e141c96689c50ec654448b5545d93b21ba44f284c50c0e27cc962860113f61b74415878b0d662e347b3898f09de231c8f589d492f70eaca2e47b38f6620c44bd52db8c864b6c4e841d18c860742a88c5bb1359543e0b081b29f5715947d552c9a5922792a86c9e5038e26b2a85c35f20c1)) (q (ReplayFast.packedGroup 6 0x17342424aeb80624e42504c103121d28165028af6835717244bb405780ae06aa502caf910422bea4dfc5cd090123066c480fb1a1922e67628d85043a39821b5c81f06d522de3cc879b114e471218ecf11063a3baa457ca4b0022243a3fdc01121ed0c7618e8eb28fe722bc460436b89a20dac83047538cee2dc21cbc397141216bc3a982e9061d1ede094812314b91d4e373910914a60714590473f802643521cbc73f0b321e443cc8397026e04cc3ce93730af64b9c4df837b141222e43a987b724d61fcc55c88b70efd1fce0dd918906162ab23dbc35f0f361e742d785ab0b4e16640aa9109213606b43f987fd075a1feca1f80590f6e071c5028a3713e24222502c81d231221c457547b796422bdc1478ee7140a39fa39fc9bf0f221e741bd8a0911721d4c1af817b0f3216bc2d587810b321cfc3aa8c6718ca1edc884909b05621fcc7748f3517320a3c40e8b208f6f287c93587b7156e2ae409488028f6f171c0dd802116ce206c094904116e223fc48485eb11ce21b44bf819b0f6e0224338844b1a062d425c8c1bb157926fe3c88b11137e1cfc3aa87910f3a0dec50488b90ea60d7c2d793f3161a426c40e8b90937f26f44df8a090f321e442d78599072e04cc09b93f314862fe60aa815721112ede1478b2097332c441478b248ea71e7445c8a090f220dec599879d16062cdc39b8365038a06ec40e8a550ea62aba504ca090b5e22e43ce8a8514fe2a4c4068a8f23122a048848b8b8c0229b2504ca7f11722a4c39b879d150a0d645048a450f220dec3cc859917164dcc1cb8a8f0eaa46625c5ca09148a29fc3ce8a850f2222e45c5828f15b12e2e53f8a93150a0d641bd92991dd528265048a8e9587049c5464a0982ce22e43ce85af15262a1453f91891502442437348b98f222a545618bf902aa16bc5048b990f221e7459c835706f62fe45db87990f361e049ae82b1164e0a3c7738b8b07020eb47cb88b915f92e2e5fc8b8b15852fe63c88b750f222f760dd8abe95872f740e28bf917ba1e440db8ac297f316bc5f2d109061d2f763c88a64976f2edc3fe87910b5e29945ee909b157d2f763c881bb16e92ede0e2879116e92e663c88b1297231fcc79a47538b5e1e643cd87910f3a166484d81550fe60eb40d68f35287e1d543a98eb30a1a15ec31494091c9e3c747988f2d043e513c98548b9940a22e25c7c49f08010e5e2bd8396971716bc84d4acb849209447464a098fe606ba502c257049636b4a1f8e9a9403058406781b49273142ca48491b8742448a310c621297a31fa3d4c30d0dcd1e9e2d385511002191201bc039006e2f823b9c5050a9e151421393ae8c43113c63c450f90de1922087c10f17f1107e30b86310c9100fe43f901f007d043e5cc8c390c42043c20f8772821f30e43108b990066143c44089130c2e043c3d48c350f4e30fc31686490dd630ec11f87728f5318845cc80330a1e2204489810f01fa2edc11f8c3b286230723d3cc390c422e643d380f517b91e9e3878c390c4203b45cc91970f4e1dce07d8bb68c432e64019850f10fe210c426810f043224e461a8621187e1ea43878b990806107c5db87730882026c0368bdd020e45323b9cb99081a30cc20f84030a0a154c2a294d917ca05c40b48a088c432e6401986170a1e21fc4218881122624e461a8839021e086431687a90ee630ec48d86eb0f4a49243104939881e1ea6031804f18391e9e0878219088211bc7ac8c328ee71414201840d186611b49d746219886169c28485050b2a19240ee8403081a3104619862915961d443ab846d299d143e08782191a76185c61c441f8a0a44c2087c10f083e18845cc803318721dcc92681e11102244c49c8c1d18722e6420f86210066143c92681e110ee3fec7e0824510fe210c027810f05161ea45db87a70a5d24e637495228f5303b4084952100c51e9e115822718761f346164741845614ba287c10f1872143c3d38939186a1ea44138c3b021e1c3461f86530df21dcc20f86210fca14bca868c2d0e8221dc440891112261afc25f86489273043c38b87a9905a043a3d3c7a7021d143e087850f0f4f1c4c41647738c6230723a0d46128fa2f945db871d85be547a287cc3b083e2dd43d68c2d021e30e431081cb0b4e14242828551105a209c3868c3f1016194c31692cb18520b0c38e87410be221dc2874741940a1cd4500450f883e1884a8e81e0821f310c087850f0c8b52bc9c18b728a1f043c2878c2d1886107c39685a70b4a1424282854f0b2a1e943ec87a70dd21c2c81c8715187e30d42558c390c5a1dcc3d487e718624b2c61487411ffa24e4322840308124ebc61947a996ca2e3c25c8b908f4f043c9008c42821f143c6168c43083e188439685a70a1215442ca8805259630a4161810f0f4a1f64a9581e1187221f43b98ffd0e81043e20f850f185a14242d38551100a4b2c61482c318861e9c5cc92d727b60b7c43b8be5114a043a3d3c41f0512169c2a88801100a09a4621854f0a8a0a2c385870f187630d461c8b99084e1e9c3b9840f1715193620693168a1f310c20f872d0f52143c2d3859506a61f7493e8c428a1f310c297950d0a0a089c5db900d186654ac2d3841f0aa2200440282690e160a2c61c87730c99107e6209453283a54cc61685050a9e15142878c35187214bc1138bb7201a30cc20f840905c6) (q (ReplayFast.packedGroup 6 0x135c2628b4115d22d6a2c8c6a101563ef42778b9916b610ac79e448da4fa4c2c93c8b4f263e05ec58f8891159a4934188837d02aa16ec2e88b6d0a5e1e149ae8af5070651bc0fa9339118623145b788c716d615bc0e385e3146231647598ea518561fe42c889271d5e12345ad4891963e05ec98f93fb1d6a22449aec281140d224629789db06222bd499c8b6f104622449f853398eca0cf275ac80d263e14bc9fd89db163e055418881c70bc228c4278828115ea31641c181f51d6a3aa41d8889191220dda98fc1c7050e28c298bc38716dd4c2e0dd8ab6a0d718240164f9986b64ce2566c35f16d9260e1c58b6e928f2b344c1946e91234fc41ba86750e921d343c885db028e1a5c2e6906b128e22442a88d091f3210dc33785b1030a083a97bcb6f102e2daa979c383264d49f693e8a8ca5d713140838f66a4fb49f459852e7a13616bc01b52d7903220da93ed27d03764b5ca708ab6a5af4b5c2918ab6a5af4b5c2dd8b1f15ea2adc5b48b6b23b64bac9734c2586e63092975c7630ade0e4435a9179096a135c2628b4110662d6a973c24116dd4b5e1448a06a5ab12cc1de52b38d7a506282cc0a320b14a9e2ae90d6a5330dbc10385e8a4fb2a3493cc1c514b9494609685e8a49b2db440e8b6aa3f32db440f8b68a3b72da44108b6a922f1e740c385dd074a43e448b8f9ea38b47148ed8e47045a34fa8edc229045635ca8e2cd8b1cd2089c793505f80b2153c2d884a529190f2e82f83ca9587177415982af279a1ca49e947b78f6e2b0c52251a396062c4c1af8a7ea3432c545868817162146668d98435222d465e366892781a213ac25789270b5a504a8a6cb3b1666205c59b51319dce47ca892d41528c91dc628291cb27791c863ff87210ee1305e5f08bfd058a305a891c0332209445e008801b016d44160278631234143de2a4854b0c7143563cb834e9b5b0f046d65089877e0f0425583bca07301ec10a4f898b7a3e227fec5cb0f261d1c3ee4dad877e36b41de4fd7804a4aca774c5ab246241ca773c023002a02da74dc505294939fe2ff876f263d36b627584ac90cf04a482088670f0d340e00e80110289320e09485c125aa410263fc0d5238d31f60b88121033531e626683c508b131de0bd8761102e0cf2633c17b0ec20cf2632c17b06793166107943b010a06b219ec78b03ea0e2c19e9148988715bc2f14c418b9614c24dfc0e5121e10e44df4c3f8d2e02d223ec015023a11f261dc023002a02ba61cc01323f130d615882af0c0a008c10a4c338b2616843ec4c2d8db21dac9ec47998f321c844054c298b5e166c8d14c278f064bac3f54c258f2e308e2e6910497d715bc83c4be389de1a842414bab8d42173497b4ba9917e0d7ca394ba38afa42425c9d44b2859235e05484e501a2042a310c7610ade45b42c291da8c37190c26d87028077186c01d88d70d0d06f662c8621039206f455c4a6984264a4c108818b0b6127f611589fc8713045ca21837102890e161c2838907060e3c557438987122ab2523ca4714d2389c1128d3894d308ac10f8d50948f35fc729821d1d6d04be7bf812e8f5f08443d78212922f1544a15484fa5e606d2423c69d090d210639292ca8ee705841d391228c43494462c460f874a445a101c6eb24f100ee30d803b078d078e375891683270204072403790161c3440240078ac20a2431080070206041c01b81e302062e4c0838047175e05a40c98773179a2e4c5e3842717961be42078a688327040c5c98047175e05a40838bc707a22f2c2078a56806f040c083819302e1001e3108561020e040c00380370327011c0f1403782e200dc2ca8103020e16942429245021e01c422080ed03262e5410e809b10963f3c42c8ba88327165408181070b4a121407681e3006e4914087807108820f44101804f032600dc0388beb17c22fb410e840f0136442c7eb419382d2064c04c94c31095080e5f18c23184a05a40c9840f148d001e3108561020e040c0f1804702e2001c0838773020e080c307816903262912307cbef08a22faa101cba308a22eaa003c5610206188408381e3008e05c40098289000e1b9c0678a890406183c10e810e8c1f16a43738193032e06bc5f483292a09080e0c98be0800f001c0838505084e0f742fa82830055001e081810703c600bc076810f00e2026c4238fe1000d078e2139124800f03b4083810f0ee6040c616807103c62e545d580390136212c4278fcf1072001a0f1c0ed021e041c0818c2d0ee601c4018809b1096213c7e788411072078c6048427040630320f1c0ed0a0a001c0f18c268407103c61441e3809e018c69d84030c1e0f72003c2030c3a0c64188800703c530b63b982430a5d2f1610e822117fd2e7e2f992a6967b092c5754621820e15845cf8ba318e6040c2d28595090210843108c3316792bbe038821d039d18860838561173e2e8c6398289178a040c2d28595090210842828621185a2bbc6198b4295df041c5d18aef1867103463e4aef95de30c69f58ab095df041c06880cf15de2cfc35b8c8305064e72616cb69078a2d125cfc56105122f1408181070b4a16542408421185230b45cf840f18ed30b608381030b4a1654240844f16a6040c08385a50b2a120426b8b50978b040c08385a50b2a12042108bc717262f142058c29967a2d0c2688b44983b176c2ec86e29733) (ReplayFast.packedGroup 6 0x53361c88c278b8e309a495c74b1255213e2ee884ea51705841d5876d2515531e13e8a1ea98709e450f54bd8af605c224cc5730931440e2e6869722b2160453a912d0fc13e761b986991f3936b61de80d11b5a440a834c381281d1dce2ee8c3b23ee472c3b9491b830e246a104c2092755035606a823683db07b483486c0a81b0c2c1d848b3a4425032012c025116547de05a85c923ed52d68048133208d4ee61719008a73f172480d4ee9a7724e7c89541fb8f1e07ec192422f8f064dda0f2c095045d05460f28150845f19ec11742f7905a5464373415182a20bda320c6411dd141ee2b4873520f552be1c0903491df132432188ee9f9317040948fc8a54f10d495354ab886a1e2487845579f6a155a0d0c78b0341475684491d48e4318d4390517d8be645f2101c6110405211e2e6884697c702ac5f148fb806a23ea9bdc61526f527f603689fc91072074441536d820e4db27c9c6f31f254c7e3ce931e90b300cc42c52e38b824b8a34ac57b0d29416e2cf905a9fa71b2436286cd077a183242ac26b020e3f4a399c3b70e650eee1dd8854a1cf206487345578aae084a9d6c5bf275952960b794d68197156406553658bb24d920d0c387034107a6a8f81e8a94701cca6342018c2e08027c9c2511f252b9e2ec8ae6824f049c7e441e38c5a078aa50c2e120351dbe3b78768a1c7411c21340b19efe02c2172c23705ca23323b4c55b0ed2438aa49c48f04ae5422a48c3ad0da91dce2d78772a91b52ec7fa81b2891b05641d3848c90e71a5c276932510e5516e2bd81391f411e262ec876f0f114c9621c8237079a13b4099945aa19310b486452d5928a1a0a89fd3250e2a44fa8e4c823239122de1df83c125a91b5645b86d4a8e70dd47c687b0a8df0354963546d81a24e1a7d9cfb306921832893d127270d432625b90c88d2b04dc34a53cf8d6e4f3aa25c8a727b13e46a258f90a54f0e8407092a7095919960c383a12926246a0edc1db0cc9430e7d990c281ab04cc09b80d4a0d7055444785dd030e1e5ca1481570b6241ac21f54658266047aa2bc4ad0779514e7f886a4a87f15340d652538b3616bc929542d8afa456aa15c5a9036950a6068947a91971734465541d81c220529c2c3a7270941ee83d8516a11f0fa425b88f1211d0f6e2e68f8f07b611faa0ac37523494e362e687911a9a1f7c3ee868f271a5192182c16107561db416b8304a82743e49ae876b1f6d500e3b683ab28da00da9f5d5190e1a545a9e9c6270845474606891d112054ebe1d6939523560ef463f5395875a175c070855f03654e463e6882ca6471db41d585ce8f37201c3cd943e90134c8c49245cf9012173c405538392ea1a44684535d874a3e7a9a6d0f926470e942af90d6a63f0e940c38350a593118c23985b08bff17fc96448a78db60ef445353179fa20c6297ace890dee3a2a973c0bd24654b2630286e0a3f303448a1495f81a2257a8edc0d10365446635b92f4a147166c84d4d0b95ba03740164b69904654622c8c59116d130ae21684bb0b8a1ad42ea817b21de1e2c6154a078d6e02f4a5a45918b222daa500c0c900b520560aa94aa8b9f1e4441645918b9e2dbc40a8b670b2215bc8f4891d10f628040dd8af5156e4b5c8778b1f0a462cc2500cb670b22173c5b788150ade47a448e887b2232280450394e1281e342c59845cf8b9e44645b391db21462bd498591f9140d49f61d291b8a3f305542c8856f23d2247447884d10f22090459891f9163e49e644c924d850614ba8fcc3ab11da06cc35780bb01a246545ad50a396ce446450094e9140d28069858b66922f12eca8586b723f1173e5b690a322322d9c41685910ade47a4220891d123e173c43d88312a162cc49858155122e2dbc3b0916721b642bc5ad86b50702533457a416382c228040678163293e24ba4b2c70112a62554478883112ca12528f0c5d30ec6190c2608ba507d2259c96488f123c147e69128978a23349e45b350a396d62da440d8b6ca01715dc02e900a91df0fa4a014899812a0d6c33d81f5045e226444d88bd11de3f349794ee981263fb2615c989131a239447b934c88771d9421d49dda65213e24edc5970b561f724c1c095272924f6271915924323ba246bc42b17312316a5190ee9123136c49e4591951a0abe93e8b4f24f24c2c15788c502aa16ec4ed89dd16d230ac2c8852f13060eac3c891db16d623b40e3856f0d5e28c444880c5221206cc2f1949f11ae02ec48e8b4121462d6a4c1cb6922322dbc0e3878b146252e457a8983294243ba615cc2b1d6b44242d7882d03e130ae5b691f916d22dbc503889129722bd435a888316d516462c8815507561a840e39109036628c42d680ab020e2e622c8cb6922322dbc2c8891d10f643bc57a83a7281e281a2c8c5bb15e2071c5a08591146123161579279261649f498f93fb0a5e231461583ab0eda4b9a615cb6d0f0a05ec9918b6f26ba2bd44c1946f1f2a26243f69237038e1abc5ad8927146123160bd943525ee2dbc9ae8af5067a1d845b54209841219ba246d1ab01aa06ca157d30b24f249f45a7848d18564fec58f815506222da429791db038e28c44488eb529d22bd462c88c503ea0c4415c828f06ee50a475482af020e515a75ac5bb262e2dbc3c58765130a15bc5b54c2b8506281a566c58b0f1e3fb40a883f1121523161868b0a9123)))) (q (q (ReplayFast.packedGroup 6 0x25c10e844f1d6618949228f351e5a36eca19883f108a21e446a891328be4dec39e864b0c623a3a425c06f089635eca90871519f6393c27e80ed1e5a191c10c821d0d523acc5c29533150d191e019926f10b1112e084823f016901be79886471af601bc7928451151101be3238d7b19f600c47988a8f1c9e08ac225806f147e041c6dd89ff2a451d067e7947c8897191c6bd844b1e61191e79887410212040c7928dbb19f6393c3238219043e3acc03d91ff016e3ccc02288fb1e391d0679880b51c9e08cc759821919f6191c0198f25138a21dc43f8fe110861d046dd804d06da3ccc38784fd080654a23a0c0b50432393c4e288771fc23fec1198eb326da3ccc0048e8e8e131c2488646c38dd6497a323ce4f19f6271444089131e5a50c474744f79c9e35ec67d80310c4e100c04b844f9c9e33ec10c821d24063acc7999245170a36ec3748f2d0c2e18b4a19919d0c91112e727822b19f600c4201844b1e4a3cb442c887f109a548c6dd936d1e661bac91f444b9c9e08ac30e8cfb006203f4228809f10963f3c69d439581fe3c9204bd5211e5a216404b887e830310241e341118812113c30a8fd880df1ba467d8a3d1e4a1c3c799806f091613dc143874080df194c796862d0c2233ec5478c6918da393c11589c5231e541c91f887710fe22042db844b245615b420389111226247449086bf0d86191c43d87610f064cf41ca88dd11ce04440378180947b03f42289535051228f2a90c07100da54847594a3f89fa3c9407e8451147e135c51e51018c4e4402a9ac40f1e5954ce90c93668e831d04727552b81f635ea04bc84d01f6025aa91c06d01de025aa90d2451b7544de2509136a94f2d445b383c5168529c653c8a71150951de5428a97070e2a02951c59b0b320eb4951542f817a2a2a9e2ca8514f20e0c5405367a89e3cb2951d0fd100946fe7968cfb1c9e3a3c30b9247237e107a5dbcbb7166529c60fa852e94df29c4539864314dd481e9038e4ea27308746bd510f94f22a141c58a968ea71d4c5ba4eeb95261cd45464d0b8b861ed2436c58720291d4e3a98b508f671d843c187b28d672cdc0108aae8bd717049b389090bd621b44bf819b0b1e4cca1b9c42d0d6612ec1b947fb94ba1cd453145f995762ea4559457596622cdc39a8b3886e7175447288f3131251dc24841a1961a0dcc685910f0342059c0918dfd02821da4a1793c50ff61cfc6358c6f04322ddc4f292a31262010c82c91b5283e045408c8b431c9e3bac53b85750586147c3a58b73061e44e4a55891516ba17e41448b70a54708646bd809516a24a8c3478e4f043a09f41098eb2a5473cc41158e4ea21f443c8c5c2891055443ea1781a08ed32c340d0876916e941ee04a8d74a02f372c6fc822b1a593fe68c58ab29a1706840b3837304320ddc6858fe78a461b9a685d01703411dce1c8911a83432ddc1b98a5f0342533c0aa8b0d16e653ac5b392211ff1068650f8b0d16ee41ec8878a5f02aa28cc3b98b5113ca27845bb857b0b9606840c3909b035a4884a70852307022bdc59087651a0a2d7468581331f5a3f9a0d0cb0d166605ec0d0877ea21f0dcc10c8773016a2d4404a8b7506fe19f46bd92a31ae91dce3b98ab9221e00845b9510f8ee6287a875c4e5086a443c4bb477396ee1dcc586907b96ce53ac5b9477394be2ddc1b986950ee63fe658689e513c22dcc3b08ff9166605ec0d08c651642123457b4ff982aa3fe23b9c3730432297c2bd907b0b9a2ddc5b9876121d61dcca709521051543ae519808d043215ec34a8155294e173441590eb0d2e2d0c53a8b5d0986548c1bb94e10e2e1c3457b86bd1b0d1dce519808d161a27944f0821916660ddc0bd81a118ca35ec590877315ed548634b8a33011a14142ee82190f2e4bc48fb8439086e351c6c9821f1aba09fc109507ba0f6533e7ce8ab8a0f72ddc5ba85c7161a533c5b3812920f62dcaa67ca5f16ea2c344f289e116ee5484a67879eaa43297c1b98b77104e5482a53c5dd23ee292ca5355238e2e35c2a90ca33011a1a542bd81550bba08641bf8b75161a35ec8fb8a4b0b5e06d4a67c381299d547e08c91f296af547c33c867b16ad547e5bd867d16a554765a283c516a54f2e046809514594a5e7258d77043a3aba86ec67d1b250dce1b98f9d96e618060ce86008163141405843738a5e0a0ca17837295e73e7435a86b315e53e765af86bd15f11de607091b88ed32ddc86e8b7286e7297c9e5852f15722c341b98b771666466c3bf472189ce1da49a2437396e62ddc3b08b0d06e63f245b343738a46061c2ee87971d36172c2bd850528d62bdc1b9815516ee2c841c8877916e220ac35a87dd1e223ccc37187210947128c2b0477996e62c84a358af70722061c2ee87971d36172c1b9815513ca27847ce872d24424bbc3bc8b431f5a4c9409982dd1a164a5c1a7477982aa4bbc2e592210af6061c3b089e513c2100c2b9877912ce21ec3f786bd16ba05f4a82cd0b02663f9a682c6bd097a02f468254d78a460c3a9e5d4d72a0a4f2aa86c785105d4f2e55c8a5f161a2ddc599919b164227944f08b75104e2dcc39b93cb091b0554910848caa0b535c55c94e114bd535ea6b94d916ea2bdc5868b7716660e2ca67d4cf16e553662918ab8a9af2dd457b8b0d16422ddc2e383912236262441882990e6e2dcaa67c737184d) (q (ReplayFast.packedGroup 6 0xcc2d89105080610346b7846b07ba258c2908519202e0b2c173817102d2282a0c0c041050a14bc13f86e9238a4904ab081810e1e36e4ab5840f220a00cc0188d3683034f44029948324de194c6fa81ec8287355c020c2850a5e09fc37480b50882050c61e929303be3ee443a8719008a11cc27188af1c7a0604aa191372a721b040208db48d83094c12b8f0f18c649d20c0d565194e095c71e4143850a14bc374818104fe050c7938ead1b6e18c41248fc51446223446786c10e1e3c8407b8cf48d833c9c31886e91e5e195c3608df58fca30520a1d53b0e1e0a14297827f0dd246746fa8143224603dc511553b850a02d413f8acb2a764fc460a42a9855251c2ab7c44109f655b62018f589c8b3aa46d98e45054b0a9443b89c4aad755ac6b880ef1b6555ae07e80f71a4155a604f95679b6609247545565aa6e077c67b5563821209ac25088aeaac332ec1158c988fcf194c3f3825503d9557e0e38a34aabb0864057555b838e28e2aacc04f10a9541ea838d2101ea3262aabd0fb0fbd555612a825329064a949e85553820232623f1c5990fc543ee2cc90faa25f071c5b8507b96ae41ea5acc59b225d06d60aa81b496ab2d645a8881716a9554651b8a3b102e28caaa7c3ad143d286e50d8394aa9b219443a866a830302d42208a4b2a6e01140c0554b891e03dc5174ee589f6217427e4e839dca357c1158e348f373a343cd8e8304b2369aaa4d5491e4e1bb479455498de21bdc79755479d0e3aa41258f22aa8b551479086f71e3d551637d86fd1e4d54e660f8bff18a2316c020c40d008133bea9c8cee9ba70444aa284d91ba5551659f84c71685460e668918319ed54ee5658e3c830348fc54f953b248218c420681809d5f392c10f8eaeaa873c6474282571b6155066788c9901e6329aa9fcf2f1d160954786553d98da3a1a0a1c143197554ee7708f169b5f54e478a8cef881e33ba126c24d1b5d54e6204840b19e5490630886171c9148fe9208f26a2472a7c91f8f6f2a6a092430b8cd101ee103c891424d849a369c1238da8849b094c1268e7aaa6f32ec67a8143843e334208ac11502da050a6d7cdaf1d06092475255359c4a386c1248d9aaa6737d4790552981ea03e400255239d4a390410f8f0caa0f03c407d8ca69fb33f646a454b79aee35241258d4e8f373e7c3cd53d19b6e34841158d9aa5db390478692b5845635b2937cfd9226e08ac79782571b6d497e40093ff28452a7e54f8e8aa483391c10f8eaaa47f36dc8cecd9b043e36a28c7c617256a21628c1c24b199545168c191451d1a091c75751839d4a3c3c1258e82a28b09541278e7aa26f392c12b8d9aa08735241158e1a9fb335dc12b8d209aaf090c6ab4f939e4236e6722822b1ae12b2e5658e8d1cf609446d34acb9f262b2c1258db89f273abc12b8da89dc3390c10f8ea69beb3aa410f8e4498db3c8c12b8db2953f386c10f8e7a953308641084a3f9dc239141608df494374ed45b9881b16e927fe2ee94b6927742cc0da41ed8c6607b22c4ca170b12286a437c5510b4e200242ac03100c521269768b428d072a4c547881d1529015e040826d00ad191e0e48a8e89ef2a3c54a8813152d0f863299492872b4ed45b840099fc20022088ca39146e2074519409f8bc22dc2001c003018501063118041078e21bc20f409d8c3a49044e2409988060f82035c06b19f501be32e870b046a09949aa8a690f2e1e74a5886a480d7393c035806f1d1e027479280991d66027c6bd821d13fe3cb204fc04f0066110423d8f1d0c46102c1e388db108a0404031409980d60444922826522d236ec04c8d7a813b393c035806f088211b423a8f1d1af6188c04e8eb3043a13dc8c19246813b01ac03784751af6491404c8dba80d7393c03781111e623cb42878d7b007208ac220947d10fe213427b809d013e3acc035806d04ca1b946dd83950c6b09943878855226e526c31a90f88a1f393c0ef8eb30caa087c67d81eb8c22110442c887f1102407c41c93e70d063c7437c846f1e49077e1328669089d060628793e68223191c799806f1c9e04447968e8f03be36ec9228eb3043a35ec23a847b03023c9478e901f0de6102449d841e83bf393c7968e8f0c8e3ccc037844124ba221442488d5030235eca90803903d5060630b844108ea11ec7928f1d0082060204ccf2d00de110467d80ef0132103ca27846d1e490446727864700de1104796861703be3acc0888d7b147b13dc8c1923c8223110423a847b02223c924ffc06f0882216443f884d203e13dc9f389fe83bf393c79686170c8e3ccc03792451b763a3c92e888510f2077c91e89ff9e3a11ec6bd484b881e52fa323c64704323ccc798865300de1104727861d045635ec7478f2d0dd6025e04b846f10963c94a498dba90970114139409799f6025c78e46479e623cb4799806f0882080c4a18fcf1c9e216467d44f78072410a227c233228904469e88f1c813300c403694332216026204bd44f27ce21bc361406f9e5a33ec04b8f2509ee35ec07e806f2a42393c20781110c8e3c74313844e89ef025c7928cfb1c9e00cc037823f016a03b40818dbb009a13dc2018f2d0846018c0228627107a02dc901891100f63ccc7c98eb289ef01bc11f80b5012e3c9467d8a8f2a6a2a642688289153d025e67d8e4f006601bc2258d7b1096100c27b8f1d0c46) (ReplayFast.packedGroup 6 0x7ac90043c18e1600321dfc3bf0782515a0f5c00d0e160062059d245116e198c0e98d0923da4ffc2f24019801a00640e98663016608d492288b710de176c20381eb0bca09843ce93ff140a221c534854b0ab6342450d85cd11f2189c21284f52a7a18d44ad8b70880f0a240068019046a02cc203828b04c207aa203c019001a491445b82350166198c0e98715227e09fc9498e3d24be12bca9e854b0ab634249cd8dd287bf198c1ef935481674804322800d0032491434c852f0cc609fc227858901663f621efc79714d109d60e494708167191494d8697012a2d5200fc9e113e220744fa401980320a24141827d140a14bc5658103020e4a5c1ef9212803302cc50d80b304ea0a2c5028acb0d1252dc20391450d0a21bc006879112ea1a84348869f0a961d9c3b584f909fa006436092cf003e4d9490d91108d8328d407d91828d1309d4059800d047e0a2a203c4072a8d09d6059827504ce07ac342c0b3240118d637e86f51e5117be0878bc5177d09d613a80b32a9e48022f3c0251f1e02d2059c00d04fe02cc142852f0e2a484c2c48407296d162660a8e3d137244fa059c285001a1c5413f80b32a8e30fc0888101230502ce60a8e3d0d2e02cc89f4519a0fe25d2287ce471ae60874755444b9c823a9410e8d6c883f11d422544118d3e4e0a203c5e101fe28ca1efc6f5013d0e560b386e6854b08ac6bd41b7836e0302138c1a31551090e0e38a36840706ec55d420187162dda0f7d56b2a8107ae80e8a1a812f004495f400d801a33ec00680971af63cb40358e8f1e62393c115947d0a5e22041428283048620e448981ef286236ec79282711e661bac101808f1469025e0068f3119f63cb47478e4f012e1bac37c8f331e4a077c287936d1d660a946dd4097812e07ac75981df04663ccc32982011b76040ca7e420184ae524ca84820115f23c94245840304fa13ea0f5ccfb043e1954152852f237e07ac6dd828307e6513a04bc61105120a1405a84410a1e3ccc32980968683135c51941efa8fa21fc421884d045600cc4fe81ef1e490a9610f82a4867f1a142f3868883db095c32981ec85e7157c4ab42ef8b6249d404286e4852f071453041cd8376071455d948f14c1050e0e28a0c808320043378d08801b0034745804102860a0c821852e8083003497a804116e2050c08485e11d0d050e006804125ea050a095c12b146901060068e8b050a14bc821828504fe0a240068e891842307c05a80412526077c03d8fb9187a1c64aa6804509da11cc71e8e85199649d4206879b10910106142852f153e003600680ed051209f41418041039a5514aa48109020e47fc8fd9549183a4a4c29791c527a21bdc0298c5f1aea392467a8031140a5554976833924ea3a0c9008a1b2a32172c3738167061a017c61c883f202e21e4a4441cd80820034141852f05122dc40e68297020e17847c94297801a01040e6828904fa0a0c0768af90a5e471493795550cd247fc8fd92ed002602141a092410a5e2ed4949829718be35d467a8a6900624414201840f081a3c8478b846b07be3a6c548907b16a50a5e920852f176a4a4cab082ef045600c45ff910514d2100c207840d1b720a5c72142efa48214bc5da9293177e34dc5348033220a100c207840d1b7235bc14bc46b07be3a6c5ab41cd851209f457c8b71020604240ef85e118d9010600680412a8a04246ab4041801a355c144827d15f2040c0849568801b010400681cd2a8a552414b82718c6a09c214bd54904ca0a2c10c81df2a8a0a5c7938d751b6e39249208039247a21fc426884303de33d214bd54904ca0a2c10c81df2a8a1bdc6da8d731c8e51f401c887f109a210c67981ef80da03bca19809b0806110427e40418082355a0eec791234907360068142813b09246a740418082003404e8e4902865514aa4810509424db4a738f1709f6110410c956c813b0034020809d0dee050e02b8a348257071c548409d9e4e48fc723809d2a8a5524082936d094255bc78a409d8a5e09dc755865515f2092c7948cf3013a027c220936d1e3d010600680411b6e3ab4793824900a6490409595452402286c502879104ee1f7c23980b48257050c57c4041801a0104027812b0dee18c4308814305162be410c9535138a463c440944912260e543c8809f0c9246947228181880613f20a1c24504ee0bcc05a9449072a1e44816412ba47e3aac6da82a51c8d010667986310081015e8978a90808354dc6689021194d00360a1828500820034793805729be4a9413f8d75025654fc50f935d18c2317c9499275005617d438c852f0dd23924920803919ea03ec8828403081a3c5c23593cb07ba172c27b412b8a5e288c71e8a11011a21d453d40579b6e35d4142852f04fe1ba47249241007233d40778a23220a49bc207870f1e41003613f8285028601043748181254a1c64a6f8311005619442fa80811f6a4a94949852f039a47145da94830c624904ab0804f0fce4bb402b8339067e3a0c50f935d0a3203ec69b8bbd17822efc01985b10b661624a2f887710fa21fc4408ffb114a216c48981ef001a077420f82ed05de17bc14b8411081a101c02e883512164a6c0bc886311fe04ac0cd458985720b041618d2d1af214948d74519a4822ed428c822b00622ffc88285b108061034721846b07ba4f2c2e585888a3349045da8d37177e))) (q (ReplayFast.packedGroup 6 0x27f2128c2f70a5e2bf412881c5038e283417b924c84a3071c3c2881d0b720d4c128945b0d820c2458f873510064ccc09089812012231c4838b191e824e9457883c3163639345914251838e1e1440e85b90ade0d4c3b18b410702516c59e85bf02f60abc2c88af5232e2d6c9a884b9226a247429d88bd11e24894192825127752d063b1881d06a6426c2cd94a1167a16fc1438590967b1d8c40e8b4a95fb2bf45a0830d16792d061d68bbf152a2d04a07955a977f0bdc2979299075a0d4c5a0940f2136166c2d794a11fe61d745df8bc1950a071c5144bbf903a2d2c0e38bbd8b7e2a325a5c5bf14612d0657f80cf028709d40a18a1295ff0eb457f4b3d95fa0eb4a3880cf15ff06c40d985af0abe3fca57ec2f7298614ba569c1c7144d09ee13d852e9597282c16f8de502d2337253dccd502d23772508c82d2a31282e8fe8c590abe497a47ac72d273e23d233ec67d012a171c2f1891f11d620c47e6918093fb15a439a90130a25237e09c857b05c2237a17bc30d04320df417b93eb0dcd0bde10c82f706f9256e068895f0aba06ca4abc7631f9125265918b190c862c92485c42d10d123160f8830e916f1cf454648a5878a159c1f48ee890df0f142de886e90d3171404a91f10cf621a220ac3c50ace023c20a94a901ea423c474459590221652438c09121b921be1f489488b7f1cd42df91531fde470a407c80f184d15062a0877a836f13dc0db8a9290c742c488d8b2490b71e2c192485584ce0a2a0dbca97036e2a32424c5d515a5026e35b91e080d701ac04d438d871a0e2c554483595e6540a3fec1090515179e2f392631651179e94685e687e720c41f9472ba54a46e237ac02114d91b6652c82e514ad1b061848a268d0b46ac63f46358f1623122f3d26d155917963b190828b2b19dc685457f85fe0c3a25ec4d50cf6545220ac5bd082910a651c84291461127e5338a6514ba10a63c190b108520fce2df93328683324c650821f192908fe5e78afa846b2ad456086bd1551073e5a08b4b168e2d240dbc5bf0e6a15a480c40c395f62bfc57e8af50b7e15a43d9406b80d6087c10e8d8e80bf017c69280fd1b85026e7698d59045638ba035ce6f044a350a02fc0f701de361a006c4d11459000e00c8cfb001a000c076805f1b7601ac79293e501fa108c6bd847b07e501ae00c800d19f6000c20f952a80bf00640db800c80070064727801919f6003400192451d1e026c4388f3324ca222c421805f1e4a013c759803300d6018c1a08a348137006402f8f2519f6013c001800d1e5a103c0618a351466539c2688219047e35eca9080310136442c42a40c3803200349228eb31c9e01ae1418103227214ba02fc01919f6003400192451d6601ac20f81071af628cca9085bb1e5a017c7998b3d039e513c23693ca80bf041c51a84b5017619c435784a126da539c51786a112ca28e2001c0191d1e006467d8dbb009a3cb40618f3324ba017c12b888b1e4a210c429840f091e000c03140c3803236ec67d800d01863c9424f8eb3046a09940ef810b0515127e2078631009a00647e2888b1086393c0198062818700646dd806b18de31ac006841f1af65484061824504a609247888eb30bca08d4037852f051611c404a8b85273a2d4431394b109d206eca27934d156106de07b80ef1e4a107c6bd40c3803233ec077804f001a3f04575888b0806513c429846d0186122c27a405f80320034035841f1af600c4077952104ae013c932888b1086214c0db805e878336bc36043bf8366287a181ce4b1b36094471241ef84a23a9a0f5cda9043a366a0b2c6351931027601a937a803712f42698b5c803300641e08a1b0032003400d823f013a040ca73409d801a00640f5801b02ca0efc11f8791013a0a2c36c8269100a1d9c2f3409d801a00640f5801b02ca077c13e809d088211ec0f78e871e3e1cac678864d1e2507be2f08b710dfa3dbc57b409d801a00640f58165047e077c9018627140a3dbc04e872a82cb08fc084847509f21b6c145401b803200340f7801b02ca0a2c350936d0f36067e37a80ff2aa50596006801b248a0a0c083852f242617843428b708037006c3fe409d8dfa108c6778b448037042c14180ed03de07ac2ed800d0032006c9ce84410b9a11b4502809d02ca01bc8fd8c5b17363144928839524710596141852f01da3dbca9a86350072087473d8ea7009e103491d93e680370a0c0f781eb0f22006400684e5093e13a490186250fba166c502801b049a20140d891ff23f6008c1a587a92605006e0f581ef0a5e003400c92030f2218943ee85cb0b361654313845d0bb61ffc0cf91ff23f64b4400d802324a20ce40b2830d18720b2c9f941658afe05920cfca051ede212441a830d033e1584a438303069d067e2a681ad27e6216c5a894a715722a3c5b38b731b62067c433485b904221365c88a9290932dc40e6c1cd152120d63f388210c862d0a3fed5070f3507be0f587910032003436d827d04d609a43cd88050a96156c0f784f909f611b421247e796e6298c0e28a928f3728d45198821146d1caeab38e8685df3a9c6ed85111d610aa62ed87fd05dd09d613a82a88deb35c407d8cf0813b35245df8d2100de0272360cf1f19e210347894689a0e61cac7c646858dfa143a31accd1043a32ea2c4cd491ae632643268d6e880f3aac10e8e4683d7) (q (ReplayFast.packedGroup 6 0x2ba459640c3861a030c13e8142825747a409540c3861a030a2fcc1c7145255446338a36867b319431a876116f1030e0a1828901561b9c0a180c3067a17e40e28a9306e20dd454b85bf14e229e45de8821159602ac5de81c515262a041b8814306ea14bc37393910f9e41b416a88bb0db22a2433d8de102d2336236cc821038a26a44d686c11516131435b91e1150e13bc53d46c1886a13949ea91b320b117e6533828901560dc41ba85bf14c6294c3b18a55149a0e0c2b78a4502f616ec29781f506a62984410825d14b21f9c2f1891d117a4c9c0fd878d104202ac52285bb1346267c1ba837120da48248b586130c8618ec52b84ef0be23774714887728c10976268889884b7097412d86b70176450c52d45bf8f2217747e58a0b18b2083c04287cf13750cf606180ab02860dd429786e706e20d4c3f283b113aa16fc0e2910f150a29e45388a8105120cf22dfc5bf14a90cf63f28bbd10321ad499c8eb902e64cbc37140c38dce030c19e81c525162a5a19ed28b14cd030e05581430dce05840e783750a5e0dc41a987e50f1616fc0e2910f14f229c494d8a930ec20cf40b981ad017603440618a8a8b7f29345228c7714c510a65308a4d148a206431a40ab885202ac18694708b2b1abc35e892716b910a6186814301570a2405543f38f06204c0e29087149a294c1c8911b1312263c41888c72302489c52c922b097e10a452d42938f06204c81a852307020a4c43181c713122a4c1f98a8c8aef29143fd8a63149a5334529442981a2257c2ae92ee86fb1c34493436fa136099c0d6436b94da180454942df898e2d32149c429146d09466ae822b1c65030e35e88a1246d02ae0558b7504a202ac0618b7684f30a4c38f40c38156030c12892a1299d030e0558b7101860554055836b04f2030c0558811151e0c1c590838717520b7c46f8b5084f309e410c930506f90dae40880c30156094457b86b506d609e45478b73036e08ba1b5caf706220e2c16f830929420ec485142df951e2d9c86f8b7284f314bc1b78b32836f4edc4bc40c381562a3c0558b7104a24a840618b3306de061c297822f12f221ec0db8b21270a2dcc57b86b521b506de117897910f61e0c41b911b0fd22bdc1c0877916b9030e055825125420c441be8a5f16e21e0c1a9947104f22bdc877838b16e6262486f857710622d9c2ca8b5105ca3f945a140ab818602ac94240c384a202ac5c180ab16f602ac12892a101860b7c59c8a952ab6516ca3d9429017606da16fc0ab24fe02ac54a41b796da51a45b140c3815609449508a950b7649fcaad8b7f0ec21e2c128835328b60b7c5a484d70c86487c99e9069018502ae0db8309015506de0db8bbd14c10a6659b857528ea2caa0dbc0ab036e0c240e7c6e70a464fba0dbc0ab0612073c05585b906a606dc5228a63037615bc524836b14b2071c50694b90fce4cf452641b7862209440e78783015616e41a9857106d606dc0e286e703922a4c5448a130ec20b94a5c8a87221e487a0dbc1c5036d073e055825106122a5c0e28a66825729644018a56815704ac05582512542073c42692bd0532180455642998ade1e0c2dc8353167a0dbc29786790f6a25e44c08601143e21ec4638b8d21da4b5c8f486af156a3fe455441cf97021804560412b8622094405585e7254216e41a986e724aa218c4c48831053221343008aad14da23d42fc40ab839e094495085b90b7e04ac36080ab0f062c5c5408a53164a1d842b786d915a504ae2dc8b7916fa298459a87610ade1e0c09586d9a06a50a416f838107262612055c5bf039e094495085b906a61b043c180ab06fa14bc33c87b512f2260443d88c70fd24b5c88d83810db215bc2f191e909ba40d44838a0c8db3298c5b0941d15f502ae0e785bf06a60dbc52a8b37150a071c514945b0b2215d405546c18b720d4c54b8a6716760dbc2978679038e28eca70947b28520b7c05d839316ca20d44b245bf9682073c12892a1177a15c42dc83530b7e1e0c360836f0a5e19e43da8979130221ec46387e925ae07142f191e9151629e454484b5254d16fe0e28a96839f2d2c12892a1039e16e41a98a8114a62ca4592856f05be516c4a487b30b21073e5a58251039e2de45be8a61152224045df41cf96961e1412892a10b720d4c2df83870eca22fc90f89891062418436c82df28b6073a36cc25106a6298c36c849e8b7f0d4c5c08a9714ce1d8c2df8bbfa8b616425dec1c515212d2e1888b4b04320df25a5c52f050607240e28a12968307145404b3d950a2c6e0dd8aae95fb387474a822b1a9527f60ea81d3263e271a40fc1c7132d09461868250903b207c40e49178ff206c2483c7e714b12076961921d25811f9e26b84c50fce295a401c1c70bc6283426287e795d2296a128c2510fcd1b060e28a8485ef0a1c50d4251861a094417b852f050651c2226c17b0f0a171c48b425185ee09442978a95038e28e42268287276911360dd8abf038a299416f8b4906122c9c3b182f70a5e16ec2268b7b0a77135c321916a889b071c1438a3885bf0b7c80442518f520bdc297836f04a22a1422694110ec620741a9945b1779113612882f7148a07249268a1284a30bdc297836f04a24fb417b852f06de0d4c0e38a290612516c58b8575166202ae3b1881d0b7215bc83c93ad202237244b484b5089a193c4188b2d0156) (ReplayFast.packedGroup 6 0xbb64168002835705540d6930f1f5d030e061814282fb14140d5412b9f2253da061c0c302fa0e5c095880d118904ae09580c3061d04ae0e2817d075605842bb812b23b6296a095ca63093e15bc2dd817d286a2984095891f0c9e410452e891d11e2030c1cb88ed0756058426281b30d5e02ec176849714b246d41f48a568aef05f41d5876d01860e5c0f880371059127e06181c5149d11f6297837706c20062224c37b0032468c1b2842986ae2ce2007c00f0d721aec7fb417d851205f21f9c56f20ed073e39b880e82fb07140618a4f14ce20d40be81cf14a6466c4098a54839f52e40beca61106a299c2dd8a4d02fa294c41b898f118e11f4095417d906a073c0be8a54839f0c440e7437d86be2dfa061c1430506030a176c0bb01a2465452d42a194464cf451d417d8b76298c5338a61149a15bca2c812b95e204aa061c07502fa030c40692510a5e01d4061801906b64fb2061c1c502fa01d412e817d018614bc03a8a5506b60bb481e882327e20a8452c8c3d288d0bb62978a5502fa030c53281c7141a0bb4529837d149a033c57f437d82f6071c50687850b764bcc1c188c3117a4cd4463897919621cb43fd9197244e48b452d42ed82fa500c06142a194aa3e64526417d82fa0714531881714cd096e6d6899a82fb096c40981c504b6298c53382ed149a0a8452980c3134a26840c38075028605f452c843b14b6249c36386cb06fa4eac8aa417d87221d842b780750b9a1a5c0be912114b61cb435e84490fdd0bb65338a4d04b60a84529839114c614bc53282ed06ce203c0a1872d07e50a861ce82a085db14bc532836714ce298c24f88490aed096e12d80c30502050a14bc35b2299096e0e280c30a5e01d45268a5514ce0d6c361878b071600647ca89890fda48dc3578a5b124e050a061c0c3038a09f452841b78b362b12061c075018620440db80c300ea096c12ec3a50e55096e44a882b25f2200a061c52f00ea030c00c835b166a208459b40c3852e071421481b70a5e01d42dd8a4d14aa298c0fa835b14a215bc1838a53070609740618a590fce178c48e88bd25e60c7c2c5825b0f623aca12dc28d14c615bc2f1891d113a24842e68763134a26843c885d10cce3f8c12d82ed2412237439683e70c721f844968f8e836f01d441681b724a20a5c0e28075105a14bc3f48a1b0b76293452a8a6503ea05ec4a38eb3070227520dbc52f038a06da424c381054106de5308a4d14c6299453386b5036e08ba214c4290a5d20d6530881914cd200e0e285bb14c229345298a6714ba4b5c3b286b50722159440147e986ce1fa2409d0870285204640692512401200e4c79179118e135c0954429838a10a452a47e986b62ce223ec56f14c50a860c3807508fa403c150914e8f6700641b3852e8e57545c39585e88f6304b450547a1897651e225bc4b711491de637488348e8b1bcc42542a984de0aa228cc8230a31159e2b390548e3f20848014325864a219213cc075205507a603a81e882ff05fc13c46c38f1652b2345c4b710dd09d607682748cb31844361422f902208ba310d199012d16fe03a830e8b2b01d43d8447d80ea225a1bcc07506f10f9603a8cfe85cf01d4173437f80ea0dfa1bbc07506ed0dee03a837a87b711ec88043bb8ba62b321d3d14120d50dd62f983da86e3008c23e43498d2a4c9219ec69510e50c960a3893c82c70e9c0b142e58f420d220edc93903b50b8626d900a85ab155482f403b88a600ea108c8170c41030e4ea8ea48033203400c407580ea030c547413b8b9a3f2c9aa813a83cb208c3e986930d16449209dc211041e30f404284870bea004c74d83e28157157ca43880480eb0c3406194710512030c0558a5f28e21b9c03a879106e22ccc0bd83750a5e27844f2835316e207941d680cf0d0a4e54a5c8b73036606c45ae8b210abe166c866880b101a1abc8f08b430276527c5b38b51024a12ec48541e58156030c5b88a5f06e22ccc0bd83750a5e0d4c57b81f505aa0b845a885c5012a079444d886b03360484092900716cd0b8616a840301560dc40618b3315ee01d4373947114be0dd42df852f03ea4a2c59080ed05720b945b3812520da0b846e38de3195e00cc9ed938f1bad0b5605580c300ea1b9c1b883750a5e2ccc57b928b16422dc45a182d516a2133444c42d581560dd406180750dce51c41b885bf064a2d9c2e5874f13c2279483682d511b214c445d85490a9a0f644478a0100590c9605580c31686297c1ba852f06e22ccc57b81f516e204945b9864320da377a0fbc12102e101d618680750156030c5bb833d16421d941b88b33070e0dd429786e728e250143c583e5295901d618680ab01862dc45bb833d16421d941b88b33070e1e2c0bd83750a5e277c4f187a506a60ae4a388a5f02962dcc9009161117e457c03a8fa9131218ec31f82951f2a1d140fb832480eb04942b585c109fe0e1c3c585d502f6277c45f884913120a8c7ca864f11ca47c40cd832506464a74971842b0cb201d45a88089052a0f0c30f85cd09020eec8b2433d81560dc40618b3316ee0dd42978b730ec20cf4184878b0dce51c4a5c8af7295a0e2c1f2c59507c90cf606180ab16e62ddc1b88b3306ea14bc1a99201067a180457b8ab929720c24a38425f817a097a214c42914cd18d631a84d716551b664f4882113e118d626284d1165e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb606482a1850e08da088c0c9046e0444141c0c9046e0a0c3cd4243a402032211bc31106ee4fec00c4111850e554206bc1c70221032606b881f038e177406180c901ae0e2c12182ed046e0d242be83110b76266c5128a2d0542289c8c4876323360a3c51c8a3b0b960e5c8e4882301620ddc34c94210e5a50dc8b68d6b08a23c12150c0d70bba030c064838b04860bb411b8349145a266c282856f0afa05542dd909507de28e41e994350e4228ec51784b926a20a84490946f122a4df429643ef81ae08dc51282ed0a0a090c2b7838b018616ec7f48981118e4d44517907707ea517451d43498afa0cf427685c9079a23341a48481154e47948fb4237838e0bb41c580c3027208dc5d380750a1a090c2b780d7019205ec2dd8a39145a0d7c3c2872b0aee289c39687632036165c1f78929145e44d425c8c690e2e31521f7ca2714721e142e8882714760fbc6348387131246f441893bf11c90bb612180d70d760bb40e3837d8f6228c2176c6bb0486035c064843105da50d40e3817b0b7617445188a25147628b427f835702524104641878b170e23fc22388e685db0df4176443184860e2c06b80c9088213b41578431286a1a5c0e384ff02f616ec2e88a2514760d5c8208c830f1623fc04488d711cd10c622082af0ade071c51c950d14490e2e06b881f038e0e2c12186bb01ae032418880c302aa16ec4cd8a25144e162c8cd91890ec615ec51d8a39072e208c8e480e906ee1a64a10872d210245b42ad8d09096a4384218438b838e030c31e857b0a0a05541c583ab291a4b321c5c0d70c7a030c4cd848d14461aec5128357145615ec2828243019205ec18881550bba16ec51d82a10f161d842fc838b096a132c21891490a5e28b421a8add245e262434a85c90d3612143b782a31f2a02242b08f9703360ff41468121208918f612186bb01ae03240e3858b8ade05ec5128a2b14620d5c641933f2a1a04a40448a2d14722e1c2e6869714ea10c22bbc0c3144e469c3b1894088634a54983424381ae090a1ddd00902664b740aa922108610df61cb83ab0eda00da176c31106f6162c98d8755104e3cd206bc2890193035caaf80d713da27a435d8b0f06fa030c0aa85dd111e15dc591919b12ae2df42c885050af61e7c7d08381024222cc06481570b5a0eec3f382ec87770ff42b087ff09650bb65a28763051e0d5c4f589e70ade05ec2dd839316be178c8b6916b123a247c39d87310c7a22d445e82a3115a338c654831f03360b3c0a6807100720eea06bc1c702f60df417686b90aee1fb42dd856f0186035c2f1891f0546248448a873306ae1fd44188fe9115a247443d88bd133226544cb8a2d144e0fbc51c828f0ec641e42e5916b0e5a1cec3988ad70c7614b4090819b0f0e0b3c0498d3b275e21dc51185f1070607ea3fac56f119a1cb483c8ad28fdb15dc35c86bb06fa16440e387b1944a255c51347338d721aec0e38a2481af137400682370d2a04cc06b46b985da1aec1be856f02f6030c0aa85dd0b76223c804849f02420ef42bb86b90b221b2c2f1891f05461ccc8b6872d119a1ec43f389d305061e1c29747e7a01204cc0aa9221093e0ef4218c88f08611ec6804813302aa488424f83bd111e26f421847338eba1d8c8c689c311651b2e26884c513ae432c5a646b986fa1aec1768577018640240908155093e15f42b785bb064613142f18b87123a247c58088f110f6193c45f8515162a0f0ca74842508462b941f384ef0d6e444c58343239612255c58e42ed8d760df42b780c30b760bb493985e312421b2c32186b90b2215ec19185cb27811ae61be82ed0b7615bc93985e3123e193c35d904114850c8e188837b0b1620b479642ed8d760df42b7817b018605542dd888f05da15dc35c85910af648842e590991f42048439985e3123a247c49088b5117a0a8c45689152782272c4e789d1139a2c1458c802d0f3e0d5c83c87310e760a3c3b1804b0702066c16782f506460bc418f877d007205343c7863100e23fb2399c4b507264ba426b843513a2273480046b986fa1aec2bb856f0b76143435c85e3123e2484327891520822c0483a8b048d73030c25a839325d2034421a84af12be152435c42ed86220dec2c582ec81af265c262800d01ae28bc06e8fa481af12d426e84c5001a4b4c517802d01ae3e92006c4dd00191cae18480c28d97071c51546c79fc6256a1bec37d048508263b587671f1a1e4403a941518461fd410446c3898e2d7a2c5c31106ae468a1f7ca3b117e289a1bec311018605542dd888f06fa162ca74879113e227cc5bc8afb07de2c9435d8b1106ae0a3c3618b47201215f409088a9093e2d8435b86c716d614143cf9221296a27fc3fb87ff1e0d1b1e2b2828f070613142f1891d123e22d445e88f1115a193c178831f059e145412481f5256e3d62361c28f06ae0e0c2dd8af1123a22f418f81f524991aee18680c2886300b48238a0087df030ca748afb13e627bc4f881550b760eac18488ed036603143cf8b110d5e02ec068802f16d62d842b28129098a178c48e891f11e2193c9198497232645dc28a843107d20fbc39946b982aa18dc7fa81ad03063e848f98d03171e042a2c5c37d0622030c2dd882b16f22e043c58577164a538c8cd8765070e2c4490f8075168e4ee40db45778616030a24fc0d129e10df6188837b06fa) (ReplayFast.packedGroup 6 0x3542dd81c70ade27244e386e9016a28a4595879f245a0eac4908b17122a501c83c8b390e5a208c33a8fc281af035406480c301ae1aec0fb943504822cdc5988b1712ae2c0a0fbc6bb0002032459d8b8116de2c544ab85231651035e061815501ae327c0fb425b8ab624920fbc00113f207da06bc0c9178203242ba837b16722cc40008b3b166e03540619197165e0c3458187550252255c1b29063162e17ac79a84b5097252ec8848089165a1c1c5ac40d5818e030c0aa8c9f018e032459a8bc101922cdc410856f139227f406185bb0c6a178c490891501aa1e7c1d58b170ec62e843f38b2a81ab16ec0648b370ade208431a85e3123e193c0618b3120820c3458140c7838e20ac900800116fa032459d80c314760a0ca3d94e116ca1b8c3bc92ea816b271c59a83bb145100060e38001102e1f949d082892aa100060e3825b016a030c00082990b76035c06380d508820bdc51b856f052650b4517429388764d4425c86bd2a26289a06ac0d505ee28b206ac33d22fe265a063c5cb15ae141c2be80c7052603541dd8133144628dc46c86d10ec21cb451784b922d9035e05a80010fca030c06b89f5201204e44de83f313e1096e0e380b50a0a030c0008299030e1f940aa85dd0b760abc12282ed0f2e172c74d825b088220ac17b8a35146e003435a856f0ec20a841c090d7109e3d9c24e84f885ef172c56b850521320e9a12dc7e504b615f40aa882b05ee28b44e9815685ef061c2ee87971d361f940be84370872518c3718af30a5e084c73a8ed9043a3654a4091f685db0abc12280b500020a643f280c301ae27d441486030c12265c4f486df28521b2c3bc8f6713ae13bc8b389d2855f02d4061800105321f9406381f70b962b5c283829302664022149c0c7030e05545fc891b1445035628380c702ae288c51680d51029031ea7089b8816b071c1574029843202d2000c1c705321f940618155052600a4a0e942904b6265c0fb800125de030ca148187132e031c2e5857b02aa4884a8240298532030c0aa85bb077a0bb43cb82f7002e00a44eb89cd0cca12fc916947b1372247405d92b285ef0a641768797077a061c3f280c30bba16ec0008e9b02ae28dc2158a2b145e1d8491694b3123a288c478931d10290bb614c87e50186035c4eb89cd13ea12fc1f4903528f653843c18381017642ec4dc42938532061c3f280c30bba0bb4a0e94291446265c5158a3524e61ad40fb800105261e5c513817d1d36403c27e905b10563d9a176c2990fca030c0aa85bb077a0e4c176879705ee005c01489d7139a27a4332922d28f61de4a88891c85ef0abc14c80c307261f941de882b02ae28ac51a84fb26d628da176c3930fca030c0aa85bb01ae275c4e689e913ea48b456d891c855f1f940004299838e032459b87610ade271c3f289c9018605542dd8a2900021e7c1c08299093e0eec5978b35268618d48bc4299966e1d84595853b05122cd2088c3fd261d000606186bb055e0444a148000822328dc291837c8003030c14c840302ce16ec81a852329c240241c0811102421594144882b15e61b8c68c8001107e2354176876522f21fbc4c4864f0a2a45dc30f80351f0a4cc41e342ed964a53ac5804299818616eca3d90350a46538405d838102220a64191858d160a255c58c42af81922cdc59894eb16050a8600686b522f10a665928b61168e48d457d4293819228a406185bb15e22474478887b21ce20dc517941d144507de0e380d78192030c06b81f7167627ec121c157147507de06180d703ee538406480c316722cdca2d83f3160507de06b80c304b607dc1218157146e28e42b786bb20ee2892140d4f90691090e06480c302aa2ce451490cb0776127c5968b3522ce2cba0fbc25b0186035c32285bb03ee061c0ab8a371472288c515856f0ec21e0ca598a2f0486031c51684cb295e2612121ca3524e61ad44414157830e05544478157116507de12d80d70192030c514940d0f3d035e06480c301ae07dc06480c30486538459c8a29166e2cc4a0790090702048444442438186538406485bb14520a0412140d78c8a032406180d716762e045b785231652255c1868b1481af030c06b829301ae030c088829916fe0c342918b1312ae2c9a14cc0c305422624327883105310446291811085331e0c061856522960a6206bc0c901862cdc598830d0ade035a149d4291472030ca148a371462030c1499035032a0e0444442a1a06a148c1c08862853333341868b1085072ceca148a3a84870a6459a41f7a9c22cea0a3c4cb2455044657a8b1f055e10ec5ad40d79672452c58140c9819208dc06b86d9050e207a06bc1c70486032418880d7089204444068397018615ec07485cb046e0a0c34c919128421d1c7e98975028e07dc80490291f0d07de12180c9101a0c4406b8449018604442bd839701d20a0c11b869928421d1c7e9897503e240f436e8287133634243288a370ade288c5138995133228942e591910e5a051c150875d07020d4c0aa85bb145607dc147817b05a222ac45888ad116a22f4435896905ea0bc40a88ca9063e066c3bd814d03ce1e340fc864085430a1c51641478d32051c118804081af0444064823701862e9c06b8ba705ed090e0648243038e5542121c0c90542090a088c1c701920c4435d844905060444a1a82ed146e28c45129163144d)) (q (ReplayFast.packedGroup 6 0x86404b43df84320f7a51bc2192ac507760ee852e94630864874470984321c223b8c2190ee128b6929852e91f323e42974a298432514a208c4110a5d221e10c8886944f46942974a2584324ef250cc2192261285610c8ee6941b08647eb462184321882505c219222d27fe10c8b9e93f708649b0412f843204ba005c219001527e610c8a6893ef3ef429749f597c614ba4f9cbab0a5d27be10c8c3a86e308641b849ed843230d23d7c2190f5d275610c89d493d70864a4a49e7843230f24f2c21929bd22be10c88ae8aaf08642ab49d984324e724ebc219221909e610c827884e7086413949d38432530219dc2190675274610c94e6939f518c297437984320de24e6c2192909272ea35852e825b0864096466b843219aa4e4c2192845271e10c943a93870864949460b8432182a4dec21926a9117610c845c8bf708642fd489b913614ba050c0a10a5d26ee10c9216937308648fd49b3843247f24d6c21923fd269610c92a49347086452549a18432427a498c219126100ae10c802a91a32344297499f84323f2a4cdc2191f6926667d1852e909b213429746918d2214ba11ec23d0a5d08ee11d852e847308e429740ad815a14ba119c2330a5d08c6118852e814b0294297420f8432083a145c21905150a16142852e8d53086435446ab84321aaa05bc219016d085610c821484270864109469f8d3e14ba352c2190d490dfe10c837e86ef08641bb427784ee14ba103c2070a5d029e053852e932f308c29746a18d4214ba4cac42b0b56417422d4985a1d21c7461c85c91efd26060b48df892f3040c8dc496580323aca4afc3a91f6102be04b80af112e01ec1a6461f9522187c55d49498fca20aa4a3d47f005925062c88aa3154a190c54e493d81520312004cffb001124ee00c8f308d774aac0f043ef8d760fba06cc6bb01b10cf635d833c925f1aec9e4462f8d7618ba141c6bb050506ae35d81aa84131aec10441578d76055a0f2c6bb03c91b0635d86c08d0b1aec34246898d761a2228cc6bb0a31010635d804092571aec87549298d7627fa493c6bb1275246e35d892a92171aec86149078d765242480c6bb1f6523e635d947291eb1aeca5543758d760dd2280c6bb0a01239e35d938c88231aec20841638d76058a46fc6bb20b11b5635d86d491af1aec83748c58d764722461c6bb275522ce35d90b281971aec065443d8d7610f2033c6bb00cd229635d915691431aec8f746cf8d761b3a44dc6bb26e1028635d80a082bb1aec0ae48998d7643c244bc6bb2049031635d80c4912b1aec8e348898d7641fa439c6bb20a521be35d907290db1aec68448638d763e3a426c6bb1f19183635d860c805b1aec0164251a58a4aec10f82508fdb1fb47598d5d044e38ca425c72d20c921264248e6904363b32424c229044638aa3f3cf930fce08a41168d3c906b04f40a08047119120a687a920083430ae40d0436386c62a5240fd1ff1aad205632282a4871b0e349fb8ac087270e4c5a18b5d09822dc20a1c14328e1204e93993e5146520464168f9e901f46ac29182b3263d200e73b821d1b2d1fee8dc89d9034e3e2a3face2f044e35623f6c7ed043644e23f6ce4f0442351a152c2a51c9e351c1168e72854b1fb41528f308fdb08a41138d928fcf39841138d848f631034575469b8c621a6a3cfc79f1b8d1e363c68e308f3f37441128d288f1b39c41128d448f0f302460585b08edf377410f8dce8d331a64297463d93c218f43b4c00113511cc60e981d50e611d7614283768e7730a429747338e2a355a398c18721a91cae4fb8e191ba91ca6612852e87171d941c547278be6478a2ccc59923751c8635d81d31f8d1bbe586800127e51b7e3cb94228dbb0a9c9b987290fc11b669058f2c8da3089c71546cb81ca056a0d0c36103411aee4f289ad00024a7a35cc56d23cd1a6e0d194a28d2b49ec57646658ade4b92328cb710cf62d42320d4670c8239cc1118e328c83086c1148ed68c7b26a44d981bb13c118d63658541a8162d4229cc5390a8118ae0dd8f9c8c07180c30fc00116e1180e55d81bb16e10f5e3a583d70c5517e62e5938a8bd713242618b448b17177450f4577961a15d61ab8b328ad70d841aa8a848a771e444154507957a12769348a92891b1bac3778f5e8903028c21c8b9888fb00040d040c3a536030c8d0445197722fea224d2b11835111e60d92af17ad10ee1118d98886310c468e822d1b4110c611482271a450ff604092931f6a16c20edc1db0dc1073e1b281ce87f7172492543f382ea413a1ded127077a13a484442b1a86e2b2415843ef8b964e021d3ca19000229021c5c3911a090df6436821686931364915433d867a15741fe892e867b23e425985ad12750c8e31b903085ef16dc8b642ed914e202a157c5b524110a863b18299904214ea149c0191e590a1e6ca81991c2d07fe25684af07f607fa141cd0921e9090e2b5851683ef1c9c9b441118032068206fc3650ed1035e26284dd1429035672082c11db9030e06180188193037c08840c386c214ba000c1c70192030c120800101aa0a2451d40c98d7602d406a80c9160611f41438a28816b000406180c9016a035c0e38155193e0a0a06bc1c7077a02d406180d70002055464f89f9048502d606a800101922cec05a8b2f0d9a249c5e040b58d7603240008b3b072e2c0c59b80c301ae) (q (ReplayFast.packedGroup 6 0x8b41148d3898134ad47204815904e20525fecb17270929c67158a711cd12fee3b085b5102e45b25fcd1b9143d2fa673a8ed9043a36525f3c379100d2f8e71482251a792f761938376979f3c9c3268f16807f391c78a8f2b1bee00fca304bcd80f602da5e2c1090051264e4c98bc517ce0b1c5fe4bc5857a0aec5f040b18bb60e5c058499d806637ba4c9cc4717fe0b045f4435986b20d945424991932626740dd89909327264c4ce800113212efe38589d0977b153c2a293de97730c3c5d5cfe706ed2ea62d48553143e050c0d6931100ee28c25d0c21b17652e465d08e27044e2e425d0c44b04422e425cfcb9f043a08846e54b9f9bb6089c6e34b918896354410d8d38971f306460d85b0971b006479a47f5a52e1fd4110821b1a850b5e16b93729707330410d8cd685970b9c1658b449703372c0b48cba96ff28cc50f40af8f2e02ba5becdc50452368a5bdd1ab0c5e2252550c80b144227224eace531afe089c786402793862754013899b0ff5285e37c86f316d9035e50b80d709922a8221fc0d10c0a10fa50bc0d7142d2de672f82291eb92cae2a9854f0a162caa02dc5490a9a016a5a4cb492a4510ee6d5919d045210ea5b0d53316b72d6c11182291c512d6e762821b1cc11dbe3b78e06945332dc1118cc2887710ec6d541eb83d62d82368c7bd1451143e28786d104422d6a5b7ced31e5e086c7374b6d9b1e3cbc1138e6e96d7317c5e6822718212d8668f8d1d043634825adc21b1a7d2d4e4e192750d592126424923e969b03c407d8caa8d5b270c4e486ad041d1b463688d54969710c49e84b499692088c10d8e529693389c1148eb6968f00045864b458dde29fa5a0c4b9211928f68b790bd18f1257607680288d1719c4345480f92a6257447888c72232160c57846158de618523d9c5f50f651d6e10e8a3c8ccb205c332466d874a203a2fbc1d30cd90d8e1b08362891b1bb424643d78d3a0f5a1bac4c10eb505fe2fb8374829b05340bf41f785fa07da59ec1d50e4a183247ac5d911e91a2634f868886e3142c1b8491b8f22246a1bac01706e9239e03a88e680d310ac0344b3988fe0114aae4b3195da02f45974b2da85e29e2589c36706c22c4a06fc2b901bd2cae02d802c965310242078cd3043632f2593d51b021e317c10f8bfe840b1a8424140738cae01cc1024b2595262c8e5b9899f96222e42336c66d133e270c4368320963f523c50f4b1d82522c6697b8b66962f061c1bb4b0386fe110a2b5c56b16060d6c53f4b07960e04ba10cc21900512c565908001150128ce519800114252c465b9800115252c3e000820296131f642948b078b962862582caad03fa2aba580c523206a0c3a4b1c57b2496258c46c4aff90da4ffa57dc2c3192d1a5628f8754871b0e3434a4af594a61f4c3e6872a95e738cc6f282cd1db50b6e84e872505b64b2c0d74aef872e07c2572ca5300ea2b94a134ae995d22bcc1618ea31ad633b45778e8095e73b6c6cb8e9915de346a574cf0705863dda572cc190586323a56ec4cd16852b266278c1b058632424a8c47112a11cae3958e3f15923c2256dcf451caa0b346ff4ad3a9c2421c0a14aab9556399471c82c51b9d2aae5558ef905823822566ce671c160b0477d4acb9cce3da41668e0a95930b346f84ac59e7e39441618eec95570b0c1668dea955328d45548812946b28d451984d516e128d626984d114692aa655486c30b0200360068b528d8728bc3618a3495532dc45a88581145d2a9e43693d8954b1ba45524a2f945e2d742648a32945f13742628a2e954b505c2628b4c95472dc4a0b8b5290532ae455a84c5157507363088101081e1be4882411fa2660c3a033c11f00ce287a08fc23b06ee0a2408180670c7a1b9c185904922664c3c0e688df0312426408f8327154620344144aa394a6127455b8a9d955a29b44ab8abc893b008424e41cd86ee1944526867b130a2a6c87a832b03992a6e5bc880d0c02187a0afce2b1bbe0b0474f40678c7a08ec0af8029153609fc1bb837f030e173454e8273115e01140334a9d86ee4bbc0aa8142953708ec0af837704760a2ca70814282bf18f411d81030512056c1bb91b925de0e940af898511be19ec530cb5100022a220dfcb71037e298253dca711c5608ac6aa4a71843e089469f495f86f2257a534c1330059299e74c8e2105863a02529c07514a62c32532c4c51611294e529819d14cd294e529800114c9299e03a93f294cb01d453f4a5380ea2aaa500c8b3140200b2096c12d0bd10b9617289f890af215c54747e98fd2294a531c669042529765478b3306be2dd252dc0b5152929660c387d3069b43541a6839d1711295e26b84c51535295645981ac818f2a340638b669133031c2bb81108f6717f421b8898816b02d45ba44f789ee00043d98b748b1b2a3c5498a871516163454b4a53950a0d7454a494b803231aa30ac615081218b44a54a51843a3372526d33b1565292e559933b16a1290e5ba800117b926165488b71018e080a10cc219130902be10c80ae9483086481c481f8432207a36fc2190dbd1ff610c87fc84bb086412e45f98432409a1fec21907f914be2fc852e87df0fbc29740c38432030a11bc219046d24be497852e841308242974a3b843243fa3d9c2190f6504ee10c813a90ab086442a4a3984324fa2344c6890a5d009610c8024812f) (ReplayFast.packedGroup 6 0xcec1938c411cb6144452987b716ce2a3481a930a858b1f243e68a53001609cc46d87bf0f9e0b141668bef1c1a2fc41bb833b064e38041df8cb30212040c206842303622f7a162ca530f921f340058273058a0f1c31e837702861b9c193893c878f294c139837700521b9c1938978858b1f243e68a5300163224643827311b61efc3e782c506760f1a162c7cf0f7e1f343e48c8714a6002c13988db191216c416284671ea9236e1988376878f1f243e68f5514a6002c7b5827300520ddc19390351a2a0424206842317bd0b160b387c90f9a294c3df8c8719123dac0eb81d908824b247b18409078e236c42294fb1a2909ce13982c51e060b0470942c5859a0b0c6f642739ce237441628e3a80171f343df87cf0f92294c38e837704e6312c097800b088203b45c58c65066a421c19d86e702ce267c7348c851cb52e2e3e487cf0f7e1f34139871d14a6312c00580ed025e110403a8c71190205040b38caf133f2e2c1618efd133e3bd25c5cf6b17163d52640c7c90f9e32021c4c075030e507c9258388995f396c73480ed00ea1104640814102ce321691c8cc29903492c2dfcbab0b7d31c61bb87cf0e3a1efc52987cd0f9209cc625800b008601d431e812f12563dfc406833b08de061ca0f8389219631c46618e691cc2103c5d64c7194a61f343e48c7105120e4a638cef705863d8a5efc80d175b1274558427386ee010c38e80752a3e32ac8268331064e147481a833b18e21554642827313a62f7c6408427175a068c2078ab0995701d4a8f924b20992e2e91c8d14933f48e46734817a6d20c2c82646f58dea1be43798e6e8deb39843758e628c5715ac00c45078dd220b2202c6430ae61012058c075119a02c420d8b51011e358a14cc82b053209041bb924c853320b43e787c90c56492c1e1830b101a141c37a80210c3e2ae455685bb0ade1d8c14c8ab1174646d44148ab51566178c48f88eb1f4e025492646f58dea141a315c80d102e294c4cf85910c560c2c54e499f901a2c945c58817905620340ce81550756205c30f8a8f151a267c2da81211f5a0a82654ca450002297a043c18b1efe16c404382509943294c64b91f50b21325e5488821151d32562ed855d0ab6153c1fa930112e929a609b8a68991701d408c832726062012587c00126151e365b88b0f1521182e3c6860b043a08ac76a4c7f8616050a5fec55105c902c646680b094130eac5044be58c022c925f1d3fd143d0b5616a81ac96272ae42688ab295fb04a45b34acf89f653cc27e4abba55a222a53ad1ab0dcd25ce529835315262a3c5428a810ade1d8c147877d12e60b3a504c161278d27ee2c88a8c85432a0454982a1150d22e65298a1f0fa3127454e47998f3237ac1638e388f330af415d8dce86c72c4c1b18a7e8e0f16c45c782cd17e9163645c858d04562f8a36ac6ab043a3b541668de08d57182c1668d2f043e34aa305cd5b043e36422c6cd3d1b0a087c6a9440196fe100407f8101068110061bb8a1f162e0dfc3cb87c900ea148c187909b064e1f3c0df882b04fe523c16a80bb07021c34035871706a6203423e8a5315562bf40b7842714f216341258a751426354a1dfc1bf06fe0ddc3cb8075012e00a429485cd105609fc3868a1f162e4294504900f291e0c3a0dfc377143e2c5c120807517c903660df8aba81930efc17187550a4a0e5c28285db17fa1f440648d571efe010c13e955d04ed03261df82e30eaa14942828acf26be0e5c34a85db17fa18f4312886d0daa0e8c1d483ad061e05b409981370ac2032413e8b7f0d56182c06c80590801182ea83856b04ed100609b813304fa00b420084390502182c13b46aba6be1894355827681933dfca21802d0b620ab406491ce8dab0b8c1df863d0c4a47743cc86d50e0e20b23e8c2e3072e0efc2ed863d0eaa1414292826304c209949cc880b061e156c0998137261e00b4367c0851f7d0efe2ed8bfd0f2209dc13e86cf13f6098c1308265077e202a367c27705c62ff43e887c50d9d27ee6ab8b2713f628c2367c7910c7a1f7c3678625000610f42b54bfd97fa0ddc13b499f94a62a045888a8f22e62a3240bca530b222c444ab8b148fe745343f98001133e205c0dd8ac08fe7294c1a98b2116ee419c14787f298ef00044cf82039042080a5fecbfd29c2531a5fecc7724460b8c1878bfd0dcd31de1bf827698db18f482394a498cf426c50f48539116214c9334c6593ce1b7c172c329065e0cd41724c63944e1a8487d45ed8fea1bc4287456798f217b42b34c598dd2480225bc4b70dda42d25c8ceb1043a35e25afc38128360e12225cb9108950afe5af8cbb198e0afc65c4b5f96be33ac1648cde96bf0aec1618cf8967f00cc7f592469007200c76d45eb8bd62d7c26d8b3e98ab3e7c402865d10d9313e3f087dd11ae20aa509d3cb14252dbea8781bc84472dbc60f8223045238ba335c7970cd51e8e3dd87a2945354dc514822904363362623c7170e261f9a00dc01b16a130fe1148d429427284c0488a88987b2d1461dc309028530d673382271b110dbe0aa836e9853252c60c82291915308e00c8c22954f06d450f43bf8abe0efa106c1d3041a2a9a613ce1d04523a52612c0290032191494d8875052d308e79882931e3a3a3c4b08cfa87ff0ffc9874c21830e287a597c875064a2cba60fceaf16dd27564ea8c099812)))) (q (q (ReplayFast.packedGroup 6 0x48041bb8289048d24f65d78bef04562f82043c00b14a64de43e480869153325c549411f801601d40fe811f21e91cae5aa8095253506965448a93034a2a32112c22511520c2c39548b785a649aa395c00b044a22a40fe86451756488a112c2310016294c1978ac90e560cdc19a807506fe22dc0a085050b960b9411286e6916f0c2c197800b14a62b2419b8335065201d4118830f206a0dfc162827d13863a6c45b40e980160dfc07488b791720efa141c669050522a61188075061e0ca445b88a90016099413f8be7240122de19a832918ce0ca40058289240244cc87a48a986fe0cdc1948075116e198c3eb8887002622a4a1c89f89153176c45448b786fe270c19b83350652002c03a8c331d3630e45318be7115348043e7c28905891f360058a531ad6351c1608d308f93002c5298c4d18320b045fa442985aa15821acc35908522a523dfcf230452398a3adca6516191cfe37a82290c2e1cfc6838c271ec226746e0473f8c2e08a43798b7d1a26013407b8033081e1aea36ac6250d5517b62f687ec8d87008c4e186ad133606242d846ab8cc61a9234dc6e30ef21fd2150ca8f05422a42336cb3706b62a4a30fd13f0bd7208c3ed45e7993a32fa2dfcb3503ea2be22cecd4701f63322075c0eb0215155e2f3947700022c545bb83871665129e0008a94894b17ac5bf44a3937612ba23ec7470e961832202c5050b962d4a1a2c7f90dc5015602a8345055910062d785a30b52166c1a189ea8533085c37291868017002c14c40eb800e153c02c85b1010603aa058c40101fe040457d8c928017002c1bd80b100ea535a200c0ff0202328a1b5cbb714a50b3e3618a2f16e102c6005807506a62034058837b0532055464f847c855f2d7451784968533002c416800b1606287a058c00b101a0dec058824106d502c6413800b8946002c1578b1124461f3c3e48a5300ea0d4c406815506162c5414c847d0002255c4118b670802492c2bd88a907860abc0008a53101a255c5b385050016488c599828f06a601d423e882316e21d8c2ee8277249a2bdc1c180b11686204c32184051dde0f9ca4540b1855e002c519850506a601d4406847d104600045b885dd04761f3c3e488cd16a2135404780b12916358214cc00b055e2c441858b150ec6059c0ce823b0462488c3e48a5300ea0d4c4068a8f150a15bc1478277249a0a1453c93c5146620ac30f84dd053214b409088a9059e129431f8643150e233454491e9123a22d445e82f102a20c7c1258b3f19d21fe467044a58ade359482b8e9f22d63bfc30c85b70eb5128e0a1800b2499114625f8a8a855f002c9268a1e85332a3c5468299055d0b3e0059223150a2a3c3e787c914a60d4c406882315262a442b7845124960c2c5408973051e190c1678a8711620f3446391e9151111465498a8f14a62a348b98ad8887f04a42c844018f9214b44fd435180022a3214cca53116e2c92112c075270a0c3a100c4d115b90736411827f0765025e57b82011665002e1bb8299012e073400587c914a601d41a885450aa615442a7859d0b52001c5d98c0d035a2f64112810f065e0ca460b8c032872068c0238b95084a301c2068ab0877f4c2455b4351812e09f404b84a3012e09f404b82890f7e1f3c930882b06a201d458b931f074a19b4a8b85b12372129c97e435180160a6453d80970f9a20341448a9b093a19ec37c8a4b0b1a13bc5588643157901f629180750c7a0c9c56182b3237224f403e843e85330ddc04b81cd00161efc3e787c90206042414c83272372019c46d80750e3a32aca8f833b0a3a2f6c60281a308010a6604b8103077e010c14c80750c7a1b9ca0f873f14a90a661bb8097077e1c7413e84a30512010c084810301da07343df87cf0f9201d431e8a5302de0a6493083511efe2c1c08b892b29da0e4c5628d9d1c52397c34d8e1c880315546078b97084e2ac42078c0a877f019c00540eb81d61294a6e4097877e1efc1bb82c506562ea40148097143e050c1d094f3121e523a1dfc3bf0f9a10021e3c377064e0b121dfc377048f0ca416241cd8f921f340e683bf133d07de16682c31bb10736005821f06ee07dc0e6832f021e236c00587bf0f9e1f24144806724c20cec65541cd83ee002c123810914a61f2410f81d7078e0b0c7678cdb1d92073473e43c794a6087c0eb8e9f199e3a740e68e78848f09f40fb83770f9e01ec19489bb0aae2a848c541f784fa1f341bb87c9001608ac5298247065e0cc419384510d5616fc14481f6848f1f343e4800b0456294c12383c709470ddc3df87cf05ca176c8c5424797760b0c5e9400b8f9a1efc3e787c914a6091c55d837700160cbc625827d14d60b92005c3771576294c123800b0f9a1f2430584510daa0b0c7508331064e16fc144827d03ef07dc08c87bf0f9e01d40b6816f061620ac9e6949705664bf4251880a9577091c00587cd0f92267a535cc87058631224cfca5306ee0b141938329078f3a84161860a848f002c3e683c7080201d45dc824705330a2414c424786ee40d41e387cd0016291c716880d04fa12744bc82471c3d25e69438a6a878f0ddc3e68e69001635046088c130f7e1f3c1728329048a0b1407690870dce059c6618e1f009e2aec7e042c5943e40d40a1427384921ec2005c7cd0f7e1f3c3e4800b058a294c7388dd11822304c13988db06ee) (q (ReplayFast.packedGroup 6 0x1d8c35b80bf19060fcc2c88499236a2d0a020c07500160ddc0fe830f02de05b4043839719164c7c1bf81210bb601f41a982470faa03243e981bf051205dc502926b04062dc455c8b2102ea0e3c523832b049e141474d874b085601045258651012a21a437e8d8a808301d41cb85db010e18f400582e50f6601044369300849f01f4935800b06ee07f41018b210ec62ae40ba8b7106fe294c4fd8ca110ce190c5258b43192a4f82123c07500160ddc1cb8c8b048e0a240058075072e0ddc6458087263e0dfc529817724d6093ca10860b0e7a27ea127c37f001601d41cb8377191605dc043931f00fa07f4187926b04062ae40ba816f0c7a294c1a987d7049e320c2c8850524965024148832b18a90a462ed863d00163fc480289d715fd093e1bf87d700ea0e5c1bb800b191607f4187824702ee24b40b7816d010e4c7c2ed863d14a60d4c04a8a4b0d3a0b943478c5515fe21b4a25832b2602141408789fb043a22da123c08706ee4c7c50f41d99bc2087469741798512050a0bbc8a900f9047e03e8a0503ea16fc59b8821166503c60aa857e81d3294c0008afc819741e4556407d80fa49340784083a256445435c407d80fa021c00582510106047c03e80cb06fe0ddc3cb80f1010e002c52980750fae1f4c22486e702de12740bb8ae501d209f414492050d4e25e422e8be91fe23dec1958a6715d2095472a4177844a047e1bb80f1001601d484395190a460c3ca14807d01e20a24123408382f20ddc148832700fa032c1bf80f114a61f5c3e98083021646e438a811f0cc21a9c9ac81d902ed047e1bb829106fe0cc43e987d70f2e047a041c37f06ee0a4419887d30fae1e5c08f80f106fe032c3e9905b0106473c06880d306ee0a44193807d01e2021c0058a5315b62bcc5f4849d049e25e2148c37f15ea05e6005807d010e094203ec17900fa021c00582db0522019c76b42db801601f40bc80671ce50a46005807d02f2032c50a8a5300ea087c70a82cd05823dd478282db1712089618586e682f301f40658a0b06fe0ddc3cb808700ea18f4005871d00862c1c44b85930b3e3114646821f171d01f6065837f01e2002c52980750fa601f40f48ac90512117440b407d82f20ddc1bf8af50fa61f5c96c80cb142a03c4529807d03b312741df873d164629ca0bcc37f06ee1f5c3e98af525b24034529800b02f2032c50a80f11eb60424565807d0846102c5d6411f8016294c11282910b61032e1bf83770f2e002c52985cd03b2032c23487d3023e2bd446d8225055a0a463838c8e823f0764065847b06fe1f4c07880a3015217341bb87970016294c38e8cab07122b2415640cb81e2076405180a906fe17341bb87970c7a002c52985290e5a040c19a86e701960ca4197849d02e24c444208ab90af615f4495811f077e0a445588ac102522a2c53984bf17f50cd645992ee865f002c0ec80f106fe0ddc3cb85290206042439680a90b9a18f452980cb28f6127455c83290f922b340b8892b0af615f41df8291156204a4228432986ee03c40ec837f0f2e002c294810328f61cb405185cd0c7a048438e829107ae1d1c534852725b6167c2d683ff12150a46078849d15720ddc00583bf117207f456090cf164909e609e83fb0289076603a80f106ee0dfc0ec82e50016021c12886970d1e1a74148827885cb17343cb863d1196011ca1c892a852309f4078427986fe002c04382510fa611241bb863d048e54640fe8aff10da2b94a93863729aa1b9a123c08700162614371877917d107661bf800b010e09443e981770d2e11242e683770f2e294c57a83310e0e10d423084651596075e211839281e32dfc0eb808700161674078825103b20dfc0eb800b14a61f4c1e3931283b3021c00580fb14a103c60eb800b0b3a08f40ec837b0f4a091c07880ff01f6230468b8cad04f21d044a14279847a002c68b861d010e337432a83190d0211049b68d190dd63442123c23d001616740438ca51aba364c07a81010caa18746938d89138a220441c83190d0211049b68d950dd6363211dcbc11665076650f85dd028605540eb800b0b3a294c03a8311058a488ca8c852329c2061c193832d03b22f5498987cd0eaa4dbc34a85250851076611e8087001603ec66e8d17215a1d0444941d783ae0ddc11d41d78286002c03a81d703b2287c16285dd02aa546429194e1030e0cb45bf82470e3a0864911875526de15ec2e48428848f0cb419380870016294c03a931102e25324964857b159a1d54080922319ba332410f8d1683b3075c0a180750052488c3aa857b143e05540c3948f1ef205c20ebc23b00160dfc0148ba90f2e14a423492f1143d05e60058a53199232d41668d1a82ef021c0058802801f2c4494d800116ee1d844ef89e306ee0554529835320820b4c64188ff03ae07642c7817702f222d443d9305206a148c60a8381162a1fc41488151001d08c65b880011521021e0438230844b002c5298c91171e0b345fb4087810e0ddc13c8224810f0ddc11283770652021c131827d17f1021e4e18377066e0cd4194832f00ea18f41bf87d526b6091c043807b089e17d42fe8605235e54c448091cb0bba156405b8fb925b6149ca964247866e0ca400585db17fa2012043c37706fe1f544e18337066a0cbc5298075048e3a6c17291af042630e4043893d163a4a6a123c00b088e) (ReplayFast.packedGroup 6 0x4dc6db8d7500da3c9c0ba8f0d16a6042c0af813282eb013412981a3298a3f020afc00b19ea3c9c09b8db7029235d4036828901da1fe4797825702be1ec4575848b1e2e100c23584f482df002c00c416d801604dc6db81491aae3a2c02982611e1a099479782451aea01b4076885324c9057e02982572a0105260058e49001633d401981371b6e01340848f2101da09f4926814913763c9c7458ead0c62103c1058fc4826f002c724813719ea040c6ba8031020e03b492689a50293002c7908f271f02103c30b91051d1504de00581031aad04ce005893a823f03ac50f40f18e161c4c40040eb80160972074c00b074625f421e40d980161e6451f40c980161984331865f0f0e032461b8ff08193002c62b40b58016399c792821b1d9502c6005864113760a92055c3592345027e1b380b4806f002c03a8029004a27bc0078a1f0bba00dc38b884916c2050c514840f020228ac1408fdb08460c348248045028900de0058075001e287c3ed8641184a00642f487e8801f09fc005807500f628c416589ef001e00a44f3803709c622bc5fc4037801601d4014807b1336408c51882cb13ce26ec4f7800f0e32209c01b830d27d606f203ec00b257101d60058d5704fe270c5da807500fa275404f89b3041e271c4e480850156205474d8aa7241d02ae89d8b5e813f01f41624037a60600da03ec00b1aae09fc03e820f0672471410985f5133601d45da8143143e0c341d28b45102a0afc81187db080a45ec38b8c47084602c42078a2a80fb002c6ab808501022c7c0a1407580160b2c6ab827f0286287c0aa830d061626847c589ec80d7002c5b58229045a2eca020ce7504523dca007c2f906720adc30282148017027c005807d240201d4007830f0a461d72007c00b00fa2c4494d86450082294c1a9815502e2158c2bd80e91632170439e82d3061646143f9828d2446003c10e815f0fa605b2020c0ab00d608f4005807d0c7a294c020859b02e6045c900929b06ee0dfc349869703161f4c5aa86e7143e05bc9358867077e258c09b84f321c5010603580c90fae1f4c11e800b00fa01d40209201083e1a4c34b8931143207a40b789630aaa109a020c00b0156010413f80c900d61c5406c87cf071a1a5c11e800b00fa2d5414495510122326c0808d7c81b301ac020870b04fe1c5406487d70f861f4c055800b0c7a0ecc1da82ff05560c0446b863921ee287c2aa80ea8083002c02040c980d60dfc11e40ab815601ac11e807516020dda055c06b047a002c03e80750c7a48041bb837f162e03c434b8693073a0e8419687d30fae1cac187800f1632055c4b182d50e2a3f6a035c07d001601ac142920080d7002c035807d02f2480204fca1f001601f4144920080d701f4005920100d6021e1448a1e80d70ddc005807d253600045bb94e115ee2c5ca4785dd0c8a1e5c900808700ea18f414495510432023400783411632040409b81330b1a18bc3878b5d0d7a01aa033c895035a0bfc1d84041a40201f2005c00b0082019c03a8aef0dce01041858067847a01f40058075061e0a1492682771436281491187910156027c03383af22662b1a033c177162a2c44a5e8066813f002c03e8a1b02ee1e6c31e8a5306a6048463b8b2116662dcc1b58b710ec60e0c8b1817b0b2204dc09994210e5a0b4445588b1115a22d445e88f110d625a40dc82f105ea3e5c18f8ab90496092429f85390b0a0abc37b819b0c5e2d32033ca5300022ccc8b18b668083010403a814901b203241bf83790082002c5298ac7100205d4134828b17ba019c0df80870ede0424750811f0f3d019e03e808700ce3a840f2809e823f021c52982c103b208ac10f811e83cb01f40438a530dfa1bec0f28a7080cf01f452980670bc22dc437e8efd1cd207961608e0c837f10fc0bb4175851206fa0b6c08714a60b041158de0823f021c5298d33058234aa06cc37f06f218f406c811f11124a0a08fc04100ea002c1bb81fd061e44cc03a800b06ee07f418780c906fe05dc2c88a53087e03641bc80410bb62b1c40090f906420cac08f931112a1047e0bb87d314a6276424d926b21821cf45f940d980ea03643b6830f008244ca06cc37f0fa603241bc804100fa01d431e800b14a62b1c400811f01b21b5c1bb81fd21f20c9c0bb8a1f061e24b4555843f0b2221cc4318627174649ac39e8e0f1c061bf4a8e415f810e294c6e381f71bc5047e31e8bdd03c90366005837910020dfc56387d30082294c06c837706420c9ca928aab0c6e3f6c1c940d980160dfc03e8379158e1f4c020808714a601d4187895f03fa07c417c811f1556057c37e80d881930dfc1bc804100ea18f40058a530b96032429687d911b214c418793590a9615e49c98ac705f224b4450887313ae0e4c2368aaa8193010403a80c90293152c2af876d02e20c3a064c07d00ea18f41bf874b0e8e002c1bc88011fa6229c5028873158e21041c085cb0a0a01042ed837703fa43e41958177061e3a6c2bd946526020524935820316e22ae45ae817521e6292c21c88a4808301d41cb85db0c7a002c1bb837f00821c7458380c91612532434e8c54819301d41cb85db00820864144837f0192010438e80750c7a0e5c2ed8b070b9a0ddc02182191256022400581fd010e322c98f807d14a60d4c0bb8a0524d6080c5b88ab916422d740ba814f071e))) (q (ReplayFast.packedGroup 6 0x1a8439d81dd00b6355c05680a527fa00f450f88b3035d00f64f08a1f00024a6a019c00b0d421cec0ee805b026601646ab80ad014a4ff422087a502ea00f40198081062a0c740ea8325000502060a181751666287c0da800101c2443a019c00b02ea25947198de51dae0b1c30e829f10fa2204199883906d20cfc34383130ca63a8c76c81d51da21be40c48033010100f600586a100b604cc02c8d5727fa11043d281d912ca38cc6f28ed7007a187414f887f1102407c41c833f0dd228bc0c4846f09f6388c76041d980161e940ec8dfd0056393c18c803d12863f3c81941d982ea0c5411d4175801637fc72a8ebb1e2205d47a1405b80161a846ab93fd0286002c02d81dd026609dca0641bf801618f419241bd95ee000453c419b95ee288c00084c714f906260058ecb1e4a399c7b281751c15016e005805b0d42355c9fe806c82ef0a14415405b80161a846ab8be300160a1409980590d42355c415800b014a02b431e88b327fa1e441d58149132e50dc45d830f125e1e340b88fad00b60374517815f89f60362099c00b0d4204cc39482d921aa061c0af4175a62e0a7a0b6c70d04d20d12099c7970d4217340b6850b031225dc0058d5727fa04cc50f416d80161ca408c816c828b002c6fb86f9005504660058797030e0d3202cc00b0d42355c08c817500b2412c0a28729030e435418582dc828b0a1400580590d4205d46ab8119015a0514825863d125e4ff413b800b0af60f5c31e86a114662c440bb8001152229e4454819b1056443c54b87db07de2244817944d150d066e00584dd00022c443c8830b132e2c5439687470ec62fac0cd916d12ce2a2c2c188f125cd05de00585cd0d421b740a4850d08822ccc547889906ae1e441858997162a40bc1478edf079638d209fc86d0b9d019e00593af06de20ac9704059801605d408c86a11aae05dc171818b0016265c35087db0e2e1664838872904fe4fc405680a5116624bc03381af00b20ec4184949d0a3a04fa0bbc2e302ed066e06e887310b9062e3b489e082ef002c35087db0a76265a0bac00b02db1a840afcbe31aad04ce00e81328233002c08b850b0d42355c05293fd02321e44a79815f143d04ce0ad8133121d057e00e82770d9505265a38a7e8233002c3508d5727fa052408c811721aa287c8d58c7f0761052600586a11aae4ff450f813382b6099c8d541278c2e40fa02ac40100a9047e00587ed110e02144de89c30b9a1e5c5c7822717ae2f541ef4105a78a000458a8af707062cca073c00b19ee33c464c865329a102064938a1e809709fc025405380a607b203ac00b0bd5012e025828500ea047c4f3407580160a1403a804b00321f94374802b0c821c344119249183e2d8442486530c5a28a420786591266244435f848f115e10ea03bc00b153d01d60258075262a00a41424075850a002c02586cd091600643f286e9005601d44e38c1f0c82194c38b8b61109218b435f894d126e19642078a2880eb01dc07593212ab9012e00580191aae09fc14289c3054a1c3438b804b095e12ac4f2808104b65092025c00b050a09fc6ab804b01ce09744f2404b8016006414282a5104601d413f8d5700962a649af806d861a050a025c00b00320a943868809143d00e63fc870d105500ae015813316fd00ce387826b293500ae0058cf5001600ac07d8d748013002c00480331e5d00ae005802b1b6e03d467a402b801600ac0048f2f146e3c840808cf480671c3449d402b801633d40058e4900123cbc099810101ea3c846db806d04d6128443f901f020a475c78b844127ce3c9a004c02b006600e409380088073002c3168f268013002c793800b007200246ab8d75006633d40158e490266185c42c887711023fec4898149231e192c3788403081a3cc478b94cb08d6117c025800b19ea04cc07d83a681c702040d4927506f9012e005813318be3184071804b1d16496c850825505d23c3493a83ae8293002c67a8e4910b221fc421800b001235d467a802b12761c5c74580fb2ab2190c3c64009801600cc67a802b1c92049c036823310ee3ab40048e8a824f002c09989cd127500ce0058e49048a33d401c8e8b24ca221443c81330056098c6ab806d0292223446789131116210c75686570c66099c78680331e620c6c793403380163c5c1db88d510f2013c01981cb101a3c9c30b945f179e103404e85bd121a0194325875f024d0526237813d808a28ea015c00b19ea002c724802b00163c843578f271f02185c8e0402b801639240198f2100721abc7938f810c2e18b42078649126a21e446a945f057200ac75687451d1500ae0058f270266317c630808104c600ac4f2828b138617d430280370e3250940c383fd0f8e1d642868521013a3c5a086c045134501b6005810c8073002c67a800b007236dc7248133027a00a4220814913a63c9c78b93e700da234a0a4c00b1b6e1abc0998f21220e552a09ec00b04663ab41b688931f9e043642c8f268073002c6db800b00723c5c7938d7519ea103408694328073002c7938cf5001600e4086c83d00db3fec92e8e8a8073002c6ba92771302002c7248d7524ee059c077804d007204cc4c8861700da072c0238e8b24ba37bc44282b91232043409e413788061ee2099c00b1d16002c14481332316480479841338016317c9268cf502da05246ab8c6101da) (q (ReplayFast.packedGroup 6 0x35ea0bbc00b1e4905d60058f2c82d3002c67d4167801636ea0afc00b0c82279c15240d58cf200aa01ec26f137900ce00c803d08ea11ec211803300b6002400c80d5007a04343d4847502be0e4c36391f882bf1e34098814580163c7c761821b1cbd04c6588864302332d0c0008a86807b002c08c8009006600f428786e719522c443c68643168607145434119861a016a01ec10d04fa002c019810d09de484c2878009007a1fd4379878c807b002c00c810d09de00cc2118465007a035402d803908960c3418386e725e20412087c00116b903560868019001200cc06a89e913e2002c08787ed10422782087c47508f6108c4f08821016a008426b89b7000226ba06ac00b021a006400480330b9a043c3cb81190fda11d4234847b01aa075c05a4119821e002490095190f52016a087c10d00320024019800b0266215c336810f0fda11d423d8103016a008408c8a910db2108c537815b14ae188446f411980020d6c359410f904222a411b8b3480cf002c033410d80da016a00cc03300120064086810f051620ac36d8a1f0bae156c8a8410f801610d46ab81030212124c514843b220e2d844248039081e2d244ad81a3156104360058019101a355c004805b0066173441587910fc216540868a1f02121b9c5b083930afa04c408788df05c62b42087c9f1004220a2086c00b1aae20ac08681030f1a28a40ad830d195250040b4800b1aae04245b081030bd20ae413e830710920514082873f0ff22d22086ca3301af0c3413a4019801600cc00485cd269248043204009801600cc34b8b271aae1ba402d85cd08821e9400c86410e2e1c345b082231092043406b80090c22194c33f8943128a24dc47e810f006e287c3dd815f08ce0f0432c410f8016355c0768103145210ec20784de821b002c019869700b60064320870d04461c5c5b0827f164e355c9f892710b9a1e5c2ca8f7f220628a411f810d115e2dfc07b843a821b002c0548103004208d4398833481af002c01988570d2e016c00c86410e1a088c13f8d5727e2035c1ad910f152e29e45a486bd039a2a2c8ac8a0f23f2043206bca8500021acc50f401980164fc44068019253653bc14b405b801600cc0168003101a480443a862a802310d49bf4003800600b4008828913090046374805b0021035605492110a9e24aa008c00b00062d1401680330c821fb434b8109020611a405a898502660d8454784d7098a2a1c2498a8a8007002c016801101aa21944c2800b00220354432802d2402002c00880d510ca17343ee902d168a00b401987ed000627bc52c8a1e8007002c00140d5801600cc0088b45005a1e5c3c980d518b219043f687c114ee27bc15a40038006002c1aa8b7f16662cec26e8819016a190423a87ec81ab002c3cb8011168a00b431e803301aa355c320810f064a09fc00c8355165e2dfc5998b3116762bb4263843b0d7a2d8451b822281ab1a5c4c2401180221a5c02d40af8016059407b81ea8023002c0198849143e002c31e80d5015e1c3401980370f7619bc06b822304fe2d845938d570b9a11040af846702ce004400a802f137e046430a856b033607bc21d41678016355c2e68033164e02bc01b87bb0bba3dfcaae415f8bba3dfc59c40d7801610d4918847d220502be0058033051603545b08b45015e4d2c06b810f805a261206bc6f900560d8406b40af801600cc06a8b611aae2d14016863d0b9a129421a847f008a002c1458d57130a1bcc37c8223005609a41aa8361015e2a1206ac71700b501de005802b00ee1934770405b805a20aa01ec00b021e17bc1108ba0805b002c9f880330b9a110402d815f02ce05d4076802d1aae143c0bb803d0bd20524230810708da15ac06a815b02ca1f1456192391e3634d41618e42805b002c02d817527e200cc3c885cd021200b45b093490fc221243c686f90de600ac111856b0ff20d1a0bbc00b00b605d49f8803302be355c01e93f308da035440687c507f61f444fd40d58016000c3f683611151019e1d78385089500f60168175021600f4068806727e500b60ba815f00b600cc0168b44807b002c019868f02ea057c9f8827d01a900b6347863d0d3a21b413e87910bb6028c054810308f62cac156803d2092045c13c802d23e60ffc23e403d8152028c59582ad261e535446f889702b60dc41d783850079035600592130016143c3c683930de64f843fa83f70dc1019e005868f0c7a1a7443693f1006605d40af87910bb6173421a8833236605dc28792130216019c068880d0f8a1e3437987f51fea21cc28494d50a5a250406a849d14dd05de21a80a30152040c90888df165641240ad82ad1256510a0bac0330c7a057c50f800b27e20a2c1d6868502aa06cc4e885cf0ece1dac89988630086355a0afc05b061d04ce005800281ab002c21f8b9f27c5019e00580030fda22a41b08b4480b7002c9f8806700b61e442ed85cd044a17a41d588ed02c228248d5895b1cfe076a033c27d00b7002c3c893f100660a2c1d48ad506162dba02cc00b0f22265c3a4874d04120bb2019c00b0d42355c9fe806d001600cc3c8899727e2016c09980590d42355c05680a527fa18f43c68143143e019c44a8b7b235605240728a2f1faa2b440af403382ee00ca01ec00b007a03546f94081a7fa050a01ec03d1b9a0af471b403d858e37a2019c00b0066) (ReplayFast.packedGroup 6 0x2ccc141c28303ce1e94508428380024fac54242438a462c520fec187074a426c0a141e780022a120bfc3a5030e1e74a79843524fa154428585090b9e18bc43984a102fd04665a18119186106663968584831f20b409941598b36061c4f54153875a43f4405401b8036134c16f414f82b2054c159412da33e1962028c16f07f654643f4403d80a2286c019880d2402286c0288791068210a434780e910da25d456385cd063e07742fb803d055204b43d4953081d3074c0194095981e397c606895080a32c9464b80511042180a049c6d30dae230a045d35d074a0a0c1bd4051992e2d442e289df16e22784049872d143648043c8808b080605bc4068195032e02540f88b152a321d8c5998357161a0f943a68591120e15a457b81050a2e23fc32788b512d20c3452f814b0bca2b7c12182f503ce18fc37e86f7052a01448ba409582de325c0c78b5116e248040458a1b101a2ae43738a1f012a2c840a780e9192e1b9c0b78b3303230d5c089c30d161902560b7880d0225024e64b920102de2034301882101261b9c04a811383fa0c242bb409581261b9c0458a1f192e180c4108ab916a205bc0c78a1b24022034590814f012a03a60748af7071e43cc5d18b5c81d303a4190834b1f0d02564f0880d05b648040b788570d3e1a444368ac727ea0eba049cc970c0620845a8816f032e063c50d92010f22203418f85cb0b2213fc2d982db0ce20ecc04581f12a324a8c599810506ae2c341868b150ec6297c0a1814b12062d7425d842d29ca116c18b89c111d1022e0458c771151022e50d92010f2205bc40689e111520dc404583e5072e172c586849d06c2104436b884c81172dc45b98b430c8615cc5a88201143620345b394a7011619c416d872d1f12241432788e312d2104c29e877a811712dca538b67101a286c1a9837116a222a42e28b7116e62d0c321820113c248040b783990a7e14f41f683eb09ea06640c88093012a022c85f842f022610447a9411396e62d0c2b9851512122dc432189e313be278440686d710960b6c4268f4f0e3624b439c8fed051a044a27acb4316a2065451e44b796ce203450d88a916e22d445a192010f221abc3768801096e28f409081252266297a25bc8a9032e05ba1ccc7430332159a1b8cb51115217145b88b731686190c2b9820116ba10b41f4837116ce529c25b437196862d741f485d309ea22a45b88b730c8615cc5a8820113c2286c900879102de203428283e50b962c3424e835706c231ec599841103fa0dc43578b21157244ac3b1814f0a85090e1cc82428b272ebc1138be0846f065c5d88195175e27e208fc237023e093a2c7c6df22d210a4014423780660f7c08f8236889f270c152850f089e11cc80a458982de05da1e0cd9d04523702005c00b07811616005861e8aff002caab456380161efa2acc00b0d3514ee00585ec8a73002c39941eb801607aa298c00b181114be00587f48a5b002c5c6429380160a4a294c00b1845149600589928a43002c5cf451d8016311a287c00b185113de0059206807f002c01f44e380162e0226fc00b189d131e0058b90897f002c63144a58016205224ec00b2691126e00585888933002c287448f80162db2234c00b145111860058b4a88a3002c3f6444b80162752224c00b142d05960058164888f002c424443f80162d8221ec00b0e7510ee0058a268853002c81644078016252a202c00b13291006005936687ff002c44c40c38016030a096c00b02590fee00584f685df002c17743f38016265a152c00b05490fbe005881e87af002c36e43cb80161f9a1e3c00b0c810efe005852e8563002c15843b580160fba088c00b022106de00581b68767002c4ed43b1801617ba1d4c00b080d0936005824c8607002c181419f8016067a1d3c00b2a0d077600581dc8747002c83843a1801628b21cec00b23890e5e0058ffc871b002c3d743898016183a1c2c00b25c10dfe00588c486f7002c2f4437980163e021bbc00b28a10dc600593a686db002c8d6436b80163df21b4c00b17a10d66005896c86ab002c9f8435380164dd21a7c00b21890d360058bb48697002c90c43478016484a1a2c00b1a690d060058d4c867f002c6a443378016386a199c00b18010cc60058bc2865f002c6b9432d80163172195c00b18b50ca60058e88864f002c7234325801635e218fc00b0fb90c760058d6c8637002c6294319801635ba18ac00b1b610c4e0058f0a861f002c78e430180163a9a17fc00b1e290bc60058e8485db002c78942e580163142171c00b0fc10b6e00587da85ab002c3ef42d3801636ca168c00b1e310b2e0058f22858b002c67b42bf80163ca215ec00b1aed0ad60058f32855f002c74642ad80162ffa155c00b1c950a7e0058e24852f002c69b42918016390a140c00b1aad09e60058cba84df002c696426b801637ea133c00b1abd09760058ee284b7002c617424f801631ba123c00b1db908fe0058cde847b002c5cd423b801631a211bc00b18d508d60058b9c844b002c1a5422380163c7a110c00b19e5087e0058e868433002c6b8420f80163262105c00b19e108260058df68407002c6d341f78016332a0f7c00b1b6907b60058d9a83d3002c69041e580160d3a0edc00b1d5107660058da883af002c73d41d580163aaa0e6c00b1a9d06be0058eb08337002c65341898016))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c3388b411569032e4068a43105a2ae4592856f0dce07f41258119028e0c3449093f30616245439b80ca84971b9c55c81fd285a0c2c55a830d155a12e4a2093f284932c6c5994243952e00045bb41fd96a2298452641f5968a07f41b0835703ea2ccc1218241206a2ddc1c0947b017650a45ae8b25223a110c5b84243968a07f40fa83611572110c01e8be483eb2d140fe835706c206540fa800103762abc3cb84430c0600f42688243156e172c18f872d06162c9496f8aac84872e1c59241fd851204ca0facb450c7a290c1b2816f03ea07f40888b250e6e18042968ab90eaa0eec02e41fd83ea2d14521836502de171400081bb03fa2b04592856f04864d4435c8ab517460462121c737123e24844188915238641e458241fd86ca05bc0fe811909e605dc2ef9077164907f6265856d0cfa110a0facb4514860d9409941d18aca42e20d3c423023105e62cb85ab05a904ee33d924c81271e442c0809307e504c62bc90e481bb3eb408c409b886a2b8408c405d8262037404d8311023201740a480ab02de2c442b982a9162a1d8c8c4915d0b8e2a3a02ec30d02f20172098d40300b9041636694ba80bb07d458a811900ba06f49ca839301ba00f452d823101360c445888763174a25c4463922b0351017602e80dd031d017606e809b007a296c1ae805d249a28ca02ec11901ba00f452d810501360c4452e823109ae15b4914892312b2247447880ab01da281c087813100ba3f7425841318d5e069a02ec11909ae037452d856d2452248447083e700ba04c420b405d80ba0a0a082c119007a037404d81050ce20c44118818f0276296a082c2310136037401e8a5b06220464082802b027729742dc84551621041606e809b0622041409d81a994ba063a09dc0dd031e037401e8a5b0b7208c408c87ad16224c8c14e87631629041604d8311020a03441188a3301ba00f452d81190d5e04ec52e8349124625640d3c71f162104ee08284a101a2204c01e80dd105a05da082c0bb0136037401e8a5b0f0a08c408c8393021e0dd447988f1106224749158a8f26ee493451988ef1621037658881fd162a1d8c0a9803d023208c41cf81d1037a046409d8b110ae6054c1188643007a026c18885db048628cc40988ef021e037408281d30b0e069c2cd85a90306061435686e5095e12cc9948ee507ce24bc20983c313e5069e3c881b10ff22b9c994410581ba054c01e823103a206f409d8b110232090c51988ef021e204c3218791020a245c57384fd1d863a4c1248dbe820b03740a9803d046207440de8b110232090c51988ef021e204c0fe8b150ec615cc32193a90b5a04642b98643007a0e8c396877512de256438186af00664ca206ec0dd02a6090c082803309f9041606e815304622c4408c864303a207f4121803d10260acc4b789590e0606f458882310c863b0c1258e9281bb026c188879102a608c458881190c8607440fe8243037a28cc01e88ef021e204c159896f12b21c0c35787050ce20a2c2b985870466037408284ab1b062e641f393c314c1041608c84fd159e27cc5e583c301f6106206ec15301360c440e8803d046206f45888119146623bc08788130c861e440fe82b312de256438286710516041438186af046603742cd8183034e06a4390880b1e72152c0a192a9008e05c2159c03d04620acc08c424383a206f40fe81530486043c08c8231007a2c4432182df12de25649e742df823208c401e8b11056741d458a4243962207f458a87630232054c118803d174a054c118809b062207441218a61040206f40fe8b15007a04644b888c70d7249e45474243a3f227dc4d9803283a34e540878b1103fa2c543b18153046200f408c827d1466090c3578ba512de25640e84283861a32a2121cb1103fa2c543b1811902a608c401e839f0f220eb4405876702a64e5413e84fb14660464087839303fa2c44118809b05c232a48d58b1506220adc186814906da09da0fec15303eb4c8c58881190462190c01e81f50726043c1f486af075605840d980bb216d07d618583ab02c209d48ed8a328277054c3c8809b062204640f8813b0b960f940a482b1007a2c541188b11051e190c780413b9622054c01e879101360c442ed81190462190c14981fd01d210a4350856b11ce10a43508311037a04ec0fa8ed083fb04641a98a611ea20666a5383c506a1054e588943510460d541418353023207f4121800102de054c15989b115062d3c3b184cb03320bda159c355078a2982141c63d06fd090e0fe800101360464141824315190a3639682f685070d5453042438622090c2b58284848700044d4882304861abc36486c50d9a230c087868b05b5090e411800113520f1428c897500ea0e142af872d1e8223fc47881ad01764324545893f00d907f604d8355104627841bf8353151e529c0a9835b0509054e0b7830e813707f44fe828d14660a0c1548b69162209046548119007a08c4321809b0d5e054c068817f201e298458a82012076140a0a9c11901361abc118803d16220904654810f23c2090a04dc231007a2c441208ca9030e1e74991880902a62c5406881bd0136043a146c283074a40d4146410f821e2a2a154c4a716e90a3665481c30c8d0a0e5428001166507f61418b33051a07f214ac4db26d50a3614687a5261a1e949f5837b105a4d340689412851b) (ReplayFast.packedGroup 6 0x99410a820d130a0184038c27d16fd018626d820b01ee136c169404b82320d1c0b2840f093100be0eb821d067d005601b81f70c4e100c025846d0e121aa44ff85fb0d4e2e147ff932d027a21bc33083b102ca004c00a802f03b616c40ec829700c203ec5bf4061852e0a7c03881650a5e03b408381eb0606138c0268061107a3f84428807301820c440ce818c83b31aa45c281650932100c30b81d904de08240768107026607ac3e2804d098e0b3435d4209970a073424c81650c2e1aa4384852f0516091419f8fc1297e221429d88790f8a518426341d98932059435484030a4208740ec81af0f8a04ca0ecc21d28c221dc43f8ffb108650cc0ec8107051609147e081d683b70cc412d821d0665012e0fb81db006e082409981f70216491402540f781ee03bc10c4221874e2dfa10fc5a70b4216bc3684209806e07dc31392050d4e2e14330852f068e2b8410486f3093108265518346806f1c5401b41f78c4e11ec1ed900d03ee082438a8a02841315e435489ff0bf604f4437813324c21dc20fbd00d0a0a0f6c23d80450c4e15541fb841b006e1aa42fd813d10de28920eac4250231066e552854082d332a452441678b9a0b8a0a8c9a515c2034c4e1413d8f9604ca079c32d0636103411a40e7847a0b94206832a80ef038450f405789da046201fcbc513a6042401f8245139a1ff42768151023100fe08489ef178a118c2398441083e00ac4e9807703be3ee40178043007e039c2948b7f00be015a01fc32d04420cac19482bf064e082401f92650c3a221443c81e105720b0412e90d91fa901de223807708d1039e37582c5055e258416840b18f220b8a057c1d5081a0c0202fc717006f0a24005827f0dd20a1400c805f023200dc0098045015e1c4c443816f09ed02be01583cb07de0e7420780e6806f2b8c854803680bf002c142801916fe017c09e819e80bf002c142801916fe09fc02f8029015e02c41e5846101ee03cc10740b19ffe004c44340af815e052a02fc40316fe4d4c2bc9357043e05bc02f871302d205dc07b816680bf05bc0058285003209fc015805f0e1a02c20c9cb530719017e5bf800b04fe1ba40cd819303ee017a10fc00b050a006401441db833e2dfa0c9c20b043e0b2c11186590c2224cca5f8ffb03b649740c982d283ef2dfc07b80fd040607bc0f486110e8a01149a781d8833707dc162820b07c2066a073c0e704f10a6643984b285071c444124251841603e40cd400b8846002c08c424f82b6251a125ca8b098a2a3a124cfdb023107d605f8dc0804b0034167862f004907c61fa8118836b246c9eb400d946a00345a8416b94862a520b1c921122a501c078c30d168902ce00c8422810f0a243c640798eda0eac0b191090b5e06140f88299009700cc4164025859e3e94409401f86b23da200cc04b004a09fc00f801916b213c44e683850b4616a42cd864504a23084356402584fe007c00c847b0d1a1a5c38985a30b5216bc2cd89f90c8a114200fc079003e074c14082890049007e03c81d306aa11ec389801f08a101e600c85af00f2189c346886d01e101e613f80190b5e168c2d4859b00962d6427889cd0e1e201c5a982808097006403c80450512557200cc04b0e26012c0438697003207d2043c04b0032189c3858697010e1e7405984510fd205ba043c04b003209fc2d085a708ee1a5c3228451248a2d4c0d8808680a31d3c16d404b80320a0413f828902d6270c31481b5090a2e6450f85c900a2092402588268493287c028870d0fd212943a887671249014602882a4836b0064140828904fe0d3423589cd089e05bc0358143143e0ff45a981b483eb1c2c0fa85db0c8a2f5c60d8227049d07d623281f50f4e40120fac2a508ee40145c78407044e2f520ccc469087e103c2234019851211ec0228fb903320f3400c8a1f00ba0fec41383c6833311ec02281991f72006401b87230c521d420ccc47b08ce11bc23c935b0332153c2828289006e109c896419988ce11e42d882890b1505ae144800e82a305bc200414d99ca0aec110414b8a720d1a0a3ca610332046209dca61078a3eac39682db0ce21a64509845882530ba40a1800102520a24150412999521d8c2b78921122a1df47c18613123a21ec45a814b0002100c0948243117e2a1456981bd072220dc0a891cd0fde1af41dc41299952248448a8f830e5a247c4758143025208c48cb84f300ea19d4087867114c24d045a0412999521d8c2b78921122a1df47c18613123e050c31d8129021e127c2a690908253050c3c8872d11d632a40a5876304ea15bc00085d10bba13140948a8d09fe1cbc46e83f1028e144409d8a890b9a49345de82e301d627ac019413b82762d020a3c40310be193c475814b134e26ac0b5851507864d0401a91b709de018c64f8a61107a20fc542842d0be219cc0a6878f0d62196c22d8071123104a62e58579119a0b8c4648a610ce24c62065c1fd0dce287c55c8a6d0f524fcc0fa880d0196051c08c856d0d72248448a8129156e172c1858aad0496180c4118ac1164a466c83c82490e5a1e5c1a789628497172c2bd81f5101a046435c892109964f045924129825244a20a3ca1f0dce1ea453681fd03ea032c40693f30afa0c2c55682890c062a7455b85cb101a29b455c85bb164a20ac2b787630f2247a4906891f0e5a23ac46482e32122)) (q (ReplayFast.packedGroup 6 0x362207ac5970b6617340278a8f0b962a3401e92c3123e23ac491895900ee2a4408c851d027501de5448b7f007a1ba48d4939705161abc2168a8b00ee4ca2027c03d0b9617342d9859705121e340278a8d15122a3c961867b123e248c475895908b631e4380842d02321abc88f8a8a809f0054144878d0b9617342cb811703fa065407a8a3d009e046442b812516ba124c2748151068d04962e681fd007a16cc216898311d6255438092430d5e2ddca8b94ce822f0a242e68651009f1734000804e81fb273427c826304ca4ca207bc56b002903d65878b6681e700f430040cba67a2c92061c665164901b61b18014807b00f4142803d0512032c03680c281b750b40a140cb819600f414480af007a2da450f40cb81b6032c0b7806d0ad5039e1448b7e81b70a2401e40cb850a00f2060c0ed143d02fe2be8118815f00f4144864502de050c3418a1f0482000452e409d949e29fc0928b0a812321344318a1480cb00f4031cb250042032a030c00123d62a2202fc78d007a0084589405b8232190c592405380422ad2027c1bb01950136211811916f2013411485e6809b4e247a3404b8096103c2048cbd04523402025c04b045239647358cc111f6367a025cd0f08163d3201fc5631ec100e65e382270f0d00de55f836714d900d60dd8aac80633b1c10d8e62805f202c4154015805e005401f800a805f00c40258037005e01340f680ef053e0054148849904e60cda018c04b006e00bc02681ed01de2dfc1568333006200d402d804f0266014c01c86a8809f012c01b802f009a07b40778070809b0134017804b006a00dc00a804f16fe0a2c02f80ef01220914101864d03dd013e018804d0cc600d400a804f04fa221c09989c3010a014c354813d0dbe4d6c0308119084a153c2aa89f880c3005407980e707bd014e331801508e213bc08c80f301ce0f7c0c98282809f00bc085404d806200d402784410d5211740258037005e07ac0778b7f043a00541808623143a013405780630d7604cc41f87c511aa06bc1e482c305de0d1416b936905f2403c126827d2511013e0258037005e07ac077821d002a0c0450e804d009e20fc0578062809f23549f383a8805f012c0188037002a4914027824500b6041c5bf809100c208740178053060101860488291066e014e32683a8809f00d400a828b020e002a025c031009607a492281cd002a0c6414b862303960edc01a8037143a0cfc027800b065e041c206863105162efc12282bd24ca126c32b94bf110a222c44686f110f2235448688431226078404e8065024e1d7c97f404b809600dc026801506320a5c3118031006a28745bf805304fa018420184ef09d21aec03186a913b204cc197883f108a0af43e288d5122618b4192809d0e7a192a030c119081a0cba029d0a716fd00c600a800b002a0e7401b802b00c210341408035006204ca01ac03500b61c5c0294061863208ac148405b802a002a029c16f054900d600a8715001500c601a831905e20bfc02f804f00620464076810709d22bac096831504a60b440b68312806b046402980ed020e13bc274803508a607f201ac03503d20cbc19f804d12c204b412982bd02da0c72029c28b04ca098c02d82bd00a607a202dc28b04c609145bf805b01de2584101405f96fe0a2c07782630629016e5bf828b01de098c0f74037806e0592025c0bb074d00de025801500161c5411a823d006e09f444389bd00b61aa4030847121a5016e11a823d007304f41ef403780964914110401580720054140816f007200dc5bf80150056016c152851d017e08ac02f40bf852e03f413c405f80be062202dc039006e2dfc00a802b051604cc132826300b602fc07782bd00a70cfc02986eb065d014e4a48052817f00e400a846080b700e400a804b8056083c1158278807300dc01c8019051611bc5bf804b04c6094408080f505a5012e01c846f006e2dfc00a8469020210fa01cc029006f0a2401b8109002a1e34015837903be10fc37c8446806f0054015878d0cf600e402582db101a0a04592882b0f22059c1ce86eb006e26e401080eb1565012e00a802b0f1a19e45ab80610502012c08384ef09ca118402e8b63157e068c05f853104c24a22025c02b07961be41ce4039826620b43c6801500560a0401c87970f7626e415286ed006d00e6314878d002a00ac09987c7007200dc375839c80730a041a683ef04ca26e43348039010a27e411282d92a6100de15e822b0555005601b804b002a07dc3c6805b07aa019e08c8b250c86126202dc03700b61e3431380db0d4e005428280c1027a07dc02581db1fe248142fd8ae30af204cc3e288d9022e0ef407b88350c6a0d1c083841b0356535417994ff112e09f403340f7974e1b9c0c290471401036e060804b0065030601b818e80b700dc0fb8b7f00b61aa4236819e80c32094099405b806e0a2c00a85050c4e04f402d85db0f2201844e88855100e202c3e2854b0abe2364023863d027e287c7f880db0306140202dc037027a012c00a81f700b62e9c0a1405b8c4e18f402d920113fe1174228886f00e71f1426f406196fe07dc1d3404b802a00dc0fb862703a649143318b8508da0f3408c804b16fe0a2c030826104ca04fc4c2404b8c4e00dc5c2846d248a07dc0854015806e07dc313801502320f8c1ee801308da012c92286630426) (q (ReplayFast.packedGroup 6 0x1b7c00b851d05aa1c5401c8588802f004c13f89c30512003c8b48fb90b1e00a4022871708fd002600480290295004e00b8013050200c40098033178900c600b8013000e10fa00bc0130066005a010c2951649005e2fd845d13fe004c00b8007001e00fc40687bd0f8a010c3c68053083e0244081801500b62764018805f164a0084026947b061a15aa02fc9d9002a107c22e86e70ef21774075897b00ba15ac15b807705ce03242d4812e80b7001c009801704fa010a029c007002e004c021803f101a0d1c083801504fa010c3c689d90ab214bc5928021009a0dec4bd88570ad615bc000830d15122c5403085b70251013694486b71569010e01484f9068d00fe0098007007a114420f80b4804f154ca154013802609f4009826304c2287c0a191b9061a03da00dc04d0029004e00d8017000e003c14586df0f1a004c084916913ce0b54406803f004e1de40759288804f1adc35a8b6501d6014c5924013801e1b7c01380151386221c0428013137a198c922878d0036005c02189f91d36154c977805b061a1b7c007920f046e4a0202dc01528724c442c987b70139010e2ed877906d100e644380850dbe270c00787870072089c5e483de804f003c145801b000e005403583cb069a041c5a98461004e112c13881a304b229b42478197187d006e00781df137219a41328c1d0f2e27e400d806b0029006e132828b0f1a307400789b90f2e19a44fc89ad010a005c39381df000e2e145de8119002a2c943218095044e2f2a00bc00f0bb2005c145878d00361b7c021805b09d2046400a805f0cd227e459286431796089c606405f802e0a2c02d810700361b7c4e185d9001e12cc2ad854f07be2d4c01782d480b7005c145801b00861b7c003800f009e49141e5404f938617640ff84ad095e1b4c2a789f88087270c08181090945006e019801b141a285400b828b021200543c68007028a2d6c021865d00ee016a021c109020612c48ea84af0a92157402185ad2a5d006e00b828b0f1a006c27480668037001c1a3401784fa006c00b826504c2098c02f89dd0b5a06c450f4017809e006c01e8029002e003c1408451143e11744ff806e80bf0994130826323a6287a027c01b009e017c13e8029000e13f41a3405f809e006c003806301a613a4995805f016e1632031c04f0036003c014806308ba27fc2fd803d143e1144037d3950f7a01ca031c01b00520a04027c1d304ca0984131833d298d006e074843500361394019826504c2098c259855b0a9e013c19e8a1e809f13942ec800f002619aca79880b009e20ac16a404f82b2287a00dc4350066099413184ae800f013c00d8119000e2dfc26184db09b2003c5b8869700323e6c5ae404f80360464003804f16fd001e00382890036018c3c64011802a0044037840b1cb2086c75f406f97060052008cb290029001e144801b096a001c2408033135a00441ce84490f19004614484b50206441c1c940078d3a03a4144801b096a001c437806f020600441c9406f800e00f425a800f0d3a0a2410f85ab0b42169c00d8393001e00cc08f806f268d001e03f80150512006c25a878d01b60e4ca7984350a8a154c2a8854f000e12b203fc5ad0b4616a4144801b096a003c03f8033110e01bc9a3839280ff168c2d4800f096a01fc7bf810a8037006c019801b01662ef400d80ef001e270c36f80b305121e3400a80db01d21b0c1ef86ad0d820b54978880d164a008455a84c51571036e2ec927101b503be13e80b281b7092c1b0875a8167006c25a80b305164d2c1674077a7a61a9a02fc5fb13fe11741fa800f1f7612b44eb86db0b56189426f401b80be00345bf80db0035019654484d3151d017e007828900ca1e340cd84930b5a16ac2d283f50bb212d40858b250676017ca1f842080cb0a243c6819b01a2017c592404f89b2133c5a8400f809e12d401e85cd0b2e003c3e5806505121e340cd806315c248141a5842280cb2dfc0148451248a03e407f8d26801f013c01e85cd0b36165c0328029143e050c152828106de1f1c007828a80cb12d4144878d0336018c57084932656040c1f7406382324ba42668b50809f00f42e6859b0b2e013c044806300ca0a94140871700ee03b43c68107002a10c4113822d032e330c0778b251fc60e7470f8643091e095c57540ef8862112c0d881a314d901de38b80fc80cb01943e58063009e022401e85cd0696114438a8b8480cb013c00a82270f96018c044803d0b9a166c2288cc91cba1c549228da51cda03bc2068b7f023246dc0d6806480c7013c044803d00c61f2c61a817680c7013c04483ca809f172c2e6859b009e00a40318a61022e03d4144948100ee1e342a6855d0cf610840a38f4681eb013c08b803d0b9a1f2c07a80b4822f17345e240f581ea00a413e916881eb05dc7b282291ccd018e02785cd005200f40314077805200540848045179a2d6a027c04f143e01dc0278b7f007a000408b828b01ea054c0e181a101e2297a08bc5cd14c2013c2cd859704fe08c408b84f901c24ca413481b0822f013c5bf803d1b121f2c25e40f58b36172c027814306de523c2be81550516456c1868b931f5901de0278b7f007a172c2e685b30b2e2a345448a8f2586247448f892311e223ac4ac8077152209fc50f80f5022e2cb454593bb2746050c1f383c32429045e27394d30e1a) (ReplayFast.packedGroup 6 0x41c282db00a2005c396929d16cd019e024800116ba00f4006824502d6171c0358231164a3ad412186b521b626247ca8831045e019c5bf80d1201e2ccc52e809702f6542c42d87b514c207cc33893fd0501019e006804900022d740358eb504862c940b582310d6a436c4c68959007a037c0a4898900ce42ac30d8a61023215e41e6894e80d701240008b5d001a01ac275810502d600f400080df187901ae024800116ba00340828827164a05ac01e82430f06175437485c7048a01ac4c48f951062148c599809714ba05ec9938cb10f6a216c0fd81770476239430c81f9088a10cc96a406b8f06041401e87eb0a46025a033c64f00022d9c0b58b251fbe0c2452f4049801a31fc02480010dce0c2c006404985121e3435b803d09160914033816b000e01cc59980490dc62ddc41582b518562d4435085cd08764ff40bc82db21f6536c3dc8286809301cc599806702d62c944f082890916003412285db0eda1e44037816100d601741d5830b264632a439385ff00920524091835700f216440a087570e7a09aa03cc0070a0a172c8c69031109e18dc0c18fb72a4a0284140404989160a24122800d00de4c8c2ff805d02c2019c0b587910eda176c00389e10092164419188f8809301bc00683ab02c246c4037806702d600341858ca905122784039806b16a20eac003878d256e23cc32792e3078603140538305009101be0378b2480e72c94039800c80cf2c940068067166601ce07994d880cf1e9459289e105121e3435b803d09160034122831106be11340338b5100d601be0798ab880d701e402e4067807a1b8c41282b480bf148c599403f84864962006c00d005b00b40308284801b0034301403b962a2ab201cc087143d00d60438142805b05ac012c0070509003601a803d00c6062c0008b2500d601740068025007200b418690cb0292255c5b340398e5a017c4668b66805b000452f8b2500ba00f47c189690c9e4a748da8b66804b050c006806300d600040c586e9048a0094599837b074a49f402e857d005a20b440891d9282500b61c483a502fe0c340954025806a018c000806b00ba00345bf8039070600b4046818b06220094374803b007e063c3c883f3061a0524a1b828f01f608fa01fc31116fe00fc52e403b832222744a988a31076227c3278f95011205ec201803d0dd2063c0fd87a50f22173435083f310c200ac3968b5d00761adc24b84950a6a160c2158513090e0f345b340258afa1ba4517894f15521b4c2be815507a20f3c012886d20f900fe1ab8b0d01262d7408681f304bd00b601a83830622018c035805d0afa0034374830d288a05241478357031e091c13380b9005900e605d80bd1f4a043a006c06300d601740008a61001a2554151803916fe00fc654815504822ccc2be817b0322023c2e28c7c80730034031806b00ba1ba4033803929ea3f8c037403992aa23ac53085c5000200e2033c00d12aa23ac0318a610b8a01ac02e800128da00e65ae819b085a0252006c06300d6017400686af0d6e043ca368063001a1adc08786af00d600040c58067028601743748039105a4d740d4403982aa4d14282857907ea00e400383d30b960ed456b87f716f5019e0318b25000200f401a8b6712ae2c341868b7f0002019a006c06314c21714035805d164a00040c5803d006a1ba4039896911d602145bf800d011e1c043a981c3195205542be91110786115ca54842b021e02445b3830d12ae0522048c3f50f22177474d83d3268a0f540c187670c5e0a62042c07312d2193c456806300d60174000818b006a0244396808514be4a7404e8b6701a20fd499584e929ea14142bc8131270e1ffc494408580ba0004804830d0482021409081490f562cca048c06300d61ba4048809d833601cc0318a6100022d742e2842d12d223ac04ac9832499024602e800101a2124c9c394f51fc60242039c06300d6017401a8b25000200f43748073001a066c0688493270e16b400b8f830e5a02448488fe3218d02469a683b3035101ce031806b164a000401e803500e6024404a849d05b6172c3968b671f06255c0898ca8812b00f437487530e01024601e90d0810b000418682410aea0522039c03d21a201ac374882d00c600d4039800700ff0c3403bd24d028501ce416879100ba2c94000803d0292255c5b385790b960b8c3968f831952055456b80732222149c7d6407382aa4024447909918d901ae031806b007a00d41218837131624544c488eb07221ba4039830d14c217144158243164a00040c585dd007a05241ff81cf0eee061c0b58b670f2e055c2e58e9b16fe0034047840480e71ba441586e9028601be01e8133249a001c04f406b807a00d40318243106e262c48a89890c9e2c941c886e910560004035806f061a297c7c1872d119a031c97d92e302d6050c1e1800713e901be1218001007a05241ff81cf0342273c0b5406b807a00d40318243106e262c48a8b250ec62e9408c40678386297a031c04300a501861b3801480bf1cb439a816b00b7001c2e686a10161014e50f924d000e00dc00a4043807a2f9201acb21162a00d201fc1c316fd00e62ed876b0ac100c69308e9a80530bf417d4005881210340024017a91e32a2009c015028a108c08c94990436179a007cf5f081a3d2a004cd17081a3d5a003c01304fe0a24003800f0012)))) (q (q (ReplayFast.packedGroup 6 0xc02c80230e4a009e0508179000e1d5c1a58233108d008e00e8023017e09d4043402380b21eec00e8057012200f40038003004e118c011803124c24b249e6893929fe1c94103833910561d5c393880a804f016484e80a10b9a009c243803d0006016400e80570122021c00381d50ab620ac0149437019a161a014c5ad0b3e1694103833926022882013c059003a1c940468028804702b4052863d0b52168c08e8b89125e53fc0a3401d80b200f400e811d1faa0d0c001401d8002018402c85cd0142009c2d385a10f2e1e543c8811107ae29fc011852b005e06fc8be801c805f00f43c68b250c860a4c70882c71cd9008e00380270f2e01647ea811b004650dc2d085a700c200f43148049005e025c091402f8b9a001c13d837d0005009e05e802708be00bc38b8030805f01643149146804f01bc05e806100b21c9425a85cd0c7a009c282874b0a5605f493082a71d36242c21580c4804f01bc05e806100b21c9401e85cd0142001c0348141054e0b74a8f8027029e53fc24380030b4a167c21a8339260200ba034c06f000229fc3c680bd00c20164392803d000e49844158b25235e45f4321800311a20204034855f0cce4c0c0b88a7481032fb419582c7181901be38b80bc80c3016439284b50b9a18f42a2854700c21eec03787570af6020408e935b021a53cc215860d018a09d409340c5964a1cb401e863d0f1a20ac321853712ce23c406480c5185a06d4a1b40c980022a2a062c0010f1a0fa424886b714f1020602c872500de1d5c2bd8b2500c21cb401e84b51faa2e2413a81270f1a20ac32193b10a6e1abc81d406f80b201843dd854b0a8e1514392803d000e17cc2fa800311a201a408e83431fa901a62e6800729e61c5c415809702560df437083390b9d0186392803d0b9a028400380c7056201841a581130466000a030c0a1000e1d5c185851b0102044a02cc0a100b60b6c38b882a80770c2c13a40298c521d5a00ed4371faa00744da8028804f037c013839b05b900b6119803280270524064816a801b148c0a44001805a1bbc009816b00d22c9439a80ef001a00f4079803b00022b4c0a48cb112fe0c2448a93dd164100ee009816b001a2ae40e38061025500b60348b250ad2004c0b5800d007a54348a5882f12ae0524079878115a600ec9eb8ac0802701a40068013007a016406e8b77005a2d44037804315722b4c0a480c5258e005c59088bf1312193c7c4872d020d031606e8043157201bc0168b5100d2003407080cf082a2d72037c0dd00de03bc06e802d16a201645bb80690b8213fc0068ad3029205ec3c58155007a09fc1b7878d0b5a0dcc5ae80e103e212cc13481b2805b0374003800d025606e455c80ef00b20034016836f1056031206ec00701ba003202cc007001a016406ec1c70255016659280f3001a03bc03489e102b22ae43778155075a4e54342814300b22d7409a8b51082a03720acc0ef00d200f44ab877e8273165c2d582e281df004c0774069802601a4077d29102d101a60778b670af601a409c8b2501e63e8455c406993c2003459280f315720554569814900d248849d740ef838e01c4006c00d037a03ba009c1c502a2070c0384011802600440d3400f807a001c0b58015034e052c26c800e82af00f43c681d509b603b4007415388da02620a8caf7001a2a3a0a5c367151d03de592881b02d50336003823304fe099409880cd105603da0a3c15d028d04ce21a8132820b041475a414996664a3c0f38aae817302e400a414382aa050a04ac6290129051e033856082870eb406781b2827f0a143c6413d81c2425a09dc06b011a14aa099c1f1095903b60768180812f03b404b413181da13e2072c0ed01c904be076828a8217042c5bf4087810e2dfa096d3fd16fd04ae9fa8b7e815302a45bf412789e22dfa092c4e516fd040e0818b7e819f033c5bf4123a49a2dfa068c0d116fd028e0518b7e81c709b4071411f87820b4a020c0410569015602a823880b3001c02c4119800e1a2201bc007006d045e2da81d0822717342bf41118e461e8a087c03d0a1d043630487b28213001c1da4107800e0e8207fc0a106d503f600386d481f3001c35540f7800e12fa07ac007040903be006928681d7001c2fc40e981422e6206fc0071331036e003884c81a7001c352406d800e01b204fc00706c501d604f80748193001c4e540c7800e273a062c007087902f605084288173001c3f440b7800e1aa205ac007077d02ce0038a388163001c0ee40a7800e1a42050c0070d41027e0038698813b001c34f4097880613ea04ac40307c5024e21381188123138408c408f89ce0462046c3cd023102261e88118810f13bc08c40858836046203cc3cf023101ce20e811880d715e408c406787f2046202fc3f70231017601582c7057637b2028c15b0355012607488f4804f081c0f2400f801e3432006c043004e2ae400681c506162922013c001001a05840248b5d00a204143b6805d07560fd48e885cf028651742be91d9004d0146006805118760004034805e80a3090c033804900022d7401e800d01a2403c599828904621ad48778989131a25640284069800205241ab811080a32c94068900f0dd20ffc327824300022ccc3c5817b000e27dc5a885d50316058441580510ce2226c0359345120601a45b3406b807a046410086fe80a3) (q (ReplayFast.packedGroup 6 0x7f401e8033001e00c43b18011051a01d2008c05f02d609d4000800f006200f459280330ade07f402f805902c647aa007c001007a07f402f805b00b200e459280330ade47ac48e88f100da041402680c923261abca5d400b800207f2002c5e3000715bc59240018002001409f40018006141c000800b002200f4010400b8002002c02e81f104ea0044124400b8002002c0018011018209d431e81a700f2012a005c277000b0014005805b000600440d38079001e099404580230a0e181c020848d0de63db2007c0050022069c03c83c30016016c000800f006e11ec03d84990de614ba002c00b00b6000426d8011000a051413195291b7d0016008800b000a002c02d800109b6003c00c800b04ca016c00882ed004e0de200cc00b00b6000426d800f0022006400d83cb004f198c013401b80160994130826303a6016c321800109b60044022847b0d0a047c79d81a315790066005800f04c2098c02d82450022395c6398c751b7a3cdc7488229044e493c7a38d81110a198c046808900aa12247a48ef305920bac14d400f80220d1c21f847b1cae3af410d82ec8017000c005800f02d5002e000809700320044005400f8002025c00c80110296069c00784d900a2006a01bc10108d1004600880030002026c13a80c1012209dc01b409b802204fa001c00301ae000201bc6e9006d012e374804a81030c4404040998dd203b204bc6e9025d009e3748026812b1ba40ab401980321e32048c6e9031d023e569814880eb01d43c6408d8dd203f2045c6e901f102261888a40810f1ba405b4085a10a052203ec6e90ff901ee37480ea80ef0c442ab40738dd253fa037d4e1029101b6a1a878c80d31ba435140518e261e32027cf7102e900de0b584b50f1a0c345a280ab164a20b4a8c8737006d012e3c6816b031e2c94416830d168a02ac39b808b006f054403482110485005639b8b248023004423a8015000e00f4924845080230054008827f000e00dc41683c6806f1e34011c00701ed005605c80110002098413191b901810046000812f0e2a1c5c01e83c7021e057c03e82a5138601ec239899b24ea1fec0604001804601c40b58001024e1e340928087007a12d409180150cf2052c0648029008e203c3804001809600dc073878d0002004403880470192130409180b32a4e361c16582271cc5012e00080370022039c3c68123019213041e540378022042c06881230f5201b2000c123002201c4003816b01ce1e3400a80370906023401782810296012c357881d00022694099404b800e05ac04d8051008e207201bc78d006e1974331809b008e14ba01bc027034d004609680a3015201c403780e7020600dc00a801103be45a4025801a806f0054003816b017218f419a803700521e3433c847908f606644cd804f019200040fa406f81ce04b4003816b00e21e3400a81a7011a00bc08181330002011c40e814a80a300cc26b809b0001011e01486b70191007600e8123050a01dc01e808500e612d41e1863d006603040aa81710242011c0288117005e023484c862f02610076142808f012200cc0448b250f1a190c01e84b5003a15cc1e1872d00de261c0b5892124510246592878d0c8600f425a83c3011e11b41ec801d0e5a261c4908033258600ba00ecb250f1a190c01e801d02d649247b8818e811f03b409140898c4e054a040d25700a501be314809501321d3c001406980521ad401f406583fa03248ef802880c3023c3c6405f81ce1e3202ec4dd09922d7202dc27f0f190006000824a80b30004032405780020692026c001165901260008eea80670004547403180022a02017c001151900b60008a448053000453c40278c4e034a012c16b013e0352001c02500020284001802701d204e407a8023164a29fc3c6802922fa023407f864309b6397c11182c71c0900a60008003004e03d405080e9027218a421b802314fe1e3459e802909b604dc06c40298002000c01380e9087210dc0168033042e02845ac87e301ea04e43148b3d044a0e042e6908b0dc207cc3968179101a008c5928a7f0f1a00a437a802f01b21be402e402f80021e345928023005a00cc0f980a10006009c07481390e5a10e421b821716b21f8c07a8629167a08941c08179101a17348458029011218f423e86e10b3e29fc0038441022a0504681830b01ca01346f3402d800e09da013c0070059008e00381228007001c142800114fe016401980030142001c01180bd016248041bb8027026e00ba013c023017a1e4c02c80330142001c013808d005f08cc87d40298a6e259c44e802e8047000402c8031000e00cc119812300061cb453f8b2504ee00a4048882b24c220343c684b50b9a02842208049009a3edc8be808d0a3e008a026c00100ae09d4079830b00b61bac026802b07120aec2c393c518923bc46b380e31699016e02d82bb058a03ec15e405b99d203ec6b4405780ae078c6a180fb1989015e6a080fb1985012629b896f12b21c1438186530092330407d8d3e8093001c3d2861d029a1a1c7e889c48063000493080590f7629fc01980030b9a1494367882b000e09dc091800104ea2c9402c80330c7a03cc01891af042e09045364031a1322292017c0011516097c53c40298b9a028404b81372279008e02f81d4803b016c41582da80071734050803d003a008c06383d70276) (ReplayFast.packedGroup 5 0x54014813d0b3616a42d787890ac2036c02882d4802b002c0068033004216dc0654013801600340198011019216dc01e8027123a21ec01a88bf005200c4009800b001a00f401985b7004e247443d93371649004ea2a80528023002c2db842d00810036006801100de018a008c00900590036031800b006600842db8029007a00344c788c70009003e049801d03a900261ca800b007a00cc010857123d6247443d800d0052004c004805b01910036019803d00aa00d40068b14801300f4a2a8085117e2c52001c7a50003002400a8003002202bc0b58001002e0074007801e802f002c00180af02d601cc02c924910e1005600180af02d6003c034812300e2052c152805d006e002a004c001002a000c0b5800b004600ac057800f009e39cc7ab800926c50056001816b0016008c05780010a1a01240078f748007017c001807f1689004600d800a800705ac00a8003001600440b5803b164a2d14005801b00621d8ca1e803280230c1c0088b248007017c09140018002000c59283070e5a002c008c0310ec600e40194003808600940914001801e05ac005801b164a00442e1872d000605ac005802300362c9400880430eaa009413b8f6d1eca000400b801d03e201ac0364003860e00c43b1916d00650006001800100c9011e023800280eb000404c800280e700044ae4025804a000a036c001012a000a034c091000501869fc800280bf0004043800280bb01f4001405b8f42000a02cc4bd0005015e38f800280ab4b5c001405180e6000a026d1e90005012e14e8002808b115400140438006000403440419e7a000a01cd20d000500de8498002806b43bc001402795e2000a011c6770005008626880028037135400140198e02000a00bc6430005004640d8002801f141c001c00103fa003c01f803d00be000c064801900620e2c0148765085a00442ea8033008616dc0298013003622fc1c38989131a07248de88f70a6614d447293bb02e602ec00b401b8002003c01f81fd007a017c00180c9003200c41c580290086023c02940138f161e0c009400380be09d4000803d0022000c03081fd00661ae44908915123e193c48e887b0ada003c01f805b00522c9400c80310ee605ac003801d0036015c078401b807a15ec8b888c88033017c01981c100a60034000805b005200440fe80330b6e003c065803e8023000402c805e80070004007803f03fa00f402f805b00520044064804d0d7a506448e803300064d42008c01100b6003c01e801902d6001c09f4019800200fc5928761006607f435c891d10f600a43d290af1106209c12a8e96802307c41248034801f0004592805f00b2))) (q (ReplayFast.packedGroup 4 0x842db8c430ce2248c4ac863d001200fc053809d10da1e4440586af0031000e0058033004216dc01e80170d5e2c94621892312b2000c33880188007002c018803d164a00cc2b7800302d600842db8c43124224548b880150022018c1d181b0802b002c019803d004216dc5928c431242245448e88b5001200fc001816b0f2200c43b180170dae1b4c008863d07021ffc3fc801b005e41445a288c3036e0b6c00a811919fa00b200dc0b50211005e005800f002212cc03185ad006600842db803d00622c940018c4302d604a400ad48f00c50046007803300c60044009c0d1007a1abc25082750492002c2db80271246256402b8b248023018c068800f006600c400880750956002c2db8b2500061d8c022816b009619c439681388023018c00780d10002001c0068274801f018c018800f03e2002c01985b7007a009c490891500c22c92007c00b000a0f9c01980210192003c2169036800b002c01980210b6e00f4478891d0009003e00580c907ce15740198021007a002401f863d03660eb4023896b010623c4033891d049e4b0c026802f0ae24884016400d817e003a004c00b0fca003401985b70042002404080c28013002c0068033004216dc3f2800900ee030a004c009005a055400680330022032400981f1017e1764000863d2766) (q (ReplayFast.packedGroup 2 0xc40038b250ec60044001872d00960032001c00b002200c401e803300062c9401085b71886248448a8009007e1e4417185cb005e41440784011801600c401e803300c62c9401085b70252310a001cb25001619c40018033004216dc01e8063001200fc621892312b200441d6804700310046005803d0066) (ReplayFast.packedGroup 1 0x31800b00660004004803f075652ec0b081b3000a1abc05d9195019212a400940018002002c00780330b6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36719 : (runProg 6 (evenMask 217) (s36719,get4 s36719 0) p36719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h88 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u83 := (R u92 (R u88 (R u84 Z1020 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1026 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1032 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1033 84) 88) 92)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3258,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1065,(R Z4675 u112 112),Z1065,Z1065⟩,⟨Z1833,(R Z6316 u82 82),Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z7274,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1237 88),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1991,Z6660,Z1991,Z1991⟩,⟨Z2756,(R Z7521 u83 83),Z2756,Z2756⟩⟩,⟨⟨(R u16 Z371 16),Z3708,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1393 92),(R (R Z5588 u32 32) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6865 u68 68),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2864 u24 24),(R Z7726 u116 116),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z639,Z3878,Z639,Z639⟩,⟨Z1572,(R (R (R Z5787 u32 32) u96 96) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2298 45),Z7016,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3281,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R (R Z4803 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z1885 u68 68),(R Z6368 u83 83),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R u49 Z2531 49),(R (R Z7410 u82 82) u83 83),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3540,Z276,Z276⟩,⟨Z1281,(R (R Z5173 u78 78) u112 112),Z1281,Z1281⟩,⟨Z2032,(R Z6727 u68 68),Z2032,Z2032⟩,⟨Z2780,Z7584,Z2780,Z2780⟩⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨Z1488,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1488,Z1488⟩,⟨Z2198,Z6892,Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z7783,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4082 u32 32) u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1612,(R Z6005 u68 68),Z1612,Z1612⟩,⟨(R u109 Z2320 109),(R Z7078 u82 82),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R (R Z4895 u112 112) u124 124),Z1141,Z1141⟩,⟨Z1943,Z6442,Z1943,Z1943⟩,⟨Z2642,(R Z7453 u82 82),Z2642,Z2642⟩⟩,⟨⟨Z321,Z3593,Z321,Z321⟩,⟨Z1315,(R (R Z5276 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2055,(R (R (R Z6788 u68 68) u82 82) u116 116),Z2055,Z2055⟩,⟨Z2809,Z7617,Z2809,Z2809⟩⟩,⟨⟨(R Z508 u78 78),Z3811,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1507,(R (R Z5755 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u43 Z2224 43),(R Z6942 u82 82),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2968,Z7807,Z2968,Z2968⟩⟩,⟨⟨(R u16 Z786 16),Z4440,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6067,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2336 45),Z7159,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3189⟩⟩,⟨⟨⟨Z163,Z3447,Z163,Z163⟩,⟨(R u88 Z1176 88),(R (R Z5017 u32 32) u96 96),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1972,Z6588,Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7475 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z346,Z3654,Z346,Z346⟩,⟨(R u92 Z1346 92),(R (R Z5471 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2076,(R Z6831 u68 68),Z2076,Z2076⟩,⟨Z2836,Z7699,Z2836,Z2836⟩⟩,⟨⟨(R u107 Z557 107),Z3842,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1536,(R (R (R Z5771 u32 32) u96 96) u124 124),Z1536,Z1536⟩,⟨(R u107 Z2241 107),Z6984,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),Z7837,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4570 u32 32) u96 96) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1780,(R Z6174 u82 82),Z1780,Z1780⟩,⟨(R u16 Z2455 16),Z7223,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3262,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1072,(R Z4733 u78 78),Z1072,Z1072⟩,⟨Z1849,(R Z6326 u82 82),Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z7281,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3503,Z247,Z247⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z1995,Z6696,Z1995,Z1995⟩,⟨Z2760,(R (R Z7534 u83 83) u116 116),Z2760,Z2760⟩⟩,⟨⟨(R u88 Z395 88),Z3715,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u92 Z1442 92),(R (R Z5610 u32 32) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6871 u68 68),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z7732,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z663 109),Z3882,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1586,Z5798,Z1586,Z1586⟩,⟨(R u45 Z2306 45),Z7026,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3314 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z4849 u32 32) u96 96),Z1113,Z1113⟩,⟨(R (R Z1889 u68 68) u116 116),Z6406,(R (R Z1889 u68 68) u116 116),(R (R Z1889 u68 68) u116 116)⟩,⟨(R u113 Z2556 113),(R Z7417 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z3559,Z286,Z286⟩,⟨Z1292,(R (R Z5225 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2041,(R Z6742 u68 68),Z2041,Z2041⟩,⟨Z2784,Z7599,Z2784,Z2784⟩⟩,⟨⟨Z478,Z3765,Z478,Z478⟩,⟨Z1494,(R (R Z5671 u32 32) u96 96),Z1494,Z1494⟩,⟨Z2202,(R Z6902 u82 82),Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R Z7788 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z764,(R (R (R Z4150 u32 32) u78 78) u96 96),Z764,Z764⟩,⟨Z1616,(R (R Z6010 u68 68) u116 116),Z1616,Z1616⟩,⟨(R u109 Z2324 109),Z7098,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3171⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3373,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1160,(R (R Z4927 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1949,Z6518,Z1949,Z1949⟩,⟨(R Z2651 u20 20),(R Z7457 u82 82),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z331,Z3602,Z331,Z331⟩,⟨Z1325,Z5430,Z1325,Z1325⟩,⟨Z2059,(R (R Z6792 u68 68) u82 82),Z2059,Z2059⟩,⟨Z2818,Z7621,Z2818,Z2818⟩⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,⟨Z1514,(R (R Z5759 u32 32) u96 96),Z1514,Z1514⟩,⟨(R u107 Z2228 107),(R Z6950 u83 83),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2979,Z7821,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4516 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R u109 Z2360 109),(R Z7191 u82 82),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3197⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3455,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1183 88),Z5025,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1979,Z6597,Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R Z7479 u82 82) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z351,Z3671,Z351,Z351⟩,⟨Z1360,Z5519,Z1360,Z1360⟩,⟨Z2082,(R Z6836 u68 68),Z2082,Z2082⟩,⟨Z2840,Z7703,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z576 16),Z3859,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1541 u32 32),(R (R Z5775 u32 32) u96 96),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u43 Z2245 43),Z6989,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),Z7842,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4574 u32 32) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u43 Z1789 43),Z6198,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2495 49),Z7240,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1090,(R Z4754 u78 78),Z1090,Z1090⟩,⟨Z1857,(R Z6334 u82 82),Z1857,Z1857⟩,⟨(R u49 Z2523 49),(R Z7286 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z263,Z3519,Z263,Z263⟩,⟨Z1258,(R (R (R Z5153 u32 32) u78 78) u96 96),Z1258,Z1258⟩,⟨Z2017,Z6712,Z2017,Z2017⟩,⟨Z2769,(R Z7546 u83 83),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z417 1),Z3721,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1466,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1466,Z1466⟩,⟨Z2175,(R (R Z6877 u68 68) u116 116),Z2175,Z2175⟩,⟨Z2880,Z7775,Z2880,Z2880⟩⟩,⟨⟨Z679,(R Z3979 u78 78),Z679,Z679⟩,⟨Z1590,(R (R Z5867 u112 112) u124 124),Z1590,Z1590⟩,⟨(R u45 Z2312 45),Z7032,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1123 88),(R (R Z4862 u32 32) u96 96),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u45 Z1904 45),Z6418,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),(R Z7421 u82 82),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3569,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1302,(R (R Z5268 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2047,(R Z6758 u68 68),Z2047,Z2047⟩,⟨Z2790,Z7603,Z2790,Z2790⟩⟩,⟨⟨Z488,Z3774,Z488,Z488⟩,⟨Z1498,(R (R Z5711 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2206,Z6916,Z2206,Z2206⟩,⟨Z2950,Z7793,Z2950,Z2950⟩⟩,⟨⟨(R Z774 u80 80),(R Z4166 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1620 u96 96),Z6036,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u109 Z2328 109),Z7138,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3180⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1164,(R Z4986 u112 112),Z1164,Z1164⟩,⟨Z1959,Z6574,Z1959,Z1959⟩,⟨Z2681,(R Z7462 u82 82),Z2681,Z2681⟩⟩,⟨⟨Z335,Z3620,Z335,Z335⟩,⟨(R Z1330 u28 28),(R (R Z5454 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2063,(R Z6809 u68 68),Z2063,Z2063⟩,⟨Z2823,(R Z7626 u116 116),Z2823,Z2823⟩⟩,⟨⟨(R u43 Z532 43),Z3825,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1518,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1518,Z1518⟩,⟨(R u107 Z2233 107),Z6963,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2993 u124 124),(R Z7826 u116 116),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4556 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z6092,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7198 u82 82),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3463,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1190,(R Z5069 u78 78),Z1190,Z1190⟩,⟨Z1983,Z6616,Z1983,Z1983⟩,⟨Z2734,(R Z7484 u82 82),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z355 16),Z3680,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1381 u28 28),(R (R Z5543 u32 32) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2091,(R Z6850 u68 68),Z2091,Z2091⟩,⟨Z2845,Z7708,Z2845,Z2845⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z3863,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1552,(R (R (R Z5779 u32 32) u96 96) u112 112),Z1552,Z1552⟩,⟨(R u43 Z2249 43),Z7003,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3047 u124 124),(R Z7848 u116 116),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z962,(R (R (R Z4578 u32 32) u96 96) u124 124),Z962,Z962⟩,⟨(R u43 Z1802 43),Z6220,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2505 49),Z7247,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z4765 u78 78) u124 124),Z1095,Z1095⟩,⟨Z1863,(R Z6346 u82 82),Z1863,Z1863⟩,⟨(R u49 Z2527 49),Z7292,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z269,Z3527,Z269,Z269⟩,⟨Z1275,(R Z5157 u78 78),Z1275,Z1275⟩,⟨Z2022,(R Z6722 u68 68),Z2022,Z2022⟩,⟨Z2775,(R Z7566 u83 83),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1474,(R (R Z5663 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2192,(R Z6882 u68 68),Z2192,Z2192⟩,⟨(R Z2887 u116 116),Z7779,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z688,(R (R Z4011 u32 32) u96 96),Z688,Z688⟩,⟨Z1598,(R Z5978 u68 68),Z1598,Z1598⟩,⟨(R u109 Z2316 109),(R Z7069 u82 82),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,(R (R Z4866 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u109 Z1925 109),(R Z6430 u116 116),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2626 u83 83) u116 116),(R Z7438 u82 82),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩⟩,⟨⟨(R Z299 u78 78),Z3575,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1307,(R (R (R Z5272 u32 32) u96 96) u112 112),Z1307,Z1307⟩,⟨Z2051,(R (R Z6782 u68 68) u82 82),Z2051,Z2051⟩,⟨Z2802,Z7609,Z2802,Z2802⟩⟩,⟨⟨Z501,Z3797,Z501,Z501⟩,⟨Z1503,(R (R Z5715 u32 32) u96 96),Z1503,Z1503⟩,⟨(R u43 Z2214 43),(R Z6938 u82 82),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2960,(R Z7803 u116 116),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4382 u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6052,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2332 45),Z7142,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R (R Z5013 u32 32) u96 96),Z1168,Z1168⟩,⟨Z1966,Z6580,Z1966,Z1966⟩,⟨(R u49 Z2700 49),(R (R Z7469 u82 82) u116 116),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z342,Z3639,Z342,Z342⟩,⟨(R u92 Z1337 92),(R (R Z5467 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2067,(R Z6814 u68 68),Z2067,Z2067⟩,⟨Z2831,Z7631,Z2831,Z2831⟩⟩,⟨⟨(R u107 Z548 107),Z3829,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1526,(R (R Z5767 u32 32) u96 96),Z1526,Z1526⟩,⟨(R u107 Z2237 107),Z6968,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2997,Z7831,Z2997,Z2997⟩⟩,⟨⟨Z901,(R (R Z4564 u32 32) u96 96),Z901,Z901⟩,⟨Z1775,(R Z6110 u82 82),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7216,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3489,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1230 88),(R (R (R Z5105 u32 32) u78 78) u96 96),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1987,Z6638,Z1987,Z1987⟩,⟨Z2749,(R Z7490 u83 83),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z362 16),Z3686,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1387 92),(R (R Z5547 u32 32) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2099 u112 112),(R Z6854 u68 68),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2852,Z7721,Z2852,Z2852⟩⟩,⟨⟨(R u45 Z627 45),Z3873,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1567 u96 96),(R (R (R Z5783 u32 32) u96 96) u124 124),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u107 Z2270 107),Z7007,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3075 u28 28)⟩,⟨⟨Z1056,(R (R Z4586 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u107 Z1819 107),(R Z6298 u82 82),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),Z7261,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3259,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1067,Z4692,Z1067,Z1067⟩,⟨Z1837,(R Z6318 u82 82),Z1837,Z1837⟩,⟨(R u113 Z2514 113),Z7276,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z5132 u78 78),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1992,Z6662,Z1992,Z1992⟩,⟨Z2757,(R Z7531 u83 83),Z2757,Z2757⟩⟩,⟨⟨(R u88 Z382 88),Z3710,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R (R Z5598 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6867 u68 68),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u24 24),Z7728,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u109 Z657 109),Z3879,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1583,(R (R Z5788 u32 32) u96 96),Z1583,Z1583⟩,⟨(R u45 Z2299 45),(R Z7022 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3292,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,(R (R Z4816 u32 32) u96 96),Z1104,Z1104⟩,⟨(R (R Z1886 u68 68) u116 116),(R Z6378 u83 83),(R (R Z1886 u68 68) u116 116),(R (R Z1886 u68 68) u116 116)⟩,⟨(R u49 Z2532 49),(R Z7412 u82 82),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3542,Z277,Z277⟩,⟨Z1283,(R Z5179 u78 78),Z1283,Z1283⟩,⟨Z2034,(R Z6729 u68 68),Z2034,Z2034⟩,⟨Z2781,Z7587,Z2781,Z2781⟩⟩,⟨⟨Z471,Z3761,Z471,Z471⟩,⟨Z1489,(R (R Z5668 u32 32) u96 96),Z1489,Z1489⟩,⟨Z2199,Z6897,Z2199,Z2199⟩,⟨(R u113 Z2924 113),Z7784,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4083 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1613,(R Z6006 u68 68),Z1613,Z1613⟩,⟨(R u109 Z2321 109),(R Z7079 u82 82),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1146 u82 82),(R Z4908 u78 78),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1944,Z6446,Z1944,Z1944⟩,⟨Z2645,(R Z7454 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z323,Z3595,Z323,Z323⟩,⟨Z1316,(R Z5305 u112 112),Z1316,Z1316⟩,⟨Z2056,(R (R Z6789 u68 68) u82 82),Z2056,Z2056⟩,⟨Z2810,(R Z7618 u116 116),Z2810,Z2810⟩⟩,⟨⟨Z509,Z3813,Z509,Z509⟩,⟨Z1509,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1509,Z1509⟩,⟨(R u43 Z2225 43),(R Z6943 u82 82),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2970,Z7814,Z2970,Z2970⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4474 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1731,Z6068,Z1731,Z1731⟩,⟨(R u45 Z2337 45),Z7160,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3193⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3451,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1177 88),(R (R (R Z5018 u32 32) u96 96) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1973,Z6592,Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R Z7476 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z3656,Z347,Z347⟩,⟨(R u92 Z1349 92),(R (R Z5472 u32 32) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2078,(R Z6833 u68 68),Z2078,Z2078⟩,⟨Z2837,(R Z7700 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u107 Z558 107),Z3847,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1537,(R (R Z5772 u32 32) u96 96),Z1537,Z1537⟩,⟨Z2242,Z6986,Z2242,Z2242⟩,⟨(R u43 Z3009 43),Z7838,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z908,(R (R (R Z4571 u32 32) u96 96) u112 112),Z908,Z908⟩,⟨Z1781,(R Z6178 u83 83),Z1781,Z1781⟩,⟨Z2456,Z7225,Z2456,Z2456⟩,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3263,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z4738,Z1076,Z1076⟩,⟨Z1850,(R Z6328 u82 82),Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z7282,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z256,Z3505,Z256,Z256⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R (R Z5150 u32 32) u78 78) u96 96),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z1996,Z6698,Z1996,Z1996⟩,⟨Z2762,(R Z7535 u83 83),Z2762,Z2762⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3716,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R Z5611 u32 32) u96 96),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6872 u68 68),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2870 88),Z7769,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 Z664 109),Z3883,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1587,(R Z5814 u124 124),Z1587,Z1587⟩,⟨(R u45 Z2307 45),(R Z7027 u116 116),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3315 u96 96) u112 112) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z4859 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1890,Z6413,Z1890,Z1890⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R Z7418 u82 82) u116 116),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z289,Z3563,Z289,Z289⟩,⟨Z1293,(R (R Z5237 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2043,(R Z6744 u68 68),Z2043,Z2043⟩,⟨Z2785,(R Z7600 u116 116),Z2785,Z2785⟩⟩,⟨⟨Z480,Z3767,Z480,Z480⟩,⟨Z1495,(R (R Z5708 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2203,Z6904,Z2203,Z2203⟩,⟨Z2942,(R Z7789 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z767,(R (R (R Z4151 u32 32) u78 78) u96 96),Z767,Z767⟩,⟨Z1617,(R Z6014 u68 68),Z1617,Z1617⟩,⟨(R u109 Z2325 109),Z7103,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3173⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z1161,(R (R Z4956 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1953,Z6520,Z1953,Z1953⟩,⟨(R Z2652 u20 20),(R Z7458 u82 82),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z332,Z3608,Z332,Z332⟩,⟨Z1326,(R (R Z5433 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2060,(R (R Z6797 u68 68) u83 83),Z2060,Z2060⟩,⟨Z2819,Z7622,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),Z3820,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1515,(R (R Z5760 u32 32) u96 96),Z1515,Z1515⟩,⟨(R u107 Z2229 107),(R Z6953 u83 83),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2989,Z7822,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4553 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z6082 u116 116),Z1756,Z1756⟩,⟨(R u109 Z2361 109),(R Z7193 u82 82),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3198⟩⟩,⟨⟨⟨Z194,Z3456,Z194,Z194⟩,⟨(R u88 Z1184 88),(R Z5059 u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1980,Z6598,Z1980,Z1980⟩,⟨(R u113 Z2725 113),(R (R Z7480 u82 82) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z352,Z3672,Z352,Z352⟩,⟨Z1371,(R (R Z5522 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2085,(R Z6837 u68 68),Z2085,Z2085⟩,⟨Z2841,Z7704,Z2841,Z2841⟩⟩,⟨⟨(R Z589 u28 28),Z3860,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1544,(R (R (R Z5776 u32 32) u96 96) u124 124),Z1544,Z1544⟩,⟨(R u43 Z2246 43),Z6991,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),(R Z7844 u116 116),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4575 u32 32) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u43 Z1792 43),Z6210,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2499 49),Z7242,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3267,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,(R (R (R Z4758 u32 32) u78 78) u96 96),Z1091,Z1091⟩,⟨Z1858,(R Z6336 u82 82),Z1858,Z1858⟩,⟨(R u49 Z2524 49),Z7288,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z265,Z3521,Z265,Z265⟩,⟨Z1266,(R (R (R (R Z5154 u32 32) u78 78) u96 96) u124 124),Z1266,Z1266⟩,⟨Z2018,(R (R Z6716 u68 68) u82 82),Z2018,Z2018⟩,⟨Z2771,(R (R Z7552 u83 83) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z429,Z3722,Z429,Z429⟩,⟨Z1467,(R (R Z5615 u32 32) u96 96),Z1467,Z1467⟩,⟨Z2176,(R Z6878 u68 68),Z2176,Z2176⟩,⟨(R u88 Z2881 88),Z7776,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z682 16),Z3983,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1591,(R Z5954 u68 68),Z1591,Z1591⟩,⟨(R u109 Z2313 109),Z7033,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1124 88),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1913,Z6422,Z1913,Z1913⟩,⟨(R u49 Z2588 49),(R Z7422 u82 82),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z3570,Z296,Z296⟩,⟨Z1304,(R (R Z5269 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2048,(R Z6760 u68 68),Z2048,Z2048⟩,⟨Z2795,Z7604,Z2795,Z2795⟩⟩,⟨⟨Z489,Z3793,Z489,Z489⟩,⟨Z1499,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1499,Z1499⟩,⟨(R u43 Z2210 43),(R Z6933 u82 82),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2956,Z7795,Z2956,Z2956⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4214 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1622 u96 96),(R Z6042 u82 82),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨Z2329,Z7139,Z2329,Z2329⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1165,(R (R Z4992 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1962,Z6576,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7464 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z336,Z3632,Z336,Z336⟩,⟨(R Z1333 u28 28),(R (R Z5464 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2064,(R Z6811 u68 68),Z2064,Z2064⟩,⟨Z2827,Z7627,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z542 107),Z3826,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1519,(R (R Z5764 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u107 Z2234 107),Z6965,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2994 u124 124),Z7827,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4558 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z6094,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7200 u82 82),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3464,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1194,(R (R Z5070 u78 78) u124 124),Z1194,Z1194⟩,⟨Z1984,Z6630,Z1984,Z1984⟩,⟨Z2737,(R Z7485 u82 82),Z2737,Z2737⟩⟩,⟨⟨Z357,Z3682,Z357,Z357⟩,⟨(R Z1382 u28 28),(R (R Z5544 u32 32) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2094,(R (R Z6851 u68 68) u116 116),Z2094,Z2094⟩,⟨Z2846,Z7712,Z2846,Z2846⟩⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,⟨Z1554,(R (R (R (R Z5780 u32 32) u96 96) u112 112) u124 124),Z1554,Z1554⟩,⟨(R u43 Z2250 43),(R Z7004 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3063,Z7850,Z3063,Z3063⟩⟩,⟨⟨Z1042,(R (R (R Z4580 u32 32) u96 96) u124 124),Z1042,Z1042⟩,⟨Z1807,Z6226,Z1807,Z1807⟩,⟨(R u113 Z2506 113),Z7257,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3275,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1100,(R Z4766 u78 78),Z1100,Z1100⟩,⟨Z1864,(R Z6348 u82 82),Z1864,Z1864⟩,⟨(R u49 Z2528 49),(R (R Z7402 u82 82) u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3533,Z270,Z270⟩,⟨Z1276,(R Z5158 u78 78),Z1276,Z1276⟩,⟨Z2025,(R Z6723 u68 68),Z2025,Z2025⟩,⟨Z2776,Z7579,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1475,(R (R Z5664 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2195,(R Z6883 u68 68),Z2195,Z2195⟩,⟨Z2893,Z7780,Z2893,Z2893⟩⟩,⟨⟨Z696,(R (R Z4012 u32 32) u96 96),Z696,Z696⟩,⟨Z1609,(R Z5994 u68 68),Z1609,Z1609⟩,⟨(R u109 Z2317 109),(R Z7073 u82 82),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1135 88),(R (R Z4867 u32 32) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1930 109),Z6434,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2633,(R Z7440 u82 82),Z2633,Z2633⟩⟩,⟨⟨Z300,Z3578,Z300,Z300⟩,⟨Z1312,(R (R Z5273 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2052,(R (R Z6784 u68 68) u82 82),Z2052,Z2052⟩,⟨Z2805,Z7611,Z2805,Z2805⟩⟩,⟨⟨Z505,Z3799,Z505,Z505⟩,⟨Z1504,(R (R Z5716 u32 32) u96 96),Z1504,Z1504⟩,⟨(R u43 Z2216 43),(R Z6939 u82 82),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2961,Z7804,Z2961,Z2961⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4384 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6058,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2333 45),Z7144,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3185⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3417,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1169 u24 24),(R (R Z5014 u32 32) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1967,(R Z6582 u116 116),Z1967,Z1967⟩,⟨Z2705,(R Z7470 u82 82),Z2705,Z2705⟩⟩,⟨⟨Z343,Z3641,Z343,Z343⟩,⟨Z1340,(R (R (R Z5468 u32 32) u96 96) u112 112),Z1340,Z1340⟩,⟨Z2068,(R Z6816 u68 68),Z2068,Z2068⟩,⟨Z2833,Z7632,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z551 107),Z3830,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1527,(R (R Z5768 u32 32) u96 96),Z1527,Z1527⟩,⟨(R u107 Z2238 107),Z6969,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2998 u124 124),Z7832,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4566 u32 32) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1776,(R Z6112 u82 82),Z1776,Z1776⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7218,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3491,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1231 88),(R Z5107 u78 78),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1988,(R Z6653 u116 116),Z1988,Z1988⟩,⟨Z2750,(R Z7492 u83 83),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z364 16),Z3691,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1389 92),(R (R (R Z5548 u32 32) u96 96) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2100 u112 112),(R Z6855 u68 68),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2854,Z7722,Z2854,Z2854⟩⟩,⟨⟨(R u45 Z628 45),Z3874,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5784 u32 32) u96 96),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u107 Z2272 107),Z7008,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3076 u28 28)⟩,⟨⟨Z1057,(R (R Z4588 u32 32) u96 96),Z1057,Z1057⟩,⟨(R u107 Z1827 107),(R Z6300 u82 82),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),Z7263,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3260,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1068,(R (R Z4699 u112 112) u124 124),Z1068,Z1068⟩,⟨Z1838,(R Z6320 u82 82),Z1838,Z1838⟩,⟨(R u113 Z2515 113),(R Z7278 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1993,(R Z6676 u116 116),Z1993,Z1993⟩,⟨Z2758,(R Z7532 u83 83),Z2758,Z2758⟩⟩,⟨⟨Z383,Z3712,Z383,Z383⟩,⟨(R Z1412 u83 83),(R (R Z5608 u32 32) u96 96),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6869 u68 68) u116 116),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u24 24),Z7729,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u109 Z659 109),Z3880,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,Z5789,Z1584,Z1584⟩,⟨(R u45 Z2300 45),Z7023,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3312 u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R (R Z4828 u32 32) u96 96),Z1105,Z1105⟩,⟨(R (R Z1887 u68 68) u116 116),(R (R Z6382 u83 83) u116 116),(R (R Z1887 u68 68) u116 116),(R (R Z1887 u68 68) u116 116)⟩,⟨(R u113 Z2553 113),(R Z7414 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3553,Z283,Z283⟩,⟨Z1284,(R (R Z5180 u78 78) u124 124),Z1284,Z1284⟩,⟨Z2035,(R Z6730 u68 68),Z2035,Z2035⟩,⟨Z2782,Z7597,Z2782,Z2782⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨Z1490,(R (R (R Z5669 u32 32) u96 96) u124 124),Z1490,Z1490⟩,⟨Z2200,Z6898,Z2200,Z2200⟩,⟨(R u113 Z2928 113),Z7786,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z750,(R (R Z4084 u32 32) u96 96),Z750,Z750⟩,⟨Z1614,(R Z6007 u68 68),Z1614,Z1614⟩,⟨(R u109 Z2322 109),(R Z7081 u82 82),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R (R (R Z4911 u32 32) u78 78) u96 96),Z1148,Z1148⟩,⟨Z1946,Z6448,Z1946,Z1946⟩,⟨Z2649,(R Z7455 u82 82),Z2649,Z2649⟩⟩,⟨⟨Z328,Z3596,Z328,Z328⟩,⟨Z1317,Z5418,Z1317,Z1317⟩,⟨Z2057,(R (R Z6790 u68 68) u82 82),Z2057,Z2057⟩,⟨Z2815,Z7619,Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),Z3816,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1510,(R (R Z5757 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u107 Z2226 107),(R Z6944 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2971,Z7817,Z2971,Z2971⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4476 u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1742,Z6074,Z1742,Z1742⟩,⟨(R u45 Z2338 45),Z7167,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3195⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3452,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1178 88),(R (R Z5019 u32 32) u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1975,Z6593,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z7477 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z349,Z3665,Z349,Z349⟩,⟨Z1352,(R (R Z5511 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2079,(R (R Z6834 u68 68) u116 116),Z2079,Z2079⟩,⟨Z2838,Z7701,Z2838,Z2838⟩⟩,⟨⟨Z559,Z3854,Z559,Z559⟩,⟨Z1538,(R (R Z5773 u32 32) u96 96),Z1538,Z1538⟩,⟨(R u43 Z2243 43),(R Z6987 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3018 43),Z7839,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z953,(R (R (R Z4572 u32 32) u96 96) u112 112),Z953,Z953⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,⟨(R u49 Z2490 49),Z7226,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1083,(R (R Z4741 u32 32) u96 96),Z1083,Z1083⟩,⟨Z1853,(R (R Z6330 u82 82) u116 116),Z1853,Z1853⟩,⟨(R u113 Z2521 113),(R Z7283 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z3506,Z261,Z261⟩,⟨Z1254,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1254,Z1254⟩,⟨Z1999,Z6700,Z1999,Z1999⟩,⟨Z2763,(R Z7536 u83 83),Z2763,Z2763⟩⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R (R Z5612 u32 32) u96 96) u112 112),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2155,(R Z6873 u68 68),Z2155,Z2155⟩,⟨(R u88 Z2875 88),Z7772,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z665 u78 78),Z3884,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1588,Z5819,Z1588,Z1588⟩,⟨(R u45 Z2309 45),(R Z7030 u116 116),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3316 u96 96) u112 112) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z4860 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u45 Z1892 45),Z6414,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R Z7419 u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3564,Z292,Z292⟩,⟨Z1299,(R (R Z5248 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2044,(R Z6747 u68 68),Z2044,Z2044⟩,⟨Z2786,Z7601,Z2786,Z2786⟩⟩,⟨⟨Z483,Z3769,Z483,Z483⟩,⟨Z1496,(R (R Z5709 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2204,Z6908,Z2204,Z2204⟩,⟨Z2946,(R Z7790 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4152 u32 32) u78 78) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1618,(R Z6016 u68 68),Z1618,Z1618⟩,⟨(R u109 Z2326 109),Z7119,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1162,(R (R Z4969 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1955,Z6530,Z1955,Z1955⟩,⟨(R Z2653 u20 20),(R Z7459 u82 82),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z333,Z3609,Z333,Z333⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨Z2061,(R (R Z6800 u68 68) u83 83),Z2061,Z2061⟩,⟨Z2821,(R Z7623 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z528 43),Z3821,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1516,(R (R Z5761 u32 32) u96 96),Z1516,Z1516⟩,⟨(R u107 Z2230 107),Z6960,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2990,(R Z7823 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4554 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,Z6086,Z1768,Z1768⟩,⟨(R u109 Z2363 109),(R Z7194 u82 82),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3458,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1188,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1188,Z1188⟩,⟨Z1981,Z6599,Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R (R Z7482 u82 82) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z3675,Z353,Z353⟩,⟨Z1374,(R (R Z5532 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2087,(R Z6838 u68 68),Z2087,Z2087⟩,⟨Z2842,Z7706,Z2842,Z2842⟩⟩,⟨⟨(R u92 Z594 92),Z3861,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1545 u32 32),(R (R Z5777 u32 32) u96 96),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u43 Z2247 43),Z7001,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R Z7845 u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4576 u32 32) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u43 Z1793 43),(R Z6214 u116 116),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2500 49),Z7244,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3269,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R Z4761 u78 78),Z1093,Z1093⟩,⟨Z1859,(R Z6340 u82 82),Z1859,Z1859⟩,⟨(R u49 Z2525 49),Z7289,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3522,Z267,Z267⟩,⟨Z1267,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1267,Z1267⟩,⟨Z2020,(R Z6718 u68 68),Z2020,Z2020⟩,⟨Z2772,(R Z7553 u83 83),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,(R (R Z5616 u32 32) u96 96),Z1468,Z1468⟩,⟨Z2177,(R Z6879 u68 68),Z2177,Z2177⟩,⟨(R u88 Z2882 88),(R Z7777 u116 116),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4009 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1592,(R (R Z5970 u68 68) u82 82),Z1592,Z1592⟩,⟨(R u109 Z2314 109),Z7035,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1125 88),(R (R Z4864 u32 32) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1918 109),Z6426,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),(R Z7435 u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3572,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1305,(R (R Z5270 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2049,(R Z6763 u68 68),Z2049,Z2049⟩,⟨Z2796,Z7606,Z2796,Z2796⟩⟩,⟨⟨Z499,Z3794,Z499,Z499⟩,⟨Z1500,(R (R Z5713 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u43 Z2212 43),(R Z6935 u82 82),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,Z7796,Z2958,Z2958⟩⟩,⟨⟨Z776,(R (R Z4216 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1623 u96 96),(R Z6044 u82 82),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 Z2330 45),(R Z7140 u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3405,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1166,(R (R Z5002 u32 32) u96 96),Z1166,Z1166⟩,⟨Z1964,Z6577,Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z7467 u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z340,Z3633,Z340,Z340⟩,⟨(R u92 Z1334 92),(R (R Z5465 u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2065,(R Z6812 u68 68),Z2065,Z2065⟩,⟨Z2828,Z7628,Z2828,Z2828⟩⟩,⟨⟨(R u107 Z545 107),Z3827,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1524,(R (R (R Z5765 u32 32) u96 96) u124 124),Z1524,Z1524⟩,⟨(R u107 Z2235 107),(R Z6966 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2995 u124 124),Z7828,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4560 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,Z6098,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7201 u82 82),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3465,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1200 u83 83),(R (R (R Z5092 u32 32) u78 78) u96 96),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z1985,Z6632,Z1985,Z1985⟩,⟨Z2746,(R Z7487 u82 82),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z358 16),Z3683,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1383 u28 28),(R (R Z5545 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2096 u112 112),(R Z6852 u68 68),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2848,Z7714,Z2848,Z2848⟩⟩,⟨⟨(R u45 Z622 45),Z3866,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1563,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1563,Z1563⟩,⟨(R u43 Z2251 43),Z7005,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3073,Z7851,Z3073,Z3073⟩⟩,⟨⟨Z1044,(R (R Z4582 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u107 Z1815 107),Z6230,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),Z7259,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R Z4767 u78 78),Z1101,Z1101⟩,⟨Z1874,(R Z6350 u83 83),Z1874,Z1874⟩,⟨(R u49 Z2529 49),(R (R Z7405 u82 82) u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z272,Z3536,Z272,Z272⟩,⟨Z1278,(R Z5159 u78 78),Z1278,Z1278⟩,⟨Z2026,(R Z6724 u68 68),Z2026,Z2026⟩,⟨Z2777,Z7582,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z449 65),Z3758,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,(R (R Z5665 u32 32) u96 96),Z1477,Z1477⟩,⟨Z2196,(R Z6886 u82 82),Z2196,Z2196⟩,⟨(R u49 Z2902 49),Z7781,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z724,(R Z4031 u112 112),Z724,Z724⟩,⟨Z1610,(R Z5996 u68 68),Z1610,Z1610⟩,⟨(R u109 Z2318 109),(R Z7076 u82 82),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1136 88),Z4868,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1931 109),Z6436,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2636,(R Z7442 u82 82),Z2636,Z2636⟩⟩,⟨⟨Z310,Z3589,Z310,Z310⟩,⟨Z1313,(R (R (R Z5274 u32 32) u96 96) u124 124),Z1313,Z1313⟩,⟨Z2053,(R (R Z6786 u68 68) u82 82),Z2053,Z2053⟩,⟨Z2807,Z7612,Z2807,Z2807⟩⟩,⟨⟨(R Z506 u78 78),Z3800,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1505,(R (R Z5753 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u43 Z2222 43),(R Z6940 u82 82),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2962,Z7805,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4430 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6065,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),Z7152,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3186⟩⟩,⟨⟨⟨Z159,Z3433,Z159,Z159⟩,⟨(R Z1170 u24 24),(R (R Z5015 u32 32) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1969,(R Z6584 u116 116),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z7473 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z3649,Z344,Z344⟩,⟨Z1343,(R (R Z5469 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2069,(R Z6817 u68 68),Z2069,Z2069⟩,⟨Z2834,Z7697,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z554 107),Z3831,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1528,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1528,Z1528⟩,⟨(R u107 Z2239 107),Z6970,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R Z7833 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4568 u32 32) u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1778,Z6118,Z1778,Z1778⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7221,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3493,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R Z5108 u78 78),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1989,(R Z6654 u116 116),Z1989,Z1989⟩,⟨Z2754,(R Z7499 u83 83),Z2754,Z2754⟩⟩,⟨⟨Z366,Z3694,Z366,Z366⟩,⟨(R u92 Z1390 92),(R (R Z5549 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2101 u112 112),(R Z6857 u68 68),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2857,(R Z7723 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u45 Z634 45),Z3875,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5785 u32 32) u96 96),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u107 Z2277 107),Z7010,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3077 u28 28)⟩,⟨⟨Z1063,Z4600,Z1063,Z1063⟩,⟨(R u107 Z1828 107),(R Z6306 u82 82),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),Z7264,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3261,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,Z4732,Z1070,Z1070⟩,⟨Z1847,(R Z6322 u82 82),Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z7279,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3501,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1243 88),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1994,Z6694,Z1994,Z1994⟩,⟨Z2759,(R Z7533 u83 83),Z2759,Z2759⟩⟩,⟨⟨(R u88 Z389 88),Z3713,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R Z5609 u32 32) u96 96),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6870 u68 68),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,Z7731,Z2868,Z2868⟩⟩,⟨⟨(R u109 Z660 109),Z3881,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1585,Z5792,Z1585,Z1585⟩,⟨(R u45 Z2303 45),Z7024,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3313 u96 96) u112 112) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R Z4839 u32 32) u96 96),Z1112,Z1112⟩,⟨(R (R Z1888 u68 68) u116 116),(R Z6386 u83 83),(R (R Z1888 u68 68) u116 116),(R (R Z1888 u68 68) u116 116)⟩,⟨(R u113 Z2554 113),(R Z7415 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3555,Z285,Z285⟩,⟨Z1286,(R (R Z5212 u32 32) u96 96),Z1286,Z1286⟩,⟨Z2038,(R Z6739 u68 68),Z2038,Z2038⟩,⟨Z2783,Z7598,Z2783,Z2783⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨Z1493,(R (R Z5670 u32 32) u96 96),Z1493,Z1493⟩,⟨Z2201,Z6900,Z2201,Z2201⟩,⟨(R u113 Z2934 113),(R Z7787 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z761,(R (R (R Z4149 u32 32) u78 78) u96 96),Z761,Z761⟩,⟨Z1615,(R Z6008 u68 68),Z1615,Z1615⟩,⟨(R u109 Z2323 109),(R Z7086 u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1159,(R Z4912 u78 78),Z1159,Z1159⟩,⟨Z1947,Z6498,Z1947,Z1947⟩,⟨(R Z2650 u20 20),(R (R Z7456 u82 82) u116 116),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z330,Z3601,Z330,Z330⟩,⟨Z1324,(R (R Z5421 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2058,(R (R Z6791 u68 68) u82 82),Z2058,Z2058⟩,⟨Z2816,Z7620,Z2816,Z2816⟩⟩,⟨⟨(R Z511 u78 78),Z3817,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1513,(R (R (R Z5758 u32 32) u96 96) u124 124),Z1513,Z1513⟩,⟨(R u107 Z2227 107),(R Z6945 u82 82),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2978,Z7819,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4514 u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1754,Z6078,Z1754,Z1754⟩,⟨(R u45 Z2339 45),(R Z7189 u82 82),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3196⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3454,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1182 88),(R (R Z5020 u32 32) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1976,Z6595,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z7478 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z350,Z3668,Z350,Z350⟩,⟨(R Z1358 u82 82),Z5515,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2081,(R Z6835 u68 68),Z2081,Z2081⟩,⟨Z2839,Z7702,Z2839,Z2839⟩⟩,⟨⟨Z565,Z3858,Z565,Z565⟩,⟨Z1539,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1539,Z1539⟩,⟨(R u43 Z2244 43),Z6988,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),Z7841,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z954,(R (R Z4573 u32 32) u96 96),Z954,Z954⟩,⟨Z1784,Z6190,Z1784,Z1784⟩,⟨(R u49 Z2491 49),Z7239,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3265,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1089,(R Z4753 u78 78),Z1089,Z1089⟩,⟨Z1856,(R (R Z6332 u82 82) u116 116),Z1856,Z1856⟩,⟨Z2522,(R Z7285 u116 116),Z2522,Z2522⟩⟩,⟨⟨Z262,Z3517,Z262,Z262⟩,⟨Z1255,(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),Z1255,Z1255⟩,⟨Z2006,Z6710,Z2006,Z2006⟩,⟨Z2768,(R Z7538 u83 83),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),Z3719,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R Z5613 u32 32) u96 96),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨Z2174,(R (R Z6874 u68 68) u116 116),Z2174,Z2174⟩,⟨(R u88 Z2876 88),Z7773,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z674 16),Z3885,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1589,(R Z5836 u124 124),Z1589,Z1589⟩,⟨(R u45 Z2311 45),Z7031,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨(R Z1119 u24 24),(R (R Z4861 u32 32) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1898 45),Z6416,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2578 49),(R Z7420 u82 82),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3566,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1301,(R (R Z5258 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2046,(R Z6751 u68 68),Z2046,Z2046⟩,⟨Z2787,Z7602,Z2787,Z2787⟩⟩,⟨⟨Z484,Z3773,Z484,Z484⟩,⟨Z1497,(R (R Z5710 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2205,Z6913,Z2205,Z2205⟩,⟨Z2949,Z7791,Z2949,Z2949⟩⟩,⟨⟨(R Z773 u80 80),(R Z4154 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1619 u96 96),Z6034,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u109 Z2327 109),Z7137,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3179⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1163,(R (R Z4981 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1956,Z6532,Z1956,Z1956⟩,⟨(R Z2654 u20 20),(R Z7460 u82 82),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z334,Z3613,Z334,Z334⟩,⟨(R Z1328 u28 28),(R (R Z5444 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2062,(R Z6807 u68 68),Z2062,Z2062⟩,⟨Z2822,(R Z7625 u116 116),Z2822,Z2822⟩⟩,⟨⟨(R u43 Z531 43),Z3823,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1517,(R (R Z5762 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u107 Z2232 107),Z6962,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2991,(R Z7825 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4555 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,Z6088,Z1769,Z1769⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7196 u82 82),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3460,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1189,(R Z5064 u78 78),Z1189,Z1189⟩,⟨Z1982,Z6600,Z1982,Z1982⟩,⟨Z2731,(R Z7483 u82 82),Z2731,Z2731⟩⟩,⟨⟨Z354,Z3677,Z354,Z354⟩,⟨Z1375,(R (R Z5542 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2088,(R Z6849 u68 68),Z2088,Z2088⟩,⟨Z2843,(R Z7707 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u92 Z607 92),Z3862,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1550,(R (R Z5778 u32 32) u96 96),Z1550,Z1550⟩,⟨(R u43 Z2248 43),Z7002,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),(R Z7847 u116 116),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4577 u32 32) u96 96) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u43 Z1801 43),Z6218,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2502 49),Z7246,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3270,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1094,(R (R Z4763 u78 78) u112 112),Z1094,Z1094⟩,⟨Z1862,(R Z6342 u82 82),Z1862,Z1862⟩,⟨(R u49 Z2526 49),Z7291,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z268,Z3525,Z268,Z268⟩,⟨Z1270,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1270,Z1270⟩,⟨Z2021,(R Z6720 u68 68),Z2021,Z2021⟩,⟨Z2774,(R Z7556 u83 83),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z437 65),Z3735,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1473,(R (R Z5653 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2178,(R Z6880 u68 68),Z2178,Z2178⟩,⟨(R u88 Z2886 88),Z7778,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4010 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1593 u32 32),(R (R Z5972 u68 68) u82 82),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u109 Z2315 109),Z7036,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,(R (R (R Z4865 u32 32) u96 96) u124 124),Z1130,Z1130⟩,⟨(R u109 Z1924 109),Z6428,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R Z7436 u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3574,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1306,(R (R Z5271 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2050,(R (R Z6780 u68 68) u82 82),Z2050,Z2050⟩,⟨Z2797,Z7608,Z2797,Z2797⟩⟩,⟨⟨Z500,Z3795,Z500,Z500⟩,⟨Z1501,(R (R (R Z5714 u32 32) u96 96) u124 124),Z1501,Z1501⟩,⟨(R u43 Z2213 43),(R Z6937 u82 82),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2959,Z7797,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z778 16),Z4218,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6050,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2331 45),Z7141,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3410,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5012 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1965,Z6578,Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z7468 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,Z3635,Z341,Z341⟩,⟨(R u92 Z1336 92),(R (R Z5466 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2066,(R (R Z6813 u68 68) u116 116),Z2066,Z2066⟩,⟨Z2830,Z7629,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z547 107),Z3828,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1525,(R (R Z5766 u32 32) u96 96),Z1525,Z1525⟩,⟨(R u107 Z2236 107),Z6967,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2996 u124 124),Z7829,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z900,(R (R Z4562 u32 32) u96 96),Z900,Z900⟩,⟨Z1774,Z6100,Z1774,Z1774⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7202 u83 83),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3488,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z5096 u78 78),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1986,(R Z6634 u116 116),Z1986,Z1986⟩,⟨Z2748,(R Z7488 u82 82),Z2748,Z2748⟩⟩,⟨⟨Z360,Z3684,Z360,Z360⟩,⟨(R Z1385 u28 28),(R (R (R Z5546 u32 32) u96 96) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2097 u112 112),(R Z6853 u68 68),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2851,Z7719,Z2851,Z2851⟩⟩,⟨⟨(R u45 Z625 45),Z3868,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R (R Z5782 u32 32) u96 96) u112 112),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u43 Z2252 43),Z7006,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3074 u28 28),Z7852,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z1051,(R (R Z4584 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u107 Z1818 107),Z6232,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z7260 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3278,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,(R (R Z4774 u32 32) u96 96),Z1102,Z1102⟩,⟨(R Z1884 u116 116),(R Z6366 u83 83),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u49 Z2530 49),(R (R Z7407 u82 82) u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z273,Z3538,Z273,Z273⟩,⟨Z1279,(R Z5161 u78 78),Z1279,Z1279⟩,⟨Z2028,(R Z6725 u68 68),Z2028,Z2028⟩,⟨Z2778,(R Z7583 u116 116),Z2778,Z2778⟩⟩,⟨⟨Z455,Z3759,Z455,Z455⟩,⟨Z1487,(R (R Z5666 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2197,Z6888,Z2197,Z2197⟩,⟨Z2916,(R Z7782 u116 116),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4081 u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1611,(R Z6002 u68 68),Z1611,Z1611⟩,⟨(R u109 Z2319 109),(R (R Z7077 u82 82) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1137 88),Z4879,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1939,Z6438,Z1939,Z1939⟩,⟨Z2639,(R Z7443 u82 82),Z2639,Z2639⟩⟩,⟨⟨Z320,Z3591,Z320,Z320⟩,⟨Z1314,(R (R Z5275 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2054,(R (R Z6787 u68 68) u82 82),Z2054,Z2054⟩,⟨Z2808,(R Z7613 u116 116),Z2808,Z2808⟩⟩,⟨⟨(R Z507 u78 78),Z3803,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1506,(R (R Z5754 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u43 Z2223 43),(R (R Z6941 u82 82) u116 116),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,Z7806,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4432 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6066,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2335 45),(R Z7158 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3188⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3434,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1172 u24 24),(R (R (R Z5016 u32 32) u96 96) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1970,Z6586,Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R (R Z7474 u82 82) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z345,Z3653,Z345,Z345⟩,⟨(R u92 Z1345 92),(R (R (R Z5470 u32 32) u96 96) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2072,(R Z6830 u68 68),Z2072,Z2072⟩,⟨Z2835,Z7698,Z2835,Z2835⟩⟩,⟨⟨(R u107 Z556 107),Z3833,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1529,(R (R Z5770 u32 32) u96 96),Z1529,Z1529⟩,⟨(R u107 Z2240 107),Z6983,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3002 43),(R Z7836 u116 116),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4569 u32 32) u96 96) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1779,Z6156,Z1779,Z1779⟩,⟨(R u16 Z2453 16),(R Z7222 u116 116),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3495,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1990,Z6658,Z1990,Z1990⟩,⟨Z2755,(R Z7513 u83 83),Z2755,Z2755⟩⟩,⟨⟨(R u16 Z368 16),Z3707,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1392 92),(R (R Z5550 u32 32) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6863 u68 68),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2861,(R Z7725 u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u45 Z637 45),Z3876,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (R Z5786 u32 32) u96 96) u124 124),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7012,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R Z3078 u28 28)⟩,⟨⟨Z1064,Z4616,Z1064,Z1064⟩,⟨(R u107 Z1830 107),(R Z6314 u82 82),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),Z7271,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36719 ok36719)
