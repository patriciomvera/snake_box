import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s22102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 711652306692849688) (lf 57349) (lf 57349)) (node (lf 11289650596080848748562) (lf 1004380791624548364) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5973385289) (lf 7010528436916257636364) (lf 5973385289) (lf 5973385289)) (node (lf 141304359002361) (lf 9445804925813288452156) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1138699) (lf 109955994943516) (lf 1138699) (lf 1138699)) (node (lf 66524279119897) (lf 950352991003951142) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 8707601874500905631764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 954862087250813074) (lf 9150512888952648220702) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97926681115943859833552900) (lf 1153037515701092412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676941) (lf 7231970443788607258660) (lf 15906676941) (lf 15906676941)) (lf 89620801110032)) (node (node (lf 1368227) (lf 1144050653250650156) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465414) (lf 9002776794681489833992) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130791) (lf 8560145027595900534826) (lf 16712130791) (lf 16712130791)) (lf 86864505847824))) (node (node (node (lf 1089541) (lf 1134990677302902808) (lf 1089541) (lf 1089541)) (node (lf 29140480991253) (lf 1062972117002059788) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 1098955282677432332) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 42334217707533) (lf 6442827804) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819194011) (lf 950362886877184042) (lf 12819194011) (lf 12819194011)) (node (lf 16443613413) (lf 1062930883168108564) (lf 16443613413) (lf 16443613413)) (lf 3359067)) (node (node (lf 3825410069) (lf 6442827816) (lf 3825410069) (lf 3825410069)) (node (lf 44535120437257) (lf 1099008065611399276) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105583) (lf 9445795905419894161444) (lf 2105583) (lf 2105583)) (lf 112155286593564)) (node (node (lf 88859811120685952419553314) (lf 139646433230894) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388905489) (lf 7674701293364533772296) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153058410315284712) (lf 1062947375842525234) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 136347495235600))) (node (node (node (lf 13221601413) (lf 7379517368183718068248) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573477) (lf 1071979316391034894) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 9445669791436188024844) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 113810124955787) (lf 136347495694364) (lf 113810124955787) (lf 113810124955787)) (node (lf 1423205656064065564) (lf 116010422566962) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 66527500509225) (lf 7010510435711887654948) (lf 66527500509225) (lf 66527500509225)) (lf 3342697)) (node (node (lf 10671579275) (lf 1135019264605519912) (lf 10671579275) (lf 10671579275)) (node (lf 13893214411) (lf 8781280757807751200776) (lf 13893214411) (lf 13893214411)) (node (lf 68727597867123) (lf 7674692302657953431590) (lf 68727597867123) (lf 68727597867123)) (lf 138551552344110)) (node (node (lf 57728185999397) (lf 9372080996614564446262) (lf 57728185999397) (lf 57728185999397)) (node (lf 102762089264516544363790356) (lf 6936615359831718608908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926889558125) (lf 1071960072789655608) (lf 70926889558125) (lf 70926889558125)) (lf 138546786975760))) (node (node (node (lf 22541666230281) (lf 9372062965723380514840) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407757334) (lf 1004400584444756004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095537232) (lf 765690005736996878) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162419)) (node (node (lf 3422724115) (lf 918821190502809630) (lf 3422724115) (lf 3422724115)) (node (lf 12819292319) (lf 129757338239032) (lf 12819292319) (lf 12819292319)) (node (lf 15906726091) (lf 7010564478907416199204) (lf 15906726091) (lf 15906726091)) (lf 3506553)) (node (node (lf 8191210140077751713934) (lf 139646432821292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306155323589) (lf 8707601867903835865096) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905641205973) (lf 9002812842170206535722) (lf 136905641205973) (lf 136905641205973)) (lf 1143997876691730448)) (node (node (lf 33538124849165) (lf 1004379691844468744) (lf 33538124849165) (lf 33538124849165)) (node (lf 1827033) (lf 7674584201973245181964) (lf 1827033) (lf 1827033)) (node (lf 9445872510601273245884) (lf 7674728343549600366652) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 116554675683344)))) (node (node (node (node (lf 1138821) (lf 6715326495137909162008) (lf 1138821) (lf 1138821)) (node (lf 16308936883) (lf 950350790235832332) (lf 16308936883) (lf 16308936883)) (node (lf 8120967257) (lf 9445498654650347634700) (lf 8120967257) (lf 8120967257)) (node (lf 17249067257) (lf 9445795919713545322558) (lf 17249067257) (lf 17249067257))) (node (node (lf 2885804043) (lf 136347495235612) (lf 2885804043) (lf 2885804043)) (node (lf 11511308765289750364184) (lf 1004406082137194534) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7047258181) (lf 6567806583544469602324) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 3691192343) (lf 1116979577060327454) (lf 3691192343) (lf 3691192343)) (node (lf 7822338331541218279556) (lf 1062972120357503038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 8781496945983028166692) (lf 1957999) (lf 1957999)) (lf 100066497314832)) (node (node (lf 29140078370853) (lf 1144024264971190318) (lf 29140078370853) (lf 29140078370853)) (node (lf 8191291231262545068174) (lf 936823494652919816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783927) (lf 8707908131370195288106) (lf 17114783927) (lf 17114783927)) (lf 918821190502694928))) (node (node (node (lf 4630585349) (lf 819738698689380376) (lf 4630585349) (lf 4630585349)) (node (lf 33538930286613) (lf 950349690858405902) (lf 33538930286613) (lf 33538930286613)) (node (lf 2056415) (lf 7674692288364302270476) (lf 2056415) (lf 2056415)) (lf 3178765)) (node (node (lf 81000834017453136196747268) (lf 98962489376796) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 855787295240175770) (lf 950367284923760682) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16443547813) (lf 7231970434992514236436) (lf 16443547813) (lf 16443547813)) (lf 3440993)) (node (node (lf 84122774184073) (lf 98962489376808) (lf 84122774184073) (lf 84122774184073)) (node (lf 128106595147913) (lf 1153055659186454644) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941713) (lf 6936741474914936373286) (lf 1941713) (lf 1941713)) (lf 89620801650718)) (node (node (lf 127005875298439) (lf 7527091336166825705524) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858317001) (lf 8560226073697495678984) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410180968664) (lf 9445579740334361378866) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 98959536521232))) (node (node (node (lf 1105927) (lf 9297978751853001097240) (lf 1105927) (lf 1105927)) (node (lf 134702859460757) (lf 950352989795991572) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369885) (lf 8781713105571002810380) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 113260302033034) (lf 1144050653250650140) (lf 113260302033034) (lf 113260302033034)) (node (lf 16980091061) (lf 1044951123972915250) (lf 16980091061) (lf 16980091061)) (node (lf 108807751456828358694338600) (lf 6567806592340562624548) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309933)) (node (node (lf 1946329101) (lf 1117009263874179112) (lf 1946329101) (lf 1946329101)) (node (lf 13893197963) (lf 6272559592575707807752) (lf 13893197963) (lf 13893197963)) (node (lf 68727329169461) (lf 9002857875967457067046) (lf 68727329169461) (lf 68727329169461)) (lf 83564762955792)) (node (node (lf 25841543503883) (lf 9371864833728054919240) (lf 25841543503883) (lf 25841543503883)) (node (lf 121510330671253) (lf 6051198665889813790732) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658419804) (lf 1153025966801928248) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 100062001020944))) (node (node (node (lf 79790579942186610048679940) (lf 86864505847836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1107989974220161190) (lf 1004406082002976804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106994141370981130044981282) (lf 1152999578522812430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 1220629) (lf 1144001175226777630) (lf 1220629) (lf 1220629)) (node (lf 2105535) (lf 140752454680632) (lf 2105535) (lf 2105535)) (node (lf 15772246187) (lf 8781451909986754379812) (lf 15772246187) (lf 15772246187)) (lf 3391869)) (node (node (lf 2080579601) (lf 100062001020972) (lf 2080579601) (lf 2080579601)) (node (lf 130306960629957) (lf 6936723444023752441864) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664330421) (lf 1044928579018096682) (lf 139104664330421) (lf 139104664330421)) (lf 3087237136)) (node (node (lf 11068532865973856059428) (lf 950352988990685192) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728711) (lf 9002749775282748817420) (lf 1728711) (lf 1728711)) (node (lf 115457138711704186634616894) (lf 9445615774628938547260) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1135043453861691408)))) (node (node (node (node (lf 1138823) (lf 83565836828696) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 950362884863918092) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 9445534683447366664204) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 9003074085033454960744) (lf 2105597) (lf 2105597))) (node (node (lf 13624254603) (lf 100059182366748) (lf 13624254603) (lf 13624254603)) (node (lf 12685041835) (lf 1044957720237375526) (lf 12685041835) (lf 12685041835)) (node (lf 7315693605) (lf 801722101290909716) (lf 7315693605) (lf 7315693605)) (lf 3359055)) (node (node (lf 10268893319) (lf 9372062969021915398174) (lf 10268893319) (lf 10268893319)) (node (lf 13893181639) (lf 1153044114113036368) (lf 13893181639) (lf 13893181639)) (node (lf 17114718443) (lf 9002866882067200196644) (lf 17114718443) (lf 17114718443)) (lf 89620398571544)) (node (node (lf 88255274414894044026257412) (lf 1135019264605519918) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712209) (lf 7010609499510527197192) (lf 1712209) (lf 1712209)) (node (lf 70926621122617) (lf 8781713122063677227050) (lf 70926621122617) (lf 70926621122617)) (lf 1116979577059786768))) (node (node (node (lf 4630683653) (lf 1143997876691894296) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864341) (lf 1004396184921784334) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728667) (lf 9002857861673805905932) (lf 1728667) (lf 1728667)) (lf 3326221)) (node (node (lf 13691363466) (lf 1135007169977434140) (lf 13691363466) (lf 13691363466)) (node (lf 1126003272882405530) (lf 1044957720505810986) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7047274535) (lf 9445579723841686962196) (lf 7047274535) (lf 7047274535)) (lf 3195235)) (node (node (lf 118757524684948) (lf 1116992771199516712) (lf 118757524684948) (lf 118757524684948)) (node (lf 119311039013001) (lf 6124949611188743929864) (lf 119311039013001) (lf 119311039013001)) (node (lf 1153052362330144976) (lf 846767993437749286) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 10939531308)) (node (node (lf 1035927981061849222) (lf 9298059833138968330294) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912791199944) (lf 9445669789237164769288) (lf 114912791199944) (lf 114912791199944)) (node (lf 16980599019) (lf 9003074055346641010738) (lf 16980599019) (lf 16980599019)) (lf 138546786959376))) (node (node (node (lf 9597689991) (lf 918817893310365720) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319574676) (lf 950367283447365652) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138553297895628) (lf 6125057700878335901710) (lf 138553297895628) (lf 138553297895628)) (lf 3211559)) (node (node (lf 1140973581) (lf 819741997224230942) (lf 1140973581) (lf 1140973581)) (node (lf 69823216672799) (lf 1153044112099770418) (lf 69823216672799) (lf 69823216672799)) (node (lf 16712016101) (lf 7674611236765148987428) (lf 16712016101) (lf 16712016101)) (lf 3342703)) (node (node (lf 85837127663780156267462668) (lf 1135043453861691432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 59928820162629) (lf 6125057697579801018376) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028083) (lf 8560226090190170095654) (lf 139104933028083) (lf 139104933028083)) (lf 83565970915344)) (node (node (lf 15771984011) (lf 1135019264605683788) (lf 15771984011) (lf 15771984011)) (node (lf 8117540287063797563540) (lf 8707529812508821061644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224719037) (lf 1062977062656868408) (lf 141304224719037) (lf 141304224719037)) (lf 109957605818384))) (node (node (node (lf 79791760605869320014209030) (lf 954849988058529820) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339772813353) (lf 1044957720103157796) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876163) (lf 8560136005003482988558) (lf 1876163) (lf 1876163)) (lf 3178809)) (node (node (lf 46732801187861) (lf 1134993975837835294) (lf 46732801187861) (lf 46732801187861)) (node (lf 581699) (lf 1004417078730031164) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 855774093315080228) (lf 68726792233005) (lf 68726792233005)) (lf 3359103)) (node (node (lf 6509797401) (lf 1144026463994478636) (lf 6509797401) (lf 6509797401)) (node (lf 8707854109071898132676) (lf 8707610875103090622472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150688575524852891828) (lf 7010609518202224869418) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 113254932381712)) (node (node (lf 61027123585067) (lf 122604673761288) (lf 61027123585067) (lf 61027123585067)) (node (lf 2023647) (lf 7010510422517748121612) (lf 2023647) (lf 2023647)) (node (lf 9445881521099197104318) (lf 9445669817824467091516) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 83565568294936)))) (node (node (node (node (lf 1335435) (lf 927825091356852248) (lf 1335435) (lf 1335435)) (node (lf 64325255864371) (lf 950367282910494732) (lf 64325255864371) (lf 64325255864371)) (node (lf 614427) (lf 936825693676175372) (lf 614427) (lf 614427)) (lf 3252619)) (node (node (lf 11476885643) (lf 138546786959388) (lf 11476885643) (lf 11476885643)) (node (lf 16845873323) (lf 1153044111294464038) (lf 16845873323) (lf 16845873323)) (node (lf 15906709733) (lf 9002812830075578630164) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 12282224791) (lf 100059182383144) (lf 12282224791) (lf 12282224791)) (node (lf 15503777927) (lf 1099005866588143720) (lf 15503777927) (lf 15503777927)) (node (lf 17114718415) (lf 8707908128071660404772) (lf 17114718415) (lf 17114718415)) (lf 10939105308)) (node (node (lf 1026919682161262724) (lf 1135020364117164078) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750412361) (lf 8707709954294892953608) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905775554793) (lf 9445831937515448074282) (lf 136905775554793) (lf 136905775554793)) (lf 109955994943504))) (node (node (node (lf 11074084997) (lf 1116976278525034520) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 1004417075643023374) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 8781505939988143390732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375385)) (node (node (lf 25840603766799) (lf 1117004865827602460) (lf 25840603766799) (lf 25840603766799)) (node (lf 68723570810925) (lf 1071979318270083114) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911015) (lf 6272640672762163413028) (lf 16040911015) (lf 16040911015)) (lf 3211625)) (node (node (lf 1269787) (lf 109957605818408) (lf 1269787) (lf 1269787)) (node (lf 8560262138234951729288) (lf 7010393326728413020168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443662515) (lf 1062940778772758566) (lf 16443662515) (lf 16443662515)) (lf 138549404860460)) (node (node (lf 31338833174537) (lf 1135007169977778230) (lf 31338833174537) (lf 31338833174537)) (node (lf 1990867) (lf 9445795890026731372552) (lf 1990867) (lf 1990867)) (node (lf 2089211) (lf 882808885621522488) (lf 2089211) (lf 2089211)) (lf 112155286683664))) (node (node (node (lf 11208351879) (lf 1116976278525444120) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 1004393987374891044) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 8707601871202370748430) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 1140957193) (lf 1134993975837786142) (lf 1140957193) (lf 1140957193)) (node (lf 2089151) (lf 116011630624824) (lf 2089151) (lf 2089151)) (node (lf 7449976939) (lf 9002776810074652622884) (lf 7449976939) (lf 7449976939)) (lf 3228021)) (node (node (lf 999886538786652302) (lf 112155286683692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100344827939109294114947084) (lf 6936714436824497684488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664576181) (lf 9003074048749571244070) (lf 139104664576181) (lf 139104664576181)) (lf 954846689523597328)) (node (node (lf 59926403964965) (lf 9298276019115222040654) (lf 59926403964965) (lf 59926403964965)) (node (lf 729159) (lf 6567779557548658819084) (lf 729159) (lf 729159)) (node (lf 9445872513900345131196) (lf 1153055653616320568) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1144026463994478608))) (node (node (node (lf 900803497552822404) (lf 1144001175226662940) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524279136297) (lf 1098994318561935396) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 6567779561946705330196) (lf 1892547) (lf 1892547)) (lf 3195197)) (node (node (lf 117108257235077) (lf 9297978755151535980574) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 1071979319478042684) (lf 1613893) (lf 1613893)) (node (lf 110016824868412175078228012) (lf 1071946878650089508) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473791)) (node (node (lf 319523) (lf 116554675683372) (lf 319523) (lf 319523)) (node (lf 8707854107422429315212) (lf 7231889363602151653384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 8707709972986590625834) (lf 8121147447) (lf 8121147447)) (lf 138546786828304)) (node (node (lf 61026049777679) (lf 1044957718224109576) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023575) (lf 9445480640251838119948) (lf 2023575) (lf 2023575)) (node (lf 70927023841401) (lf 9445777904215524180028) (lf 70927023841401) (lf 70927023841401)) (lf 954846689523630104))))) (node (node (node (node (node (lf 155655) (lf 711652306961285144) (lf 155655) (lf 155655)) (node (lf 11289920813158069854242) (lf 950340894631034892) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8120901717) (lf 7674611223571009454092) (lf 8120901717) (lf 8120901717)) (node (lf 17249067261) (lf 9445831947411052724284) (lf 17249067261) (lf 17249067261))) (node (node (lf 1006739467) (lf 112155286634524) (lf 1006739467) (lf 1006739467)) (node (lf 66524279021593) (lf 1004396186532397094) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876069) (lf 9002749779680795328532) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 7822230218758660702340) (lf 9298086841542593069086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 117111747322053) (lf 1153024867290570812) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980484301) (lf 7674692301558441803812) (lf 16980484301) (lf 16980484301)) (lf 107212987154448)) (node (node (lf 1400995) (lf 100062001020974) (lf 1400995) (lf 1400995)) (node (lf 100948774286038799349235726) (lf 9445498652451324379144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712130743) (lf 8707718980185845383210) (lf 16712130743) (lf 16712130743)) (lf 810734797835190288))) (node (node (node (lf 872488965) (lf 1143997876691861528) (lf 872488965) (lf 872488965)) (node (lf 64324987412517) (lf 1071979316256817164) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 1152998479011184652) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 42334217805837) (lf 136347495284764) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845889707) (lf 1004406082405629994) (lf 16845889707) (lf 16845889707)) (node (lf 15906676933) (lf 1098959680723943444) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 31337759285257) (lf 136347495284776) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259970569) (lf 1099008066416705644) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958097) (lf 9003083054849314373668) (lf 1958097) (lf 1958097)) (lf 13087014940)) (node (node (lf 88859811084653856798556166) (lf 1135043453861691438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395921) (lf 8707718961494147710984) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153058410315284696) (lf 1098976173398360114) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 138546786926608))) (node (node (node (lf 11074183301) (lf 7527091320773662916632) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573461) (lf 1099000914155307022) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241820701) (lf 8707908114877520871436) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 113810124955783) (lf 138546787385372) (lf 113810124955783) (lf 113810124955783)) (node (lf 1548469) (lf 122607492333618) (lf 1548469) (lf 1548469)) (node (lf 13282196222757368004680) (lf 8560036937906308562980) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178861)) (node (node (lf 1302683) (lf 1144026463994478632) (lf 1302683) (lf 1302683)) (node (lf 15772262603) (lf 9445363544462503018504) (lf 15772262603) (lf 15772262603)) (node (lf 68727597867093) (lf 8560136018197622521894) (lf 68727597867093) (lf 68727597867093)) (lf 98966986031156)) (node (node (lf 57727112224777) (lf 918844281589432392) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400632852) (lf 7010402336126691033100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926889558077) (lf 1098981670956531768) (lf 70926889558077) (lf 70926889558077)) (lf 139646432821264))) (node (node (node (lf 40133852274697) (lf 9372080980121890029592) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015642841255) (lf 116009483042852) (lf 105015642841255) (lf 105015642841255)) (node (lf 843877) (lf 6936741461720796839950) (lf 843877) (lf 843877)) (lf 3227955)) (node (node (lf 1812127763) (lf 86867861405726) (lf 1812127763) (lf 1812127763)) (node (lf 17114325175) (lf 130856849883192) (lf 17114325175) (lf 17114325175)) (node (lf 15906726059) (lf 7674647265562168016932) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 2080612377) (lf 918833285130780716) (lf 2080612377) (lf 2080612377)) (node (lf 114912724033677) (lf 8781388844198808289288) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905641205941) (lf 9445534699940041080874) (lf 136905641205941) (lf 136905641205941)) (lf 86863432089616)) (node (node (lf 59927477723173) (lf 1004380791356112904) (lf 59927477723173) (lf 59927477723173)) (node (lf 1777863) (lf 8560027917512914272268) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 8560172059089269456956) (lf 2089087) (lf 2089087)) (lf 136347495694352)))) (node (node (node (node (lf 1204357) (lf 711652310450946072) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 950352989259120652) (lf 12282388627) (lf 12282388627)) (node (lf 8120901657) (lf 801717703244398604) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 8707908145663846449220) (lf 2105599) (lf 2105599))) (node (node (lf 9597722763) (lf 138546786926620) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289616048152) (lf 1004407181648838694) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 7047258149) (lf 765693304271880212) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 3691241495) (lf 1134993975838244894) (lf 3691241495) (lf 3691241495)) (node (lf 8412634141899923931268) (lf 1071979319612260414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438094895) (lf 9002857874867945439268) (lf 69826438094895) (lf 69826438094895)) (lf 10939531280)) (node (node (lf 88255274414894044227608610) (lf 927853678659469358) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8781650092566125297806) (lf 1044909887320424456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781943) (lf 8781695107665167712298) (lf 16577781943) (lf 16577781943)) (lf 927828389891653648))) (node (node (node (lf 2483134469) (lf 83569326522392) (lf 2483134469) (lf 2483134469)) (node (lf 64325524332597) (lf 1004392886386851854) (lf 64325524332597) (lf 64325524332597)) (node (lf 1826971) (lf 8560136003903971360780) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 81000834017453136398098436) (lf 900819985864507420) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1126004373065187498) (lf 950373881993625642) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15369543845) (lf 8707709960891962720276) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 119307280490633) (lf 1116991671687872552) (lf 119307280490633) (lf 119307280490633)) (node (lf 128107132035269) (lf 1153055659991761012) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105577) (lf 8560054953404329705510) (lf 2105577) (lf 2105577)) (lf 107212987695134)) (node (node (lf 100066766635142) (lf 900818887963639860) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027448525) (lf 8707800026287440527368) (lf 14027448525) (lf 14027448525)) (node (lf 8523849851) (lf 9445588747533616136242) (lf 8523849851) (lf 8523849851)) (lf 100059182366736))) (node (node (node (lf 1006706695) (lf 9371765728147973521432) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 116008409301012) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 9003074034455920082956) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 113260302033030) (lf 1144052852273938460) (lf 113260302033030) (lf 113260302033030)) (node (lf 1564735) (lf 1062965522482430002) (lf 1564735) (lf 1564735)) (node (lf 13282196222757367775272) (lf 765702100364902436) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342701)) (node (node (lf 4093878293) (lf 136347495694376) (lf 4093878293) (lf 4093878293)) (node (lf 8634004080183119200394) (lf 6936642379230459625480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 112434676557187077582389300) (lf 9445579733737291612198) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 711652306021711888)) (node (node (lf 10994466657705893576714) (lf 9298276015816687157320) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 134705007206549) (lf 6567707499954620760076) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658288700) (lf 1062957271447273528) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1135007169977434128))) (node (node (node (lf 79791760533807327459983364) (lf 810734797835190300) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1107989974220161174) (lf 1004407181514620964) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 7010609502809062080526) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 29139004497941) (lf 927828389891784734) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105533) (lf 1004407183125233724) (lf 2105533) (lf 2105533)) (node (lf 9224444023324234301610) (lf 9002812838871671652388) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)) (node (node (lf 6509813785) (lf 1135007169977434156) (lf 6509813785) (lf 6509813785)) (node (lf 121509793800333) (lf 7010510420318724866056) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298276040563618513108) (lf 1062942977796014122) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 98959536390160)) (node (node (lf 34637770743847) (lf 1004396184519131144) (lf 34637770743847) (lf 34637770743847)) (node (lf 2023635) (lf 9445471633052583362572) (lf 2023635) (lf 2023635)) (node (lf 115457138711701987074490430) (lf 8560226102284798001212) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1144050653250650128)))) (node (node (node (node (lf 1204359) (lf 83565971046424) (lf 1204359) (lf 1204359)) (node (lf 33538930286643) (lf 1004406080392364044) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885001) (lf 846753699786588172) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 9445795942803289505896) (lf 2105593) (lf 2105593))) (node (node (lf 10403045515) (lf 112155286667292) (lf 10403045515) (lf 10403045515)) (node (lf 12685041819) (lf 1062965521677123622) (lf 12685041819) (lf 12685041819)) (node (lf 7852564549) (lf 6936777493816350752788) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 12282175639) (lf 9372080983420424912926) (lf 12282175639) (lf 12282175639)) (node (lf 15503794375) (lf 1062977069569114216) (lf 15503794375) (lf 15503794375)) (node (lf 16040943823) (lf 9445588739837034741796) (lf 16040943823) (lf 16040943823)) (lf 107212585041944)) (node (node (lf 98967120789636) (lf 1144026463994478638) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535523156041) (lf 7231970428395444469768) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306077753) (lf 9003074050948594499626) (lf 66528306077753) (lf 66528306077753)) (lf 1134993975837704208))) (node (node (node (lf 4630814725) (lf 900803493190025240) (lf 4630814725) (lf 4630814725)) (node (lf 33538661720085) (lf 122605076414478) (lf 33538661720085) (lf 33538661720085)) (node (lf 2056395) (lf 9445579719443640451084) (lf 2056395) (lf 2056395)) (lf 3178773)) (node (node (lf 112159649513604) (lf 918844280247222300) (lf 112159649513604) (lf 112159649513604)) (node (lf 1126004372394033306) (lf 1062965521945559082) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7449927719) (lf 9003074038853966594068) (lf 7449927719) (lf 7449927719)) (lf 3309923)) (node (node (lf 972861642219094152) (lf 1144014369366392872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8560262142083443769540) (lf 6272523563778688778248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852679219) (lf 855775192826708006) (lf 7852679219) (lf 7852679219)) (lf 13087014956)) (node (node (lf 31338833174565) (lf 918834385984782390) (lf 31338833174565) (lf 31338833174565)) (node (lf 696403) (lf 8707908112678497615880) (lf 696403) (lf 696403)) (node (lf 2072827) (lf 9445795913116475555890) (lf 2072827) (lf 2072827)) (lf 139646432804880))) (node (node (node (lf 10134560903) (lf 9371864807339775852568) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319459988) (lf 1044951121959649300) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794719) (lf 6272631653468280750094) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 44531361898509) (lf 927828389891735582) (lf 44531361898509) (lf 44531361898509)) (node (lf 69823216607263) (lf 116011093688376) (lf 69823216607263) (lf 69823216607263)) (node (lf 16712016073) (lf 8560054952304818077732) (lf 16712016073) (lf 16712016073)) (lf 3482023)) (node (node (lf 1302559) (lf 1144050653250650152) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 6272631650169745866760) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641320661) (lf 8707800042780114944038) (lf 136905641320661) (lf 136905641320661)) (lf 810731499300257808)) (node (node (lf 128654337392778) (lf 1144026463994642508) (lf 128654337392778) (lf 128654337392778)) (node (lf 9003002018649834406036) (lf 9002677717688710758412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664527069) (lf 1071986461069115448) (lf 139104664527069) (lf 139104664527069)) (lf 1135017065582231568))) (node (node (node (lf 79791760605869320014209028) (lf 86867861291036) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339772813337) (lf 1062965521542905892) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876131) (lf 8707709957593427836942) (lf 1876131) (lf 1876131)) (lf 3211577)) (node (node (lf 83417800140907063963435012) (lf 1144001175226794014) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1614019) (lf 1044951124644003900) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590604) (lf 936838887815708708) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3383707)) (node (node (lf 6509797393) (lf 113256140750892) (lf 6509797393) (lf 6509797393)) (node (lf 8117504253868195217548) (lf 9445480638052814864392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298262528114529304756) (lf 7231970447087142141994) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 116553869918224)) (node (node (lf 61026049810447) (lf 950362884595482632) (lf 61026049810447) (lf 61026049810447)) (node (lf 1826967) (lf 8560036924712169029644) (lf 1826967) (lf 1826967)) (node (lf 9445881518900173848766) (lf 8707908141265799938108) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 83565836730392)))) (node (node (node (node (lf 1597579) (lf 954846689523728408) (lf 1597579) (lf 1597579)) (node (lf 33538661834789) (lf 950373879980359692) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608356753915930) (lf 1044912086343680012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3285391)) (node (node (lf 13624500363) (lf 139646432804892) (lf 13624500363) (lf 13624500363)) (node (lf 12819259563) (lf 950357389318963242) (lf 12819259563) (lf 12819259563)) (node (lf 16443580645) (lf 9445534687845413175316) (lf 16443580645) (lf 16443580645)) (lf 3490133)) (node (node (lf 12282159239) (lf 109955994992680) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 1153049062116687976) (lf 1646665) (lf 1646665)) (node (lf 1144045712696983758) (lf 9003056033251550101540) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13086605340)) (node (node (lf 1026919682161262724) (lf 1144027563506122798) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523123217) (lf 8781496930589865377800) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303956283625) (lf 846774590507515954) (lf 141303956283625) (lf 141303956283625)) (lf 112155286634512))) (node (node (node (lf 13221568645) (lf 1134990677302951960) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593222676) (lf 1044957718626762766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510321749) (lf 8560172032700990390284) (lf 6510321749) (lf 6510321749)) (lf 3293467)) (node (node (lf 43432789811215) (lf 1135019264605519900) (lf 43432789811215) (lf 43432789811215)) (node (lf 68723570810909) (lf 1098994318964588586) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 6567788577942053109796) (lf 16577781927) (lf 16577781927)) (lf 3228009)) (node (node (lf 2080612379) (lf 1117002666804314152) (lf 2080612379) (lf 2080612379)) (node (lf 8560262142083443769480) (lf 7674476113383164837896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846315699) (lf 1153012772662345766) (lf 16846315699) (lf 16846315699)) (lf 138551552344108)) (node (node (lf 57728185999399) (lf 1144014369366736950) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728659) (lf 6051171644292049518604) (lf 1728659) (lf 1728659)) (node (lf 2056435) (lf 936852081955274808) (lf 2056435) (lf 2056435)) (lf 113254932529168))) (node (node (node (lf 13356032135) (lf 1134990677303361560) (lf 13356032135) (lf 13356032135)) (node (lf 34638441930791) (lf 950352990869733412) (lf 34638441930791) (lf 34638441930791)) (node (lf 2089183) (lf 9445471634152094990350) (lf 2089183) (lf 2089183)) (lf 3195179)) (node (node (lf 44531361882121) (lf 1144001175226744862) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292319) (lf 127557509644344) (lf 12819292319) (lf 12819292319)) (node (lf 7315742763) (lf 9445498667844487168036) (lf 7315742763) (lf 7315742763)) (lf 3252619)) (node (node (lf 999903581552459926) (lf 113254932529196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912724082829) (lf 7010501413119470108680) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028069) (lf 9445795906519405789222) (lf 139104933028069) (lf 139104933028069)) (lf 83569326358544)) (node (node (lf 33538124898317) (lf 1135043453861691488) (lf 33538124898317) (lf 33538124898317)) (node (lf 974937) (lf 738667308461096972) (lf 974937) (lf 974937)) (node (lf 9445872513900345000124) (lf 8560145037491505184828) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1117005965339246608))) (node (node (node (lf 109960357789828) (lf 2953117724) (lf 109960357789828) (lf 109960357789828)) (node (lf 66524279136281) (lf 1099000915631702052) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 738671706507608084) (lf 1990891) (lf 1990891)) (lf 3244349)) (node (node (lf 117110136316053) (lf 900806793335734302) (lf 117110136316053) (lf 117110136316053)) (node (lf 46734412161093) (lf 1098994320172548156) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980484331) (lf 1098968476816965668) (lf 16980484331) (lf 16980484331)) (lf 3506559)) (node (node (lf 352291) (lf 138546787385388) (lf 352291) (lf 352291)) (node (lf 8707854109071898083468) (lf 7674611221371986198536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800631) (lf 8781496949281563050026) (lf 8523800631) (lf 8523800631)) (lf 139646432673808)) (node (node (lf 61027123585039) (lf 1062972116733624328) (lf 61027123585039) (lf 61027123585039)) (node (lf 9076798002143725928598) (lf 6567806579146423091212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70927023841377) (lf 8781713131959281877052) (lf 70927023841377) (lf 70927023841377)) (lf 83569326391320))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 711652307095502872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92487031301390908245950482) (lf 1004384090159480844) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385241) (lf 8560054939110678544396) (lf 5973385241) (lf 5973385241)) (node (lf 17249067261) (lf 8707908142365311565886) (lf 17249067261) (lf 17249067261))) (node (node (lf 1812045835) (lf 113254932480028) (lf 1812045835) (lf 1812045835)) (node (lf 11511025036863824265240) (lf 122606687027238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7315726437) (lf 9445471637450629873684) (lf 7315726437) (lf 7315726437)) (lf 3195205)) (node (node (lf 954862087049461892) (lf 9371873817837565493278) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377247941) (lf 1153044112770859068) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590605) (lf 8560136017098110894116) (lf 139104127590605) (lf 139104127590605)) (lf 10939072528)) (node (node (lf 1466531) (lf 1135007169977434158) (lf 1466531) (lf 1466531)) (node (lf 131405666967695) (lf 7674647250169005228040) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114783987) (lf 9002866885365735079978) (lf 17114783987) (lf 17114783987)) (lf 819741997224149008))) (node (node (node (lf 1409359877) (lf 83565971079192) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412501) (lf 1098994316951322636) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 7010609501709550452748) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 80999653353768227677749252) (lf 138546786975772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013887643) (lf 950363986388828202) (lf 12013887643) (lf 12013887643)) (node (lf 15906676901) (lf 1153002877057695764) (lf 15906676901) (lf 15906676901)) (lf 3375457)) (node (node (lf 3825410057) (lf 138546786975784) (lf 3825410057) (lf 3825410057)) (node (lf 57729796874249) (lf 1153051261945249900) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941737) (lf 9445831934216913190948) (lf 1941737) (lf 1941737)) (lf 138549404860444)) (node (node (lf 88859811120682653817520134) (lf 1144050653250650158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750363153) (lf 7674728314962298044424) (lf 53331750363153) (lf 53331750363153)) (node (lf 1121531563521933528) (lf 1153019369732112434) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 139646432772112))) (node (node (node (lf 13221666949) (lf 819738701508034584) (lf 13221666949) (lf 13221666949)) (node (lf 103915996881045) (lf 1153044109683851278) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369933) (lf 9003056020057410568204) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 86871016292486) (lf 139646433230876) (lf 86871016292486) (lf 86871016292486)) (node (lf 2072765) (lf 950362887414054962) (lf 2072765) (lf 2072765)) (node (lf 13282196222757368004648) (lf 8707610890496253411364) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195245)) (node (node (lf 1269907) (lf 1135020364117164072) (lf 1269907) (lf 1269907)) (node (lf 13758980235) (lf 6936615357632695353352) (lf 13758980235) (lf 13758980235)) (node (lf 68727597867061) (lf 8707709970787567370278) (lf 68727597867061) (lf 68727597867061)) (lf 100066497658934)) (node (node (lf 57728185999369) (lf 9150503904843137646664) (lf 57728185999369) (lf 57728185999369)) (node (lf 102762974726246480931749908) (lf 8559928838321111941132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926889492541) (lf 1153024867290284088) (lf 70926889492541) (lf 70926889492541)) (lf 819754091852234768))) (node (node (node (lf 40134926016521) (lf 86864103194652) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015642742935) (lf 122606552809508) (lf 105015642742935) (lf 105015642742935)) (node (lf 942183) (lf 8707628892800135020558) (lf 942183) (lf 942183)) (lf 3277107)) (node (node (lf 10403094675) (lf 1116979577059901470) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 134154579509304) (lf 17114325151) (lf 17114325151)) (node (lf 16040943787) (lf 8560090981101837107236) (lf 16040943787) (lf 16040943787)) (lf 3219847)) (node (node (lf 2080612369) (lf 98962489376812) (lf 2080612369) (lf 2080612369)) (node (lf 121510062301325) (lf 9445471630853560107016) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905641074869) (lf 846770192461004842) (lf 136905641074869) (lf 136905641074869)) (lf 2684583952)) (node (node (lf 59926403915789) (lf 950340894362599432) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023641) (lf 8707601870102859120652) (lf 2023641) (lf 2023641)) (node (lf 70927023726655) (lf 8707746011679214305340) (lf 70927023726655) (lf 70927023726655)) (lf 138546787385360)))) (node (node (node (node (lf 1335429) (lf 9150296712871999160344) (lf 1335429) (lf 1335429)) (node (lf 16308953267) (lf 950357387305697292) (lf 16308953267) (lf 16308953267)) (node (lf 14564368585) (lf 6936777489418304241676) (lf 14564368585) (lf 14564368585)) (node (lf 17249050873) (lf 9445795923012080205892) (lf 17249050873) (lf 17249050873))) (node (node (lf 10403029131) (lf 139646432772124) (lf 10403029131) (lf 10403029131)) (node (lf 12819341491) (lf 1004410480183771174) (lf 12819341491) (lf 12819341491)) (node (lf 7852630117) (lf 6936741465019331723284) (lf 7852630117) (lf 7852630117)) (lf 3424585)) (node (node (lf 10268893331) (lf 1144001175227203614) (lf 10268893331) (lf 10268893331)) (node (lf 8412670170696942895236) (lf 1062965523690389572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503584176538450182222) (lf 9445579732637779984420) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 13087014928)) (node (node (lf 88255274378863047984037892) (lf 112156629106734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125265038) (lf 1062924286098341896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 9003056036550084984874) (lf 2039929) (lf 2039929)) (lf 954849988058529808))) (node (node (node (lf 4630618117) (lf 1116976278525018136) (lf 4630618117) (lf 4630618117)) (node (lf 31339638464533) (lf 1004393985898496014) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728715) (lf 8707709956493916209164) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 9463480452) (lf 918834384642424860) (lf 9463480452) (lf 9463480452)) (node (lf 1126004373065187482) (lf 1004417077522071594) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1892455) (lf 8781496937186935144468) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 84122707067016) (lf 1144013269854748712) (lf 84122707067016) (lf 84122707067016)) (node (lf 114912455598217) (lf 5460866824533992112136) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908945) (lf 8707628905994274553894) (lf 1908945) (lf 1908945)) (lf 10939531304)) (node (node (lf 126456052375714) (lf 1135006070466150452) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027448521) (lf 8781587002582412951560) (lf 14027448521) (lf 14027448521)) (node (lf 17114833147) (lf 9003056040948131495986) (lf 17114833147) (lf 17114833147)) (lf 6442811408))) (node (node (node (lf 2617319431) (lf 7527172385566955733016) (lf 2617319431) (lf 2617319431)) (node (lf 846776247694688404) (lf 950362885400789012) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980353237) (lf 9445795892225754628108) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 927828394254614662) (lf 86864371712030) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638307647519) (lf 1098994319501459506) (lf 34638307647519) (lf 34638307647519)) (node (lf 13282196222757233557544) (lf 6936741473815424745508) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162479)) (node (node (lf 4093878285) (lf 138546787385384) (lf 4093878285) (lf 4093878285)) (node (lf 1679437) (lf 7674512142180183867400) (lf 1679437) (lf 1679437)) (node (lf 112434528969722038816768052) (lf 8707718977986822127654) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 83565568262160)) (node (node (lf 90068884478223274941366282) (lf 9298086866831360507980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470204565) (lf 666609714423037964) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672121417788) (lf 1044949469739221048) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1144014369366392848))) (node (node (node (lf 79791760605864921497911300) (lf 819741997224149020) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107986125593821334) (lf 950373881590972452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 7231970431693979353102) (lf 1925349) (lf 1925349)) (lf 3408183)) (node (node (lf 46731190542357) (lf 86867861422110) (lf 46731190542357) (lf 46731190542357)) (node (lf 17181425852) (lf 950367286131720252) (lf 17181425852) (lf 17181425852)) (node (lf 1941613) (lf 9445534696641506197540) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 6509813777) (lf 1144014369366392876) (lf 6509813777) (lf 6509813777)) (node (lf 130305886822541) (lf 7674593206973476683784) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040563618513076) (lf 1098971775351849002) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 100059182235664)) (node (node (lf 25841409253391) (lf 950357387037261832) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728663) (lf 747674507715854348) (lf 1728663) (lf 1728663)) (node (lf 9445881521099734106334) (lf 8707800054874742849596) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1144052852273938448)))) (node (node (node (node (lf 1335431) (lf 810731499300388888) (lf 1335431) (lf 1335431)) (node (lf 31339638579237) (lf 950363984375562252) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564270233) (lf 855760899175546892) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 9445831973799331790956) (lf 3187075) (lf 3187075))) (node (node (lf 11476787339) (lf 6442811420) (lf 11476787339) (lf 11476787339)) (node (lf 16845873331) (lf 1062972118746890278) (lf 16845873331) (lf 16845873331)) (node (lf 7852564517) (lf 7010564470111323176980) (lf 7852564517) (lf 7852564517)) (lf 3244369)) (node (node (lf 10671546515) (lf 3087368232) (lf 10671546515) (lf 10671546515)) (node (lf 15503843527) (lf 1062977070374420584) (lf 15503843527) (lf 15503843527)) (node (lf 17114718439) (lf 8707800041680603316260) (lf 17114718439) (lf 17114718439)) (lf 107212987154460)) (node (node (lf 125356406513826) (lf 113256140750894) (lf 125356406513826) (lf 125356406513826)) (node (lf 53331750412365) (lf 7674692286165279014920) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926621024313) (lf 9445795908718429044778) (lf 70926621024313) (lf 70926621024313)) (lf 1144001175226662928))) (node (node (node (lf 9463472261) (lf 918817891967942680) (lf 9463472261) (lf 9463472261)) (node (lf 64325524299813) (lf 1004406080526581774) (lf 64325524299813) (lf 64325524299813)) (node (lf 1663131) (lf 8560145011103226118156) (lf 1663131) (lf 1663131)) (lf 3195157)) (node (node (lf 13691363460) (lf 109957605818396) (lf 13691363460) (lf 13691363460)) (node (lf 1548349) (lf 1062972119015325738) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 9445795896623801139220) (lf 16040927463) (lf 16040927463)) (lf 3342691)) (node (node (lf 118757524684936) (lf 918844280247222312) (lf 118757524684936) (lf 118757524684936)) (node (lf 7969930299079227113608) (lf 630578718380752904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577896691) (lf 936839987327336486) (lf 16577896691) (lf 16577896691)) (lf 136350381572140)) (node (node (lf 22542605918217) (lf 9298077847537477845046) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745107) (lf 8781713103371979554824) (lf 1745107) (lf 1745107)) (node (lf 17114816755) (lf 9445831941913494585394) (lf 17114816755) (lf 17114816755)) (lf 100059182383120))) (node (node (node (lf 11208302727) (lf 927825092565123096) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 1062965520469164052) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 738668407972724750) (lf 778319) (lf 778319)) (lf 3260711)) (node (node (lf 44531361898505) (lf 86867861372958) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564855) (lf 122608163455032) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425608) (lf 8707628904894762926116) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178869)) (node (node (lf 4228112399) (lf 1144052852273938472) (lf 4228112399) (lf 4228112399)) (node (lf 59928820162573) (lf 6567779555349635563528) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641320629) (lf 8707908129171172032550) (lf 136905641320629) (lf 136905641320629)) (lf 819738698689216528)) (node (node (lf 33538124898341) (lf 1117005965339394126) (lf 33538124898341) (lf 33538124898341)) (node (lf 9002984002601856041108) (lf 6125057699778824273932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664527037) (lf 1099008059235991608) (lf 139104664527037) (lf 139104664527037)) (lf 112156629106704))) (node (node (node (lf 110511187370119) (lf 1116979577059786780) (lf 110511187370119) (lf 110511187370119)) (node (lf 66524279136309) (lf 1062972118612672548) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 8781496933888400261134) (lf 1925351) (lf 1925351)) (lf 3277113)) (node (node (lf 83418980840614172431630340) (lf 810734800788160542) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630403) (lf 1062965523153518652) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 1044925280483213348) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408255)) (node (node (lf 6509764625) (lf 1117005965339246636) (lf 6509764625) (lf 6509764625)) (node (lf 8707800064226900869260) (lf 765686707202113544) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298276040562678857908) (lf 7674692304856976687146) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6442680336)) (node (node (lf 34637770711055) (lf 1004406080123928584) (lf 34637770711055) (lf 34637770711055)) (node (lf 2023623) (lf 8707610877302113878028) (lf 2023623) (lf 2023623)) (node (lf 9408965512754617893054) (lf 8781695117560772362300) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 810731499300290584)))) (node (node (node (node (lf 1335443) (lf 83569326489624) (lf 1335443) (lf 1335443)) (node (lf 33538661834773) (lf 1044951121422778380) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827037) (lf 1062926485121597452) (lf 1827037) (lf 1827037)) (lf 3293443)) (node (node (lf 1155085) (lf 112155286683676) (lf 1155085) (lf 1155085)) (node (lf 12819259547) (lf 116009885696042) (lf 12819259547) (lf 12819259547)) (node (lf 15638241477) (lf 846758097833099284) (lf 15638241477) (lf 15638241477)) (lf 3539285)) (node (node (lf 1253401) (lf 112155286683688) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 1071986467847127148) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958125) (lf 8781713118765142343716) (lf 1958125) (lf 1958125)) (lf 98966985670684)) (node (node (lf 1368103) (lf 136347495694382) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 9002857859474782650376) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641238745) (lf 855781789896474674) (lf 136905641238745) (lf 136905641238745)) (lf 113254932480016))) (node (node (node (lf 10000375941) (lf 1143997876691910680) (lf 10000375941) (lf 10000375941)) (node (lf 103915996995749) (lf 1062965520066510862) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510321741) (lf 9445615748240659480588) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 43433863553039) (lf 1144026463994478620) (lf 43433863553039) (lf 43433863553039)) (node (lf 68723570745373) (lf 1153037514493132842) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 747687701855387684) (lf 15503777959) (lf 15503777959)) (lf 3260777)) (node (node (lf 10404098780955983101962) (lf 112156629106728) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8560262142083443753096) (lf 8559919828922833928200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224480056519836713138) (lf 7010609516003201613862) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087014958)) (node (node (lf 57727112241161) (lf 9298276005921082507318) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 6272532573176966791180) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 1044938474622779448) (lf 2056427) (lf 2056427)) (lf 6442827792))) (node (node (node (lf 7305658333200028598407) (lf 1143997876692320280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638307680295) (lf 1004396186398179364) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826975) (lf 6936723447322287325198) (lf 1826975) (lf 1826975)) (lf 3244331)) (node (node (lf 5435957261) (lf 86864505962526) (lf 5435957261) (lf 5435957261)) (node (lf 17114325175) (lf 127558314950712) (lf 17114325175) (lf 17114325175)) (node (lf 7449960491) (lf 801730897383931940) (lf 7449960491) (lf 7449960491)) (lf 3408249)) (node (node (lf 999903581552459918) (lf 6442827820) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 130305886871749) (lf 7674584199774221926408) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028053) (lf 801734195918815274) (lf 139104933028053) (lf 139104933028053)) (lf 1116976278524854288)) (node (node (lf 59927477723179) (lf 1144050653250650208) (lf 59927477723179) (lf 59927477723179)) (node (lf 103367511432038938879508502) (lf 6936714439023520940044) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445872513899808129212) (lf 8707718990081450033212) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1135020364117164048))) (node (node (node (lf 109961364447366) (lf 3087335452) (lf 109961364447366) (lf 109961364447366)) (node (lf 31339638497305) (lf 1153037514090479652) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925283) (lf 6936714443421567451156) (lf 1925283) (lf 1925283)) (lf 3277117)) (node (node (lf 810731505810817156) (lf 918821191845249054) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926681079912863791333380) (lf 1099000917242314812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726093) (lf 1153011673150717988) (lf 15906726093) (lf 15906726093)) (lf 107212584452112)) (node (node (lf 417827) (lf 139646433230892) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 8560054936911655288840) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 9002857878166480322602) (lf 16712130803) (lf 16712130803)) (lf 86864103194640)) (node (node (lf 30240126951443) (lf 1071979315988381704) (lf 30240126951443) (lf 30240126951443)) (node (lf 1777753) (lf 765688906225369100) (lf 1777753) (lf 1777753)) (node (lf 70927023808609) (lf 9003074060844199149628) (lf 70927023808609) (lf 70927023808609)) (lf 1134990677302804504))))) (node (node (node (node (node (lf 1106053) (lf 6641539518842936737816) (lf 1106053) (lf 1106053)) (node (lf 12282405043) (lf 1004392886252634124) (lf 12282405043) (lf 12282405043)) (node (lf 6510288969) (lf 8707628891700623392780) (lf 6510288969) (lf 6510288969)) (node (lf 17249067257) (lf 9003074061943710777406) (lf 17249067257) (lf 17249067257))) (node (node (lf 2885787659) (lf 6442778652) (lf 2885787659) (lf 2885787659)) (node (lf 11511308765289750364200) (lf 950362886608748582) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852597349) (lf 6936723450620822208532) (lf 7852597349) (lf 7852597349)) (lf 3227973)) (node (node (lf 954862087250813060) (lf 954849988864278558) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8412670172896167502018) (lf 1004417078864248894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1135037413930598604) (lf 8707709969688055742500) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 13086605328)) (node (node (lf 1351717) (lf 1117002666804314158) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 846751500763332616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783975) (lf 8707800044979138199594) (lf 17114783975) (lf 17114783975)) (lf 900806791724777488))) (node (node (node (lf 2483101701) (lf 810731499300421656) (lf 2483101701) (lf 2483101701)) (node (lf 33538930286629) (lf 1153044109549633548) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827019) (lf 7231970430594467725324) (lf 1827019) (lf 1827019)) (lf 3326217)) (node (node (lf 81000833945388945089052676) (lf 139646432821276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16845791403) (lf 1004407181917274154) (lf 16845791403) (lf 16845791403)) (node (lf 16443547845) (lf 7010609506107596963860) (lf 16443547845) (lf 16443547845)) (lf 3408225)) (node (node (lf 84628054252196339615170568) (lf 139646432821288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 99135164195684672269221896) (lf 1153052361456877678) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105581) (lf 765703199876530214) (lf 2105581) (lf 2105581)) (lf 810737553727979550)) (node (node (lf 88859811120685952352403462) (lf 1144052852273938478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396576851988690042896) (lf 8707745983091911983112) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058410315186392) (lf 9002857882564526833714) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 3087368208))) (node (node (node (lf 13221798021) (lf 9150404799263056248856) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460773) (lf 950350790772703252) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241755165) (lf 9445777877827245113356) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 113259295359110) (lf 1135043453861691420) (lf 113259295359110) (lf 113259295359110)) (node (lf 16980091061) (lf 950367285460631602) (lf 16980091061) (lf 16980091061)) (node (lf 13282128667113555558440) (lf 9445480653445977653284) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244397)) (node (node (lf 1269899) (lf 1144027563506122792) (lf 1269899) (lf 1269899)) (node (lf 15772278987) (lf 7674485120582419595272) (lf 15772278987) (lf 15772278987)) (node (lf 66528305913909) (lf 8781496947082539794470) (lf 66528305913909) (lf 66528305913909)) (lf 918844280247222307)) (node (node (lf 1400875) (lf 9298077857433082495048) (lf 1400875) (lf 1400875)) (node (lf 134704738771093) (lf 8707502790911056789516) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329366077) (lf 1062953972912341048) (lf 68727329366077) (lf 68727329366077)) (lf 98962489376784))) (node (node (node (lf 40134926082057) (lf 86864371630108) (lf 40134926082057) (lf 40134926082057)) (node (lf 855784546461073558) (lf 950362886474530852) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942187) (lf 846754799298215950) (lf 942187) (lf 942187)) (lf 3326259)) (node (node (lf 12013707411) (lf 1134993975837818910) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 134155384815672) (lf 1564861) (lf 1564861)) (node (lf 16846250155) (lf 8707664933691781955620) (lf 16846250155) (lf 16846250155)) (lf 3375485)) (node (node (lf 6509813789) (lf 918834384642424876) (lf 6509813789) (lf 6509813789)) (node (lf 130306155323533) (lf 747672308692598792) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664461493) (lf 882798990016839722) (lf 139104664461493) (lf 139104664461493)) (lf 2953019408)) (node (node (lf 59927477723149) (lf 1004392885984198664) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777815) (lf 8781388846397831544844) (lf 1777815) (lf 1777815)) (node (lf 115457138711704186634747998) (lf 8781532987974186729532) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 139646433230864)))) (node (node (node (node (lf 1597573) (lf 9297870665461944008728) (lf 1597573) (lf 1597573)) (node (lf 8929043885775664726162) (lf 116007872430092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885013) (lf 9002812825677532119052) (lf 16711885013) (lf 16711885013)) (node (lf 17249050873) (lf 8707908152260916215888) (lf 17249050873) (lf 17249050873))) (node (node (lf 11476770955) (lf 3087368220) (lf 11476770955) (lf 11476770955)) (node (lf 12819341483) (lf 1004417077253636134) (lf 12819341483) (lf 12819341483)) (node (lf 7315693637) (lf 9002776801278559600660) (lf 7315693637) (lf 7315693637)) (lf 3490125)) (node (node (lf 10671562903) (lf 9298275992726942973982) (lf 10671562903) (lf 10671562903)) (node (lf 8412670172895966150788) (lf 1062972121565462608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503516619794991923246) (lf 8707718976887310499876) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 107212584484888)) (node (node (lf 88255274414891845003001860) (lf 1117004865827602478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 1152996279987929096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122665) (lf 9445777894319919530026) (lf 70926621122665) (lf 70926621122665)) (lf 86867861291024))) (node (node (node (lf 2483200005) (lf 1134990677302935576) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864357) (lf 950352989393338382) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056403) (lf 8781496932788888633356) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 112159649513604) (lf 100062001020956) (lf 112159649513604) (lf 112159649513604)) (node (lf 1126004373065121946) (lf 1044951123436044330) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7449944167) (lf 9002857866071852417044) (lf 7449944167) (lf 7449944167)) (lf 3162467)) (node (node (lf 972861642219094152) (lf 100062001020968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128106595131529) (lf 6051162634893771505672) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105553) (lf 9002776811174164250662) (lf 2105553) (lf 2105553)) (lf 112161125400620)) (node (node (lf 126455045701766) (lf 7527172402059630149686) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027432137) (lf 9002947931467330224136) (lf 14027432137) (lf 14027432137)) (node (lf 16980599027) (lf 9445777898717966041138) (lf 16980599027) (lf 16980599027)) (lf 136347495268368))) (node (node (node (lf 2617368583) (lf 900803494800850968) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574692) (lf 1004407180440879124) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 9445831921022773657612) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 9346855575561) (lf 86864505929758) (lf 9346855575561) (lf 9346855575561)) (node (lf 69823216672815) (lf 1099000916571226162) (lf 69823216672815) (lf 69823216672815)) (node (lf 16712016103) (lf 7010528450110397169700) (lf 16712016103) (lf 16712016103)) (lf 3285391)) (node (node (lf 33537050976269) (lf 139646433230888) (lf 33537050976269) (lf 33537050976269)) (node (lf 59928551710733) (lf 8707529810309797806088) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434676557187076642734132) (lf 9445588740936546369574) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 83565836697616)) (node (node (lf 10994736873683535806474) (lf 1117004865827766348) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9003002018649834406084) (lf 6936642381429482881036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224719085) (lf 1062963868517138488) (lf 141304224719085) (lf 141304224719085)) (lf 918844280247222288))) (node (node (node (lf 79791760605869319544422404) (lf 927828389891653660) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1107989974220062870) (lf 1004417077119418404) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990885) (lf 7674692289463813898254) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 46732801155093) (lf 1116979577059917854) (lf 46732801155093) (lf 46732801155093)) (node (lf 565315) (lf 950373883201585212) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 846766893926121508) (lf 68726792478765) (lf 68726792478765)) (lf 3506557)) (node (node (lf 1946361873) (lf 927853678659469356) (lf 1946361873) (lf 1946361873)) (node (lf 130306960629901) (lf 8560036922513145774088) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298276040563618382004) (lf 1153014971685601322) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 112155286536208)) (node (node (lf 61026049810471) (lf 116007603994632) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827015) (lf 6936723446222775697420) (lf 1827015) (lf 1827015)) (node (lf 9445881521099733975230) (lf 8781587031169715273788) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 711652306021744664)))) (node (node (node (node (lf 1204363) (lf 918817891967893528) (lf 1204363) (lf 1204363)) (node (lf 31339638579221) (lf 1004407179904008204) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711884953) (lf 882782497342423052) (lf 16711884953) (lf 16711884953)) (lf 3219847)) (node (node (lf 13624270987) (lf 136347495268380) (lf 13624270987) (lf 13624270987)) (node (lf 12684976283) (lf 1071979318001647654) (lf 12684976283) (lf 12684976283)) (node (lf 6778560549) (lf 8707664924895688933396) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 10671546503) (lf 6442811432) (lf 10671546503) (lf 10671546503)) (node (lf 13893165191) (lf 1071984269629177960) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 9002947946860493013028) (lf 16040911055) (lf 16040911055)) (lf 10939072540)) (node (node (lf 125355399856260) (lf 1117005965339246638) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523155985) (lf 8560136001704948105224) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643749955258445950812216) (lf 9003083058147849257002) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3087335440))) (node (node (node (lf 10000343173) (lf 83569326538776) (lf 10000343173) (lf 10000343173)) (node (lf 64325524299797) (lf 1004407180038225934) (lf 64325524299797) (lf 64325524299797)) (node (lf 2056347) (lf 8707718963693170966540) (lf 2056347) (lf 2056347)) (lf 3277077)) (node (node (lf 1171471) (lf 112156629106716) (lf 1171471) (lf 1171471)) (node (lf 33538661785629) (lf 1071972721200316458) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 9445831925420820168724) (lf 15638257831) (lf 15638257831)) (lf 3178857)) (node (node (lf 118757524668552) (lf 927851479636181032) (lf 118757524668552) (lf 118757524668552)) (node (lf 8560226109437932765320) (lf 6936606350433440595976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846332147) (lf 1044926379994841126) (lf 16846332147) (lf 16846332147)) (lf 136352529055788)) (node (node (lf 57727112241189) (lf 1116992771199860790) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 9003074032256896827400) (lf 1728707) (lf 1728707)) (node (lf 17114816747) (lf 855787287454646328) (lf 17114816747) (lf 17114816747)) (lf 109955994992656))) (node (node (node (lf 13355786375) (lf 954846690329395224) (lf 13355786375) (lf 13355786375)) (node (lf 34638441930803) (lf 1098994317488193556) (lf 34638441930803) (lf 34638441930803)) (node (lf 1040479) (lf 6936714440123032567822) (lf 1040479) (lf 1040479)) (lf 3326247)) (node (node (lf 5435957263) (lf 1116979577059868702) (lf 5435957263) (lf 5435957263)) (node (lf 1564831) (lf 122608297689144) (lf 1564831) (lf 1564831)) (node (lf 1925227) (lf 8781415881189735350308) (lf 1925227) (lf 1925227)) (lf 3195253)) (node (node (lf 87421577519247) (lf 100059182383148) (lf 87421577519247) (lf 87421577519247)) (node (lf 59928551661581) (lf 738665109437841416) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576213) (lf 8781713119864653971494) (lf 139104664576213) (lf 139104664576213)) (lf 918817891967762448)) (node (node (lf 24741897609229) (lf 1135020364117311566) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 6272631652368769122316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345131228) (lf 1153051255569743928) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1117004865827602448))) (node (node (node (lf 83572078723204) (lf 1134993975837704220) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339772715033) (lf 1071979317867429924) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 9445579720543152078862) (lf 1990887) (lf 1990887)) (lf 3178813)) (node (node (lf 117108257235091) (lf 819742000042917918) (lf 117108257235091) (lf 117108257235091)) (node (lf 1663171) (lf 1062972120223285308) (lf 1663171) (lf 1663171)) (node (lf 13429720636300764741676) (lf 1062939679261130788) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3441023)) (node (node (lf 303139) (lf 1135020364117164076) (lf 303139) (lf 303139)) (node (lf 8707854109071898132620) (lf 6936741458422261956616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523817079) (lf 8560136020396645777450) (lf 8523817079) (lf 8523817079)) (lf 136347495137296)) (node (node (lf 61027123585063) (lf 1004417075240370184) (lf 61027123585063) (lf 61027123585063)) (node (lf 1630359) (lf 9002758782482003574796) (lf 1630359) (lf 1630359)) (node (lf 2105473) (lf 9003056046445689634876) (lf 2105473) (lf 2105473)) (lf 819738698689249304)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116976278524985368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325524299827) (lf 1062965519932293132) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810643) (lf 1071933684510556172) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 24740957921293) (lf 113254932529180) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845889715) (lf 122606955462698) (lf 16845889715) (lf 16845889715)) (node (lf 15638241445) (lf 855765297222058004) (lf 15638241445) (lf 15638241445)) (lf 3424599)) (node (node (lf 1677893641) (lf 113254932529192) (lf 1677893641) (lf 1677893641)) (node (lf 57729796874309) (lf 1071986468652433516) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958121) (lf 9003074047650059616292) (lf 1958121) (lf 1958121)) (lf 100066497314844)) (node (node (lf 30239724216359) (lf 138546787385390) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750395977) (lf 9445579717244617195528) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812360920) (lf 1044932977064607794) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 6442778640))) (node (node (node (lf 11074117765) (lf 810731502253277208) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 1062972117136277518) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 8707800028486463782924) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 43433863667727) (lf 116554675683356) (lf 43433863667727) (lf 43433863667727)) (node (lf 1423171020843745308) (lf 1153044111562899498) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 9076870068535266164902) (lf 6936723459416915230756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309929)) (node (node (lf 10671579283) (lf 1117004865827602472) (lf 10671579283) (lf 10671579283)) (node (lf 5302231115) (lf 8707493781512778776584) (lf 5302231115) (lf 5302231115)) (node (lf 2007157) (lf 7231970444888118886438) (lf 2007157) (lf 2007157)) (lf 138549404860462)) (node (node (lf 31338833158153) (lf 9372062982216054931510) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135043605) (lf 639588116658765836) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 1062952873400696888) (lf 2072701) (lf 2072701)) (lf 136347495284752))) (node (node (node (lf 1122313) (lf 9298275989428408090648) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 950357388916310052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8657838161) (lf 9445480641351349747726) (lf 8657838161) (lf 8657838161)) (lf 3440941)) (node (node (lf 5435957257) (lf 819741997224263710) (lf 5435957257) (lf 5435957257)) (node (lf 17114325151) (lf 129756532932664) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 6936777502612443775012) (lf 16040960235) (lf 16040960235)) (lf 3449251)) (node (node (lf 999903581552427150) (lf 138546786975788) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 130305886871693) (lf 8560027915313891016712) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028021) (lf 6936777505910978658346) (lf 139104933028021) (lf 139104933028021)) (lf 1134990677302771728)) (node (node (lf 59926403964941) (lf 950336496316022792) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777875) (lf 7010501415318493364236) (lf 1777875) (lf 1777875)) (node (lf 9335178535360133824700) (lf 9445588753031174275132) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1144027563506122768))) (node (node (node (lf 109961364447364) (lf 100059182333980) (lf 109961364447364) (lf 109961364447364)) (node (lf 66524279119913) (lf 1153044111160246308) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990819) (lf 7010501419716539875348) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 954846693886673028) (lf 927828391100006430) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926681115941660810297348) (lf 1153024867290472508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484325) (lf 7010609514903689986084) (lf 16980484325) (lf 16980484325)) (lf 13086457872)) (node (node (lf 1351843) (lf 1135043453861691436) (lf 1351843) (lf 1351843)) (node (lf 61028331806735) (lf 8707628889501600137224) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114800375) (lf 9445579735936314867754) (lf 17114800375) (lf 17114800375)) (lf 86864371630096)) (node (node (lf 63225610018867) (lf 1153044109281198088) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510288981) (lf 6936741460621285212172) (lf 6510288981) (lf 6510288981)) (node (lf 70926889590881) (lf 9445795918614033694780) (lf 70926889590881) (lf 70926889590881)) (lf 1143997876691763224))))))
set_option maxRecDepth 524288 in
private def p22102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafe0a682be877b0bcc187419382fe00fc0c942c18c3e1b2a11ec6e30c9d08060bf8047095606620e7c6190ca506a6234861f0d69046e240801f0352120400f858b023609ba0cdc17f095214e40cd800b041d072e2e8859b0ad9000e0018211047903d632886e50cb5000e001854b16f608045d0817f077a065c00381af09722eb426e81ab04c62e1401f8b3b010e0954160823d12ce2e947208b4d01ea072c1238663172a18640ed865d039d080600182c1040208f21dec00308d605fc0d682551c822d342548baf0006259c24f8337077a2e245d4859309060b0411e82011742098c2a6454b82fe095c0cb846b08da38fa160c23d02fe05ec0be8b7b170a095c0cb846b040e06b212bc007001206bc23a81d2847b259c5d2817f032a25c40c942019c822d344b38ba504022ebc1df8493171205fc12b803f032e127c2528ba91756164c160854b172a08f42a6cb850a66072c2a686610dc61b522a5cb4d077e124c5c485c70a9e1b5c30b86731c3a0a22160c46b000605fc72342579c82000c4b38b8902fe0b0412a8257170a08f45ca8e4f094a065c00381aa85832cec7208b4d12ce2e941008baf077e124c5c480f5047a2e54727814f1c960b0433d86190db2153c2c98525175103d65a68baf077e00c45c280e10396198430a863301e908067208b4d171205fc2548197032a002401f8241048e2cec5c28b95029e038412b82010cc2185433b82bf03ce076c5d58b7b0103138c0e9400382fe000c5d784a901022e54123819483970384100408196da02040e58b7b1c822d342a58b3b029e19c40018baf09520cf60bf833c8c37186c332467182fe2e8433881d309c62eac0f3888e8ce307dc0fa8e368a97000c5d7830189520a1e0bf8286839702045d08b6d00062ebc25481791c822d340bf81eb03962cec143c03f032d072e0a7808703b60afc0e586590ced02060018baf16da05e47208b4d17120a1c5d5854b172a19c45bd81dd0102008401f804716762e941ba814f010e123c1ab8963060202a45c2862901c2096430a8661040102060018baf050e152c5ca8bab0ce22dec0ee84db09522db40bc8e41169a2e240bf819b04822e1407082590402198c30c865d0102073a338c003175e0a1c2a58b9509522db40bf8197175605fc004803f008e074c59d8ba506ea13941ab81e70e5e2eb22a5cbab095205fc123819b007e011c59d8ba506ea0d5c4b181df051e2dea143c28705ce2e52143c67900062ebc2548b6d171205fc292852717522ec40dd8595050e152c5bd428780062ebc2548b6d02f239045a68b8902fe076c59d803f033609045c280e104b2080414386610dc619c233cc003175e12a45b68b890a4a14745d48bad037618d45bd81ef122918d60bf854b89c6074c19ec009032d000e5b68e41171205fc7268b850006096c5d0828d172a0cf45d4849f12ce065c01f85251c9d0cf67268b851712096c5d0828d172a0cf42e385c31c922eaa19ecb890b26121c0dd84b1067a131227cc2f3008e12ac18543bd877a0efc5d2846785e6011c255830c867b2e242c9848704b62e847268b851c822d340bf86b90c2e19e436286d70a9e152c1de83bf08ce2e94179804709560c3c0cd834d047a2e5419e8bab09f2077414d8b7a867b2e541b68b3b029e0b02001cb6d1c822d345c48967174a124c01883bf1ca22ea42c984b10376390c5c481bb096205e45a6833d0006131435c86170c6a03d670e80f49ca339045a689671c9a2e140bf849f032e065401f823d16762e540a78e509c9f2cec5a6814f1c9e2e9232cc6e30cb139465ca8b3b174a1494727cbab06ea0d5c0f388929c9b05e47208b4d171203842998259040a198430a86d512ce2e9424983bf0a9a164c2c88ba90a562ec2720c17f008639045d584a5032d392e2e18e498a4e2ec2720c043171205fc71e8211048a08fc1258b95170a2ebc2e3817d0a6612340cb846b093e2ea42c9854b0daa185432786611c822db41018e4784aa06b2720c17d037609647204e458196390e32786150d6e1312720c33d0006081271fc1af0022074a71ec0431c7705fc0c9437b87ce09ba1bac37b08420dd271cc6c90c5f1a8c3174301805a0bbc11f8241169a2ebc0a783bf01520c045a3c62d13ef1b6c343497180862d3401f8b3b00420024177817f08da120c25284a917562ebc1ab83bf06021a0c30a865903a62dec0bd84db010e077c0e7496782fe011c25581968103021c59d808112b300fc056472f92b207bc5bd84e5175a25643978b6d03ee2e8414d8b8512e20b544b3497184b22e22470c6c70c8f1b6c323472f89ca13a44ac88e108ea1cbc4b7c059035d23865d689f7168e0e2c0fd896f1742142c05f897105ca238271bcb47175a025427281d29c6b196437186c2819705ec02781ed034503260648011019538ce02684b1034538a622c8e289c63023c0564a15942a285c1fd44e789ce074a717c5bd0b761202716c141003d0cf625881a4866f0cf41f183369c57105409944cd882a04d2265c6eb0d2d118e2668463099518f634c86df0c7938a6188838c9c4f16e42f84e2586820dc2155c417026904de2748438825b04dc1f3812c85530aac21b82a89c4712bc26e850e9c43045409f81609c3f050c0ad4127821203bc0934e1d969a04845c44e1b811a024421c4e1981ce083a70bc1770319) (ReplayFast.packedGroup 6 0x129c185457586820e1a2b7c57508de15ba002c0050d3d1b462c485ee8d9f16b42f646cd840e099a362c31106651b0601b803b07a11ace02b83fa8d630c1435546ad80860d2a134c43f04d1194e08c8e488bd315ec73445d18c0e1b6a093c405024d118611b8e80831b125c0c64455890a17421e1c1790ca5095e0de8e32840b060c12b41cd82fa08120d1c1790345069e0bc81a6834305e40d0417b82f6073217ec2ef05f9062e0bb818a832305dc0c8438388aa0e0a1d9c3b307850f161d983c488a7114c230445788ae17a22f3c4570bcd0e0622a8380831f05dc0c7463f8d5a18fa31dc6e50c751a1637286848c8b1b9432246af8dca1b121eec6df07b919a636f866888371bcc20d467f8cfe1b42351c67f0d811a2e33f868a827b1a8c09e46258d46189233ac6cf0ce918de367863688d31b8c23446a18dc61b32234c6af08d11a7e35984688c771ac4234441b8d42106a1eec69f07b904f631d813c9cef12c40d2c1790349072e24d81ca8607103422583029c4f043c0ad45eb88ae17aa5aec4171ced1a2622e8688811305ec0444633830618ca4b7c18112dd066e120819a89cf060c273453d88b6389a0ccc17f03310c1e1798306861b0bcc18643d7877214f20cac17f0329065e0bf8196836306040d841af830206ba0d6c181035906ae0c081aa87ab0ed41eb43d1876a0f421a5c3b507a90bde17b834a86130bcc184430b85e60c2a1c4c4590711074e0c181d2871711641c5438788b20e1a1c6c45907190e3e22c838e8bdb116c2f645f188b617c2001c00316b9083e0c2820e9c33061470c46dd82260aaa0afc45d02bd056622e815882b711740ad45ef88b617ba2f9c45b0be50b8617086dc8ccb06043324e2188ba3882748c03b00ed175e2d185a10b3e15f42eb4e8f8826134c2d2416188ba0582746c31307f53a2e009810282bb11740ae4e89806a01da743c43f0b5615dc1344e8589f61b4a741c3f902613a06118823919dd0ca619483fa8b9715242e5468789ee0da61b486868d1f1ab434745cb8766112415d85ca8ddb1a6c37745cb8b9603c43764e7f87ee0cea134c4090bfe09a273ec43509d539ee2bb85f90b56112415d854504d309a42e54e4b81f6397a2d8c17f1c9516be2d885af09011a3636f868c8d0313fc73d46418d02190273dc4fb090139e62af85a29cef160c2d34e758abe1682739c3af0a610f4e20883d287830ecc1e04e7182fe093a30ec57f0b4515a61278e7104a1001600286a30c390f4e2b483d285c7116c1714e718086065a34dc6ad0d351a4637986909cdf16cc163855f0bb539b62d982c7174939ae01a80ac8103060c0404e69859e0982733c3b3080603c42a3844307850c0e1da83028cfb0ed433e4e6587ce0fe42d1459f8b02133c2cf46bb88ba1aea70fc45d1c3d398e6a2835517dd0f4e1da844d07a5398622785dc84c3067c1304e5b875a38a2374c1c7056109a62cb82690dd11bae72d85968dbb117408c814302c109a637586dc84cf099c1fc82689cbf044c20881309cbb108c21282ac8cf30ecc2a183c285c70b8c33c4385870a032272dc4cb0db9258e22e89629cb304d409880371c91395e2d58b3a9cab00d4057466b8de619aa369c5850b0e1202349c6d30d25394e2b4844d0bb539460878e409c9f11741728e1e87a703ec1e94e4d8b06168a2ebc4d10bae120271bc2c51c6d175e27d85b10bad392e24f81949c8311747204e4988ba0b6c724805102bd392622e82db122a1a2409f801e9c8f0fc41fc8e4185ae387a337c6df0cdd38fe2c0857d090138de2d985da9c3b116c16f85ef086e056a2dbc5b70b6a12022fac45b0b720b942fa4bb1876a112c1e943cf876a0f4a181c303079d1aae1da83ce80ff1ab4355407d80fa001c03f46db89a21b6a5d7c5550ac612025d6c20705512eae3048ba985be0bb25d2c20705592e8628885150901245e20b8130922b117416d811902b5233620b86d890f7104c26985a69023204443d4697922a1a5a408c91710222332378c6f30de12e162d98b7b889e140c2ee4b6d840e09aa5a6c14308ba387c15681150232083a408c91705ae117435d881102e221ea59dc4570af60b442f449718dd61ba2376c6ed12e20f0a34cc6990b961b7c37648cd82ce2332370c4170dc125c636f869892c70b8408c8e1e922b1bac37a472f8b7215fc22d860905b217ba370c10f02611b6e2bf845b099e12042db85110bd91b6608981308aa315442ad84808daf1aac35686e08dab044c2c4826a8d9716ac2e546bb821e387a35ac40f0b451a260a0815a831b00cc0c6467d88960c0c1e8467b897a12ec1fd46798b7216242f7467788fa11d402a81ae816700f40594673807a386c056467181a2029a327c25b0966193a05ac5d50942141a058c0b1001202d2044c4dd03e602240e64665896e25ba331c6cf0cf919863a6865d903a05cc3f8465b8eca05c43cf4653811207b40e6464f82ee06cc0fb81a08c6702540e9462b8d461a2230fc23d0c8518661af836f0871185e43587f502d622a230ac0e70bc300f407e45d9810e02a217fc2ef077e0bfa2e8c4d909e916a602283cd020916862d083e50b51166e36d86ba828b051c0a2801e8a9f1b9431541cf8cba073c065420382f2096410143698db61b1a187c2f306da0c3a1aec36906ba10e22a6c6e30cc112ae2ec84230bc1)) (q (ReplayFast.packedGroup 6 0x3dc453f49f593f627d27bac055035d3dce7ba8a7f1ee62ba27bacf711ee62a6654c8ad49ee707040d981bf1ede25127b8ca690b8a29d27b7c1ad035612dc02a89f893ff01540d549fb93f617144ff4b2380aa2bf625b81ae8ddb1bb457e8b050b822bda54ccae10b8a2ba2376c6ed0b8a170c591494595122a642e28a9491b3116422e8925128a02fc46c4a43948617ec7b5c5f91295290e4a885fd1299176e5198a45146a10a41f8841d07c2290c2ed85a31ed5236e22c845b08ba236c4a380bf124d234646888db059a24ca468c2d3059e2342469c0bd0172234a7b6c94b0bf6254a7b5c5c30b222542661c3f108b60f8444688870bfa17ec4448cc31115187e30f8f5c9df33be40524f4587e60f847a24f69809a3d527b3c0551ecb12e40d74f6388b211740644f61809a06927afc4af098d3d7602781f91ea93d6e26c85c509e93d6622c845d11d6059c4ca4f57824a01a27aac4b303453d4e22c845b08ba23cc4cd80bb0f853d4622c845b09ca12e428d4f4f87e20f847a6c5a70b46133c5d74f4b898e3d1e35186569e8b04c47a3845d1e8a21927a4cf4711aa20040ba877c9e8f3d1c0b5816d0e993d1e40e81690f3d3d1622e88d502e220027a1c45d129a23640b687a29e8312e44b740cd88b2117404a805901993cfe20b85a6912308a41168d0a8f573cfc13c889111be05943d54f3f8f5e225c0b288e4968f00b417e8b47014d3cf60138e169e77016c02c83889e73138c3194f37892234dc78ac8e109ed3a8e257848b1e2a34de0158e1699230cb427c421d843a32441198cdc843b087410d8c7a9987183c73c4b8b8a72083a37dc89902e220ba37cc40f089a157435545178a2e0c541c346e388960d041d58501060a0dc2349c5f90dc5114e2278ea281cb0cbc24e803b0619024e0728093003d0e06203843f08a501fe37c86fb0d2601fc1c083d908a5080e2998202861700ec24e832f061520263aa816d10112dbe0cf82cf1a652d7e5b78cf5198606e45af4b6f971606cc0df8b6e97172e2c0da8d369abf113422783bc97f702b45fd4c0d8946129c255496989ca19aa414c89112d205c44144bfb9e6e30346af81e117f530360ea81d718193cde6648cdf03b62f62795cf2b1a06075c6144f2b83b607545f04c039aea300c0f08cd099ab33547958bff03b22f72795c1df1e5533566168d0703ae35e2603cc0703b6078466a4c07980e07545f24f359e6a3cdc6c181db186d3cde0ee81e718013cd66ee8d7103be3092799c4a5032d3cc60b688669e5f304c2ca8c329e5b12a40ca46058c0a0b141764f2b83ca3332794c00d01593c9e1df8d669b5f059447a4dad833e32f238cc01702091c46398871102e21c62412c82512b9223e70d8f19015920964478171104932666d68c9919d608c463c4c99845e08b464c4dad9b46324411c8cdc9b3f367c6d28db50b2636ba6cfcf271b5a16446cf4f278b2a163c6d14f25894a0652791c03d0209111e22380a302a1389625c8e249d2f050c15682a91d2e05723fac1730fe9030e21e84528183030c060801e9e43010c1ea4f1f8086011c1e84f1d8a723c6e250856c879f1aac1e7804501f919f62118425055d0d261a4801e881b103433e4f19807a01041e84e2d822a057c0ae81171c593c5e04580c69e2b131c351864c9e2710cc1b84f1182860572787c16d0e913c3623d85709dd315dc774413f8c222dea08ac13f022a056a785c5fb10c1097e10f825e9d8f3b1c17e4f09918617e44624f07822a3902782c4c700da3c0e31286be9e0316e472385ee9dff05bc77ec1710fc11b9608b86e49d57109421182df1d563bee16f85ee9df3191c3164ef789e21732745c0071d153bd60218ef389520662778c045077910ee21d83b288030ffc2028401109d3ba62fe8ee89ddf140c0574eed82ea1faa775c84511ee05a43e44ee988761baa406c80d1dd11bb659285c716551b5e37686ca8b2f165c36b8452901b3bac406816d10b13bae0ba816912113ba63ae879102d61f8a773c7ed0bfa1f92772c00903a5159e2b384aa9dc7140c3004ee185aa0b0c1038e5c92af0b441698956820f160c7664101820e002c0804edf89a60cca76ec20d040e15ca76dc2db0586050c170820705523a5c1564ed98b56172a76bc61105923b562af8ed19da212aa335c08f03a518e633586389da70eac1c54ed18a4a1682767c03b07793b36309887a9d970bec6f04ec987ce0f9416a8b6c8c3b00fc0cc46098c12187234fc69f0c560bf2763c68b0c993b16251830a9d8703c46584ec1894e0c1a75fc34506f114de29b856c9d7b044403d4ebb811602b2188c311070d3ae608981349d0b13fc7424eb78afa0f5a1e0c4a706190e7e21d83ff073e0bec1e04eb5861a128c1bb45d78c1a175a712c059036118061d58e248b5b18042d68eb38afe17b2758c57b0dbd3abe1fc81349d5b043c09a46eb8dd60eca755c3f902b539261d68e489d5310cc1bc4ea785ca3a962dc85ee9d4716bc21c4ea186723a7e1fa85a69d3b00ec01a83749d3700f40564e9989023a561a38513070d102e2058e949d2f16f43194e95850239ea749c5ab0aee179a740c01701f939a627281d280f3004403c4e4986220e222cfc59f0b5e176a719c34506e51bce1a184388d4f047c5c643c18782132c35384528dcb045400f46e38aee1b7e2d584568db7) (q (ReplayFast.packedGroup 6 0x7cc5518abf08520fc420e83e109da078c2e285dd14ba240c46e85a71dcd1cfe2ed8559073211c421483f1083a0f8428e851f1f2e177454285a70e7e2a8c55a85c512063b9a39fc1ed0e7e0774544880f14d11cfe28e8a95101e29d22acc47105d22a9c29085588bb70e6423888090bb61cfc3a0837f0a4e14bc5878aad03ba2bc246fc2e9055d1d0622c8f59113d1cfe23883990e7e2c1455f8a8503b607545138f9314fd1cfe23888090852109c1f883e111be168c2d384cf0936157c2aa85251f2e13ac7a9873f13f617ec0bf873d09011cfe39f87410901237e22c845d1ea6237c2fe88eb91da1ef4474c0bb1329237e22c845d132e23bc05d87be901310a41f8841d07c21474290851f0bba2a142d38f771f01176e1cc847107df2ae457c81db03aa07745118a771f262c7a1ccc47108b211742ed82e9101202dc22c83f108b60f841cc83ef03e62a0c54f8abf11be169c558859512ea142c4c048df896e23740d7881114ba01540df89ea87df2ae40f68a9707de237453b89fd1021237625b849f032e001c0d743ef95c62c9c22c83f108ba0f8458b85a70b2a25d405f88e487331474291851f10220fbc1cc81ed153e06ec55843ef94b23d9c4f34399883a10a42ee83ef07c2259c199880f152a251454783991519203e22c845b11b9176e238845908b62a9c2ed8a6b101e07cc0f68b0b1516237625c81af0a36001c7c8480f88b2117440445db88b211740c385db1013256c46e80bb0f4d176e22c845b03e607b45858a8b0972147c28d88110cee279a2acc1f3161511c623885591e72138c28e81d313f20044004808f1e66176c5358aeb146e2c2c50b81e1101207e40d58a8a90131474585845912b60dfc2948b068bb71564271847103a60024799808f1e72176c40788091456078450048098ab2147427181d3011e11c40048f330bb6203c46c81fb1011236651181e114ed202622d845d101217947bc480982aa156440784710bb6116422e886911d60af41bf88090c2214a4588480f8a3a3ce451a8af9101e23642f28f8a91b3116c22e8f78901f07ec0fa8af91ea22a222acc55908e20bb2404c9f91efd176e22d845d0bb623744b089f912ad176e2ed89f911bd176e22d82d3059a27e44b6455988e20fcc1f085db11d204c44048aeb15ae293c2ac89cd02421fca404c471085210ac15688e91e8a176c1f083f30262257c20e88d913e209042ef880f12d611744048613101925ae5708ad48ab3285c2ac8aea92bf11c44fc48e988e227e42ed847111d227c44088f7b11be05547b18f6f146523a62158429047e0ab246fc45b08ba23a446e82cf11bd236622d845d1052209416682cf11d1176e7ce847113f214ac2ed47ef8e9605cc3f747ab82ce05ac78745db811e074c23a846d035a3d141438a588ab3079c584447188e20ba42ac447188e2138c0e9801105aa06aa2acc4710a9610a420e85dd0ab2176c40882d51ee5176e238854b0bb51566238854b019a15642edc9f1011e0b5456e455988b21174408895f11ce25dc05f89e288e3116422e80c91e320ba4214841d0ab2177423882d50bb61eac40887b112be281c4b547ab87e60f844f88039026a203a2edc9450bb620444f880431e89176e54c8f73037200e44fa4471883a0ba421485590bba3c642ed847113e21bb454c89fb03662512376c7b1113205cc4bd44718bb6107421485dd030611740cb846d08e212a47a786ed05aa3e145098ae911b21eaa509cee71f02281e0cf8a2d1207116422e88db817202f448148d9944e2c140f38b248bb7107421485dd102227c40cb84a90dda23642ed45599e320ba40c183ef07e20f84271851d0a4a0a6c0e984bf0b4e002400d8a711e66204412784a1090215647a188db144e2c140f08a7e91b720446618a43057a236c51a49f193e2284c50381e314413e7e22d89559486255278cc2e905360fc41f08f190b4e3e3c7cf4f19883a023c04084290bba074c23d846d03060a6c1f085690ad63c640cb829b1f3f09347cec03d1c613e6e04780809f3306140c182b09f2f3e5c55181d915ed3e5e0ea81e31569095e0bc82569f2b015403b4add835a2a4623a81d2950b2c1455f81dd164929c62928f3314b32a1452c8a7103662a4252cc1bb03822962542ca8515ba06dc5324f93807e3cca7c8c46d032d3e3e24f82869f1b2afc0eb8a269f17149c5824f83893e281601c819693e328140f281e115ed279e4f389f114c93bae325862500d127c64f881c315b9281653481e714e927360a6814b1409203e7c1845d139a242c0b8880e939b058c0b3885a87331164213841d07220d441b889cd13a20e644e3480988ba0a0c13c88091dd53e2625b805503613e1e26d817a9f0b11744dc88f902ce22c27c1c45d0ffa21dc0b588c29dcf116c77387e89edf3dbc7b18a2a9edf06cc0e081bf1ede3d8c5164f7b95ae29ac0d981c1037e3dea7c0c45b134e267c2fe89a29eff116c22e89a711e20b444c249fd95c607040df8b17164627f24f1ca33145607040df8a3b1646278a541ca8303f207bc5184a83945a07cc54143d780b206aa104c20907ad3df626c84f69c470dfc7114f7b9ede2a2a7bcc15511e53dde22d8f77134217fc4d24f778bf62e962fc899c93f310ac2148ba493cf279c0e281bf14e1279e4fc81c113cd3dc601b807a95c32b9c2e38ae093f7) (ReplayFast.packedGroup 6 0x1a7a0e7c1cf07850c3624e830c8c3f0d4419082fc874f0dfc1d341918922078c7ad88e10321063e30f818e9f0b02b404681589f030044004807a9eff1dac454816d10d53dee484890b0bf224327bcc85d10b617e442c4f778bfe17f443147ed9eee17f42ff87ec9eef1f9c2fc87e499ab00440048076980f335460381e703ba2f5a7b9c0351c613dbe245818e839b09640e648d78366063a232c94b08ca207c0b8888888cb119472888d69eb3014478b4ebd82623af40964c9b993608b41108da49937329410a8c9a81e703840794f53973e0c8c6f44f51848638627a7c347071d3d160098017018d3d0e1ab8a2c9d4b17fc2fe88ca922324442fd890e88cb22240b3894a82c30b940a18ea50a7a0fe44ad8160839b08f42a68f6108ca0732049c09302b5387670e83e501253cde20b8093826a04c4028803701253cce1dd83b502092c6e58d8adb0b222c62097c41101f204ba795c04b0046033c0364f19890a12c419284c69e1f122412b8da785fa1a143284da3828616e42fa895b055d342e6858ceb1b4e089c6d14d0b9e1e342c10a8dc29e1f084c10d8cfa98cb16042be84810aa2319218bc38707160c5c0624f0d9cd200440d74f01882e168a63dcc7b044a33ea65bccb71bb208b46924ef5876a0ee42b94ee9821e057a773c5b90bd93b4e011848506ae3b2e19182fc99473274651823518f53ad6226855d1c6d13a627481d29d5f09ac2c58e9f9eea04d2519c1130b0628ca358c561081e1ac26dcc2c51b7110ee1ff843a911f0ed44474b4d96222d321a1c34309d53a361208e838a7215ca57cc3e31d3d265e05d80b9132d236646c8af89ca712842b94de18b9208ac2e64db98b6604fa6c9c3bb0772083a661c2770bd12a361a08a8c9763103c5d84c6589a21682349c2d30d25300e21f85cc9743336c69081df17d51b0621f86ca8b13061436042f58756162417a857495ab0d047694589876a11641a083ab0a2e16223eecdc51bae07746b746e3817e1f722f9c6850d710ea61a083a9062116263718ad485bb162416e85f2862b0c541fd4b4f856e111a03fc43d00fd2c9e006801d01f9161e2c385ee877b128c1de4b1f85f6215a4b0c04512c122b617d88ac962f0f94757467f8cfe195a40cc813017e2062588c18503060aa2587c27f1cf5098608582cd04c11a6601e80fe8d2f112c21c46798d261a5c33c444188821a62585c051003d2c2675a8372960f00fc0478f9103a52bc64cc80bb0f812b8e71c84f695c301640624679888219e2182c56f0866108c29b830509420dc22cbc4090b2d2b762c58e8c860f128c1834ad7833e267a17bc4e905ed2b567178438957337841ab8c288c47153c311469981de1a62119cdc3046633ea10ec21d19de366c1108c9c8dd7100c3754ab581162ab2558c9bb059a2682556c05101892a9e02181989547010c54a46a7811603122f5c6a70bd519e62018678953f0f941f3826a953311b423d856c952f014403b46d185ba1b422b5c46d08f615aa353c121024a2d3a2f5c6a719410e56652811f171d01fe19f83950a1601fc2f54a95894a0662547c4a10ad52a3618b838e95170b6429e4a898c160b8a1bdc3e506f52a16211860b05b217c44b4867c9507182c16c82ec94ef28fc6c44a7585b23a921acc4f101420d62538c05500f529a62368f0c8d8305fc126412f8d8204ba52ec00700120312527c08f003d29166c98dfd03aa347a521cc7318b207546324a3f9ad6164c6c94a3b87be0fb40974a3988da11d426a4a3787be0fb40984a3587ca3a0a519c185030209b2039c051006a01ea038c071000201ca518c5890b0a083a516c1e51e6d28ae2048ee884070864101489184622242511c2e51e01049e139812693fb0b244fe4961894e2582510c0391c7506360bb818c942f092c77a4a138b660b1c7294a078aee115a1a4c38d07160c5c1a445878b0e16142db8ba10be128066df8c1306ae36e24fec60f0abe12aa34cc5490d320eca4fdc6f512e21b2a304c4170c1127d664c8ca3042a320a4f5c4370bb9279e16289d585aa0bb24e6cf2b18051c8e391816702ca1c32391c72302da1bfa4cac1670dfd2606007801b015925fe0b7872292ef061c66a81e3180d25d6150843892e716cc2ee439387263b2a1e8c40f07a125b620b83b705ea160c08983fa8c0b0b64302496b8c0e3aca362c3ad0d8925861e6830c92bf116422e88e312e602fc4ae495b812a39a24abc165112925160b3877e9207116c5218f9f12a617fc4a7480f802202b2404c8e30e8320ac0b188948e7f05c447145db82d61fca238c007002202ba187c04109460c3a20ecabf03aa2c121ccc42b085211c41cc83ef85960aba1ccc47108b211741cc83ef019228c21f7c39907de0ba47b18a450bb628e422f841d0a3a29042928a45146611641f8845b07c228ec2d38595133a277428589d4883b291451a8429083a177451f81dd0b8a25ea2edcf63148a28cc51a842907e210741f085290a5a177451f8a3b0b4e07742e2859512fd15660b6876687df3d8c51b4399873202dc23883f107c2176c2ac873f07de07cc5418a9f157e1d0455a880914ba203c29285a6901f084422e8525156212bc2ca81c10916131435e867505170a2c08e880c90132afc54f83f107e611741f084a511ba065c2d38ab100861654098880c8e8302dc23883ef1506)))) (q (q (ReplayFast.packedGroup 6 0xa1238ac3f51f711c4e20b8eac8b970ffc2e543d5847e09041ea45f59c9e0fe475385210be91bf637e87230dfa3944389897f0e191bf637e87148c0f15fc3038ee68e1f104c19c46fd9ca21bf40ba870e8dfb255c72886fc92af265438143d188960f42473cd21189a075c6ca489b83b22afa391c7230e551c3e0b9870e8dff226c64c8219044631ea37ec6fd02e21bfa38ac7230e561c0c0b9871491cb25dc60342359a16238c11a8d9a91c7342c1158d9a91c315941a5c4110695226e64c89f5042e088467d44f589b2124427a88e11e79226605d899a912f2f6c5fe81d9183920ce21289ea906316cc72e85dc8fb3028c04f87d8905f30842ca8c44890f010c1228e3a8063121c1918030899b133420a8e7e905b12a474648278086065a412c1750eb1204e05180a10ed1200e401881300c6246a401c06100ca20ca37cc2751b890bce40182f30df1200e20788e68f671ecc2fe85ff134d1ece4d285fb134515a673885688f6317f445047af8f5e32740928b4a8f5f048408f8b868e231c4472888248e231c44728881104aa067c16b84790f6634cc3d78803059e182c3d847af9022394416b82550e2211e43d9819f0f5d200e4088e5105ae09543888479033e04244018d4f059e288c41848039ca20b5c40182cf1062391c78882eb1b45200e38882d71ca2204412a84790f66067c69947b384ee09e41388827105a184c3b947b19fc2226a388ce510e211ebe0848d3a80ff0b3c03f47ad858e2e123d4c6131c390d2e07d834a84173a141058ee88e8303ec7e1473f9e3e3bca2f4c3f50afa3a62084c5e90e7e04240b381731ca21dfa399c4d30e651cfe2f4876702121ce67288f308e67105c79f83f50b420ccc19d855d0ab63b3a37dc57d1e0104de09b82b28cdb113c77146398a723d42275c42309d517a608487ad112a0594265ce5111c510ee0898e9e848f160426785a6824f091c796410989960424093843b1e8e049c2fd810909961ec421dc8310bf620ba093c8951fbe20aa084c2c50e6617dc17687390df6132c76888110aba10ec4be882b12ca1eb44ae8979021209dc03081270bd110ee29f843b0e9e05b416b8802887710ec0ba87a688770424408863900c21ecc3ac87a9198603bc21d866c8c73204408481750f661d643d48cc3024f18e409347338bee0bb42658fdd0e661d0416b88e28e73132c2fb82c90e7220ac76a87ad02de3f6a39dc17102ea1d9a39cc5f70592132c76a8fdd0e6705d43d985fd0f5d1bee41485f713cd175e226840f0aba175a265c60509961ccc37d87390e7617dc6e488988e6f00a4765473582ca1eb2399c4cb0c0a25ea265c5bf09961cbc7f288e50b7e132c3978fe50bfe3f622edc5db0e7d1cc66518b688997132c2fb87310e66372447189570f59132e39785ff0bee16fc39a87371b92225a21dc4cb0875239e37c855d089a30342cf48e58f5a05bc44a45db82ce176a44cc8e702ce226244bc8e502ce225a7edcfdb11291cd639887350bfe1ce239bc7330e7617fc39b4fe782be05741fc84371df511e60d683d7035611e40038e2c86230eb41884fe5905620bc2ff882c9fbb3f744154fe39e4a3cb42554fe182e225f27efc16f0f593c867968f211c753f7641685fd10613f6e44b85fd11351ec60ba87b09fb305d43d74f4782e2226a1c9c31b060e0e4a18bc3170191391625881bb1c890096091802500dd032e25880ca84af12bc26386b7047a07bc12b40cb898e3d1c0654f4b88221aaa0e6c1bd03990bfe01a8eba815f0ea405741cd89620c8c2478f4b04ad00c601882fe81c303840e64fd7809a12c40de81a49fab01bc7e9c6270d46131a0d1c4b103453b1601d8ec49fa316843eb4fcf86a6036c3e74fcd8afa083a7e5c47b0ae522e62ea8a990a0d1f5e3eb809f014222e27e4c76b0a8a1de23ebc7d701461dda7e3c5f308c53f1623d85069d43104c7504f21808e3c821acc16f107d0cfe19f83589def112415e8ef69f8715945d84fc1889a10e27dfc4230be13ef61748d7e821b043448b4fbb962e3c027dcc41306753ede3cb892102e621f27dac1850302099a7d9c1f70bca249a765c4891d953ec606c8f569c8735dc6a181ed18e1068e72181a29f5f38046bf81ef1a951bae2a386ea8fd71fac2fd87e29f5b17ec3bd4fab8b06105c5ae85a309363a0a29dcd931c3214ec21c473f90061cfc4334fa9822609bc09a81311f4f01547b84fa586462d1a7d1c1110d653e866e28d0d0366352a7cbc51f0b693e2e7c58f969f3f05943de4f8b9f161ef27cec24b1df937de7ce85950b2237da7cece030b2637e2651c1bf037232fa230cd410366340a119cca308c208ca11ac23519b9087e10f8d0a9f2f0b5c4764d9b9b3608641178cde9b3733bc1118d9a9f1705944504f3785aa386277eca050259159e27f85668a27144c18846bd8cea1af269bc49103ca34da774c58304d51e3616a877385860bb23acc7730eb239443c64e85919a1b7401b81049c3b160c16a811304d6105c7268b5d09363b72130c27104c1372616f810f1c4e38740af4b6d9e6e057a3b9cefd0ee51b3e742851d0d9d25ae17382eb1b911bce37984808127024c77447e18b062db22e8c05b035d16d62e885b512d51e363c687e102ce1dca7adcda91a1a08546e24075822201d4266469f9bfe34340ec8d7e893b12642d043c385de) (q (ReplayFast.packedGroup 6 0x92654e802114b610bc1f5841f07be092450b8abb140a3e0c243846b094a2abc2d28aa10bbe2acc2c985c712a206ec7ba8a808493292454e802114b600e41da83eb07be28147c1896709522abc5548abb0b4a0efc2c9894903762a0451b8f94834300ec1de4191891606dc25884c68043008454e40f386461112017cf81015900860108ab701e62a840178abd0a3a30640844021804200be0798431085e237a010c02f0a120084540842d07d20fb41ef81910cca2c8c517838f13d204d40df8125103106461ef8abd07d60a12017c50900422a04217842d07d20fac1ef81a1005e0e3c3328aaf0382092455e85ed0b4e0642124c3e9085a1424145802f834200bc124852b155d092615f89e9037e0684124802e857f068401780f300422a047ba84b7155e0704550852718322042017c50900422a0421783eb07be2af42f6802f1eea12dc55785a7038206462ca8952805f03cc5508abd0a1210bc1f585ed005e0fa41ef89e9004e06fc0c88947156614a429287a515560cec1cd839d127109262578248851714bc1c34249891600bc4f480271ede193435184c7064a14bc55541a18a120084540842d07d20fac1ef81a1154a0ba455e8249071e1994142caaf0b4e07042ca84648493068455282d703422a941748abd01e62a84124850b11fe117c0848aab0a523062124c3df05d22af41f58f8b08be17f455588ef039714b42d341a181e610c421783ee81e70b0c079419d864624ea079c0f3149204840798a3700422a040ce89e900aa00bc40a81c115fa2aba0cec0f3149200bc1f683df00be06fc0918133102903ce1da810107da0f7c1dd8105006e04d2017c211044e08b411782151542292455d8a9b02f6282c0178aaf038205ec50583bb0b52092455480f313d105ee01e8f3281e701a4559802f155e0c8c0f2817a80d3175458d402f8772126c0e58ef5157a175408481e515650086010802f044e0854550828d153500be0d983b5005e192c31280f3092e124424a848b15522acc55d8aaf061e039450589e90056013406c806d00d20c6c0918961149103ce017864b0c4a06cc0ce8aa9006603cc50581a104b22a6c0c2828b076e27a40268285024a037c0378aab064614b4557428b836600bc0ce8aa9006628bc0c78ab70042192433a843107da0564174851f157a0fac1ef8aaf0b4e1654145428583663d5a0d0c0f3141600bc324867503660ed41dd8723050a292408e869881e7008401786430a9a067455480330342192431b80f303c2198c15f4249876a0eec01b8243020903ce550830915760a3454d8249149204840a480f2849300dc1248f3286132a84146820315350686017819d155200cc325862503660c344f4419d8c9618940ce8a0b0612193435181b3076a06841c289e901ca0cb455783c109622aec2c984c4870b00ac0d9830d809a3ec2184c03b008a27a4524804d01b22f4a0d0c19d141600ac0d98aab034200ec02289e91492013406d8bd283432aac505864d0d46192c312842d076a107c0d08aaf0962131c18d8b09061106861da80e5061a27a418d804d0e79067632686a30c9618940d983b50082067455780e5061a27a418d8027009a0494037419d876a010425884c7098a0c6c2c983c1157500be01081b3076a00bc46b818b006600ac5548a0b061e30641738aa080430084017c49109162acc2928aae8043068432a86750ca219141f583ed033a09bc1c28aa504b606cc1da83bb11ae00840178a49050a047407f41a187d60fb40ce826f03420e1610882151b262a6a0d0cb0b15422a943278ab704b60fac1f6819d04de06cc218842f085a107c63d81a11ec207d44f48a2f12f62ad41c28a0b1556037416187c498f712c45578aa50c9e147c55b4b0b886210bc15a82ae876f00d41db83bb01162c2a539cc1914e6077452d4c1983c607545594c07949a048c4f94bd3836a009c11681231dd6235a1d3c0d506a20e9a33fc4b31eba19fc2874b2986a61e6a58dc4a11de92bc658d8b290b2a2b92448c3211f9d137660c8af1183908ce11984dd112231f41178cae843f087c6cd8d0a9797044c1364af186a2305a11ac013002e031210fc21f046913761198891044e08ac641417b86ae063207ac4dd03de3da407a817a92eb0a8c4ba473d81b601b234ac69509d20e2c1888051012a01f472880c48d2b256c73484e91c923e021d3c513064227dc34a83a68e3730bc68481e51bf51c1e07380fe8dc72bc405c86e28d9f1cf438381730e35180e30186ce888b00a4787418d8066063219fc445067d0bce30682f28c3f0b7c7f34513891e187a1a3c3470a252d2e2fc8e92957f183c75a42f781360bda274c09b09d11ac622586b093eb25bc23a863282373ed408d42f588960bd2360c5fb0d810916122804301f927ae2c084b71e7d063624b8ec7031926962488e16933733f467a858f19f526560c48b5712ff33d40de8cbc8feb1fd40ba816f1185215e3ac87f902e6215a3fac7e502e21de21acc3590f8e25fc3a943598fea0d6445447f58fea25fe0ba81710ed509766d0825d1b8d25f612e8cdc92f7117421c83ed02b525e62368fca92ef060c004801b012a38b24b2c16f02e21f523a7c1730e9d1d365e68bd304322f2a1cbc4911e790cfe1cb833e8cb7196c32ec65d02de05d4443465b8cb61d324abc7a50f3e17ec3d147238242) (ReplayFast.packedGroup 6 0x155c1e746d790ba20fc4fd86d719db0b3c41b4cdd81ce3c8a661cd09185e075c6bd485d992a2434728885c996f043c72c4735942e3432265c735099532be0b287e2993b05943e44c9b907e09d44224c9985d2371264ac1650fcd226605c8898991304746444c8f823a0d62265cfdf099524be13e8273125d26461da89909913141408080ed196120ae55f833a8997132c4154c85881a01ea641c5490d971124365466d85b63ed422e866c93f71514375433b86761412375c44913f509d613a86ea98ff04e40a8488f80323ca2231c09f08c52106058844b111d100e42082fb10850ece201854307651bae22180f10dd50d2637e834898f712147be43a780520e9a070c21701c1319e0de8f1885cb16e41724807804e201a40cc357103108262dd82088a2700a42894347875a0d1a28ac5150a22319637e84808b5b16b428885150dfa1542399c4a91f390e4e1a683928bd318343994257837a095a2c0c5810bd103860dc80e088f3060423c48b9894222e24cbc1f31c4524063068ed488831014220467f86fe07e433f48ef932e23bc05e890098330a9421c431588b2162c18a46038dfa180a608cdc11aca07cc63349b39c5e04dc24048e1828a25b23a0c4170aca03ec3a088e1025a28d44d94c019e8a38825b6c5231be126ce18585a4932319ec4b6c3b50d62112c379ce2f0de5241e4c889b5033e250240dc8e502111ab64c689b3033e24f212ec25d1a71109610086ac858f16cc306855f103639d41638e6f09a212ac21284fb1f3222fe37e8e3e90e338fc7a6446381461f52038c4631e0601c242bcdeb1a0606dc6a046d792c621121adc35b016117460b3874a87f70fec33d85d087671b5c1d9426b8b06044c7d5826a867b0cf40e9482580a220520afc3f902bd0b9617281430565167e0cf8bf08a0b14142cf88251ca221c2412c59f16da22fa3fcc417048e044c16a858307f61744137459f8a0a39442cf466d92da27a22cfc75902e6241a282c505117e20943fc45059dfe215a03fc57b00fd0b26164844f0abe27f4282859e88670eac3368c0d08651cb616a872c920f05944834bd38b5e2dea5b6c16d0eb11f8624f84a90b49082e08987e104152d9e30789e69693142c5a54715827224520e5c15b07f2072a2e6c3af0e2917262e485cd1a0a079c5f145cd83c6079461545c9988634640f08df285ef06dc5b3425f85ee25d2085c5ab0af6042c1688b3b0dea1bdc4b8866f0b9217346f0825e96370a6414b82f708712c660db8d3096172f3c65581df19192c265cf8d0d038637e2571cc331bfe077c6bf492d9aca07b463348d783be2e32110cc9f19e208846ce489791ae35ac44b81d719ed24ae21282b0925324a449585fd1259251e4a38da519da08bc6da4947928e33f41118dd8957b2a5477984aa957701342588f048e230f8c1f284be8bb71c442ed4ab7870e25ce4ad84e90711193e1628972886710cc28b85ae8c2f193c30b4ab3876a3f02404c5e51341176e2ed88088c7b03c4733863d169d2abe20b82470aa2319478040138026001c0824aab82de1f9a090c03d007e1bfa08fcaab023e04845ba4aab969204946454aa9806a0bfc7c24aa5954a322c6b682251ab92a965528c8f042e3582552c231043232222f6cc9b0bda3212550c09f10212a7600b800b01591c66004871894bf086452f4a9b806e03f211cccb7047208bc1188c848473329411c8cfc8c3b12a430e43c195360f0464a4a9b842a085c63f4a819cca3ba252dc4171c9929262fe88748e5b3b2408986cd040e3aba0a0c0510192031c0a08e2719a91c5e0a182ae8e0b1c5c39681730e09281e0b6892093f716ac4fd8a06945f1aec32d48d192422354169894e90cb2344432877c923315fc2f7486590ca2352468c8d102ca059c3cf48d18eca05b4443430f91a20c3c48c4a0b82ca1fc2355c44b081e1aaa4f4c10f16da389a4b5c2751cf521960b6817310c925862258ebe8b0f16e42c347159d9a134c38a49538b720aca4a4cc1119da075c6b14947842a0864692493b83a613a40a3843891bf237c49d8ccf03be2f7a49dc1e503b2300246fcc371a1e075c6c148d7912e077c0f28cca8167386c05948299ada35bc2c78d688ee70b5c3b9481b882e39e240cc48f005a0bf240ac095018d201e24581c31c2d201604381b503ae03d23e2c40f07f51cf60ba88048e4f25ac68982151b5519d633a880a8e231c4441446639d76001c78b464f8cc6193a391c1630ceb059c0b2875a8cc7058c0b3883e8c9f201c0b888f48c9305bc3c7464582e61e4231bc1670e4d17b667e821719d916de0b287c68b5305cc3c14385870a2da22a6c0091d0112560b6876c82d305a43ba444582e61e4a1f7c1730ebd0f061168ce0876f12a42db4385870a350a1cdc1ed03e6351a1c2c1c3197d0cee0808ec2861f249c16888ce861b2b8c05542bf857e2c4a184ca5516420efc58642bf9642164c56f428b8b8e2c62142c5fd110d09262f984c6833b0fb41ef8134826704d40814021849227a40108a5b07da0f7c0ce8a171492049c1808aa11416053c54e813302460a143f8419d84922aec145802114b6010c55d89e907d20fac1ef8967032e2aa454e849f155e169419c8593038a0672145ca9d049229241f683df026609244f481230042296c1da896715520efc40d82858372071454088dd155d))) (q (ReplayFast.packedGroup 6 0xb0435180c300761b6c22a84c50d52380c3468541064e0bc42344085973e14b46fc8085014b07146e240858a4638042968df91bfe1214042831b014a02c46198f5f0d721a1440c813d92ce37a2042c0b1186602146ff40a5816230cc6ff8085016230cc6ff831b027a02946f443818a5237c2195cd0d173e075c28e8d7f1c023ce42928c771bf22c2424584af1fa63caa09ecd0d03ca0c6c09e8df1065637e458485231d46380209ecd0d03ca12445cf802301b60d5409e80ab1c0218b432383d91c2d0df62528a04869f206431586c918f6148c700431d81ba37c217cc2f90a4a0cda0c6c0db06a62d1a052cd0d173e00b41ab881903ca06343458b09036a18c46a580a50cca31da186c31f05f904f60558e391ef902165cf830d1be214b42918e01010a0df41d840e3890a0d5c7d2408589b237e42578485173e0ff457f8b030b2e37a427c8d0d161207941cb8a2d09ea3a8c321864b0c9a10f41a78381080e0c7435086a30d4a1aa4286850f098a1bc42bb85ab0d260f7420d80e3010a04f22cbc4d9095e1214011835706463b4c3a386830c560f0c35086c90d7e143427984c7098615dc21f81c50a82165a186c0db06aa0c343e745e783723712186c35501b6008c19283211bf237a428f84f91c02343426c81e509220c32221c0870106110c6bf457b86aa0d4c6ff8ec51bd1155e2928df88a17034463b450981ba1dba22cc35506ae37c41968de888af07046e244498eca1fc40318880814b020c06780a4888f06fc6e244439e7231da220c1ad1a95019e3db80670f2d10964288b1f109d106640e80631271103603387d088171d6c032884e817702e405d889e880b075c61944019ece352a1fec895116e1dd405880a118650f666e28d0d1f4206fc7b38b9e816f0f6433a407987fa101403c83b3016e047426580eb19621534200803d081a03f2200cc3308162a8c68681d70801103655e80e71eb5102e6ff84ab03ca1cd2202c61100f10cfe6098cef03ae359217acc1304c333bc0f28dbe80f30ecc05b84cb05ea0984644811d0f8e027c61980b100f20cfc20640798f8e04744d58063173e00d403c80ac84c3132c05b811d07660bd40758cb10a9a040474d8c33013e118c3f382610d622a9c68681e503ae37fc200c0811afd0bd605b8c8f0c260bd21d9c3b307fb323c05b43cf88960f3a1d9c0b70766058c0b789630f1d0ece16280b70766141420283fd04e626ec76c89b887fb02dc08e83b3020203ac1758ca487b716ac22043b3858a0ecc05b83d982c619221d9c0b7125e02dc07582f505d6391c783814308ba103c05b811d099632942d185a707662c9c07e8553099e118c007896c85eb0bd405b43b3994a308c19fc54d1d350bd60b78aab04c31fd420587e2841b288471d80430259054679684251c7504ee31c8cb0827311bc7e240b7816e132c09c80b108c60b143088c32827336e405bc0b710ba132c09c81510276082e0b287e4827704ec2d5820d02ca1f1c3ea820b1dee233437780e90c7e2d3a106c5ab027605943f187c70faa27ec77b82d10c7a1bbc3e485050c7e397c074844682a302dc0a88e511215054609c84cb016e21742d58151082e083433681130dba23342c1878f11fa00dc16a8ef71e6609bc377868f067e23fc18a843a841b04e405b885d0b56132c72888fd11ee3bdc37386f107fa3ac20a8c1390996118c05880b71ca223d448488fd0a8a13c40a8827f11a905466108c131172307209cc0b7027210643f24139816e0bd442e84cb0272054410588cd0dba00dc79981130f8e105c51083d884171f1c0a987c90af6395c37b866f0f7a0984432415182ca04e605b81391ca21e3a09cc2f5016e2174265815102720eca0a8c4170cda044c51986dd119a00dc16a820b0e56160c16a8ee904de083402a81451322116447f88ed08b2142c05e80c91ece290209cc09f0892100428280f119063b6437386ef07b61bc431f86df02a20b2c09c8e2707fa23da200ce5111ee15ec20086e70de20ff436f440188960e0c365853f0c262ec435a894701ee3f3217ac85d05ea1f8c3e387e513f6100416987bc8477062413f823a880302dc17a87c70fc621743f285450d961bbc34d8e670a0a1044386870b0f1e32dc20042f5816e0bd420cce5102ca242a17ac0b702ca0bd41d9ce5111e90bd622484cb10ba100417a850501e20ecc728890885eb397c0748449013e394448485450d961b9c37786f10c7e054409c88ed169614243948b4905ea23fa200c85d1ca2242447b89fb07fb0b3c47643d985aa160c13786130f3e062453f83fa87071044100873f1e9502de3ad8165016e214441f880b07b20ff41c1885887fb20fc42e84cb0aee0ff4282863d0e2a326a1fec44d0aad0f6640580b710a22174265885b0b563bdc37386f112c6211441b83c5859e3ac205bc75b02ca20fc3ad880b088602dc42d83838c1e0b1441540b78996027c41f885d089216ac22b850501e23b64641854907fa0f641ed84010dce1bbc34886f10c7e1a6c2f38151078a0b5c7208f110a12106417c83f7016e0ea442a838307223b7a22bc85d0896103c2d58f0712c60f3c422853f0af61b2c37386f119da115a221c4cb0eb6027c41f885d10b215dc36b8505088603c47338c9b0d3a24543208c7e8daf216436b885b089e155e16285b305ae3c1c7208b4d07ce) (q (ReplayFast.packedGroup 6 0x3a9478441918f421e942fe879e831f352469f83bf190d063659b8b9906ae2e4a0c5c7ed0fd61fa2019c03310bd032e2a88e3f0b4e0f8c25f40c380f601f420b8fa281571ecc4d08ba5133d029e40e85fb1045012657d8aed077e2932019cf0b10b100b64678a070f2d00ae24b803305fa17cc0c84027830638ba012c0270a3a009401680271bfe030c6fc80010a46259c1ba4025818637e40138d0d004a2c240db8400804b00b40138dff018637e40008c33005607941a68d370c9618bc05585230639000600080a5173e3d9c0c74001800234344b48d7f090a00945cf8f671a96259c6f485231be20c7c06580a6804b0004686803f069a01246a5818b1be200946e2418b92d235fc1a683631bd203cc0f68ebb18ed009602684b118ce0c9435b86b90d7e08f434286251ec21cdc01282591bd232c46d4823f0401012602f84b91e8206bc4b38c77009237a47a9873700521a2c313806d01aa2db2000c9691afe136c1a681d9031a2e7c7b38d4b036e3d9c6a584b112d235fc0ec84db090a13dc36186c7047a191c2cd89a50316131400086f91ced0636242834d1e2a201a061c51f004d0226272833c810f12bc5cf834d06da37a47a98489010b092439b4027810e37e4013808506fa2e7c7c98967186637a47a98443091206341c04085804e00b46868089010e37e40428d4b039e31dc79c8d7f03ae30cc1b3836d018637c46f4862b063e1afc0c841cf9a1a021c6fc80851a9606dc0138e01005a0d347ae86510a9e1a140618c33088600ac33840c389160d341b3836d1be237a4019830c810b38040438df9095e34342458089004e00b41a680851afe075c619836706da37c46f48033063e0bf4341862b0d421afc4cb84c718ee030c5844085810e37e468680271c023ce463b8f9b09d230cc0428f75097a0e3c2948df106fe115c44240859bf200b41a68b9f1612033c04283251ea60d846f8413d892e00cc0da804d0642369c7aa40899a1a021c6fc84571021021e29280279c0200b46ff8087004e02246bf81df03b230cc686803f1f1e0c045028df912ce11ac241813d1eea063e0bb8d4a827b37a41778dff1c0237e4701834d031e352c7d7813d009e029a0c7c0551ce601ea044cdff069a02247c18a050a96259c6fc846d090612a46a58de90c66380c1778c77009e07e40bb813d82f212bc26c8f5503461944357863b0a8213ca044cdff1a1a07947b98c32804f021c7008dff005a0d345cf8027011235fc0ef8c331f1e37e42428967014a00ea044cb9f1bfe00b41a6854b1a9602246fc8485037a259c01d4089805a3e3c4b3852d06e9009e5cf80871c0237fc26c802d069a343424881e5186602246a581b5004e37e401d8363027a37c433f8c76804f38040da804d1bfe021c0ec8d7f03ca30cc0138491005a02a463b81f9031e08440478b01160a37141178215045a380c6d48cb1093614e470c82a5054e060c27481d30d9e10e423a845308963b72054c13d011e371429680a8827b010475d40a99be237fc6f4851306421a2c74d8627004a32c2044cdff010e34340f28c3309222e7c700802d069a02246fc8b0900760d8c298403b973e00ec6f44089810e37fc0ec8d7f03ca30cc04781d308ea13a4700802d16022c143328c77035e2a342968df1074e0dfc6f4836b12ea227c0fd8dde810f38046ff802d069a021c6fc8c7b0d861964054813d173e02246a5881102ef06ec6e2408980722c04582854b00aa35fc0448c7712de2a5c03d89ff0226105433d413d81523804016834d18f61b1c4fb8737027902a6700802d069a31ec364862f0d8e191c36186591a1a201c5cf80a91afe022463b8177018630ca0bbc02b0bb1030e0288f17075201ca054c02d069a31ec36386471a1a201c5cf86c3047a13640548d4b036e34dc7ae80a7186502a66868807173e00b41a686770cd630cc22b8a2c810f37fc054849f010e28145cf40879f1e30cc700802d069a008c043854b1a96179c40840a99bfe3804016834d1a1a030c5cf8177186600ac0e780879afe021c05486290cb202247c38c770cca3eba0e7cd0d005a38046ff80c3173e05dc619802b069a2c8c0e78c77010602a431686471f4234da0e7c051102a0ea403d852d1d3905de686849109b20d347b98d7f02ee352c25982c118ee3e840e742c1892201cc18d832f1bd23df4019836905f905de3328c77011238d47be40c39a1a111c40840a785fe31da042c02301063cac31180a680773d4c39b85f31ebd00b6016803b06fa00b40588c331a1a030c6f8808502ee075c6bf8f3918ee034c28e8e011c520dfc3b84177818637c41fe889307461d9a042c02d007602c46198ec50af637a4459831f0aad00ee0168b9f010a3e4c61980c31be200ec17c813c810b00b42ab8b9f018637c40588c3301b600b42218d0d064a0cac04240c38a5200b2042c0271df2201a01dc4f91bd20d4c19088b2805b02c46ff8c33005a37c41aa8508805b02c46198dff010a14b46fc84850076343401c8c911bd200b41ab87210ede030c18d8819069e18ac0ef86bf140a35fc254854b1c0612ac6a588bb096213bc26185410785030e03d80510a1500ee1fe80850a5a37e40588c331bfe079401d831b08b20cb41a78de8807714b46fc83910a46380422b84af09b207940bb848500be34dc7518a2d1e86190c32684071bd2) (ReplayFast.packedGroup 6 0x25a4296869b09d20dc42258505010a297416b8e510cfe0d8401780a701da321c65681f7194d021633f8957080e00bc20083c2805f248449285fb124d0006017803f1d7602146a58d7f18ee07b44b38de91f1e37e46ff80b112b20d3400080f30a622e7c1d78f80810b00bc01f819708da11ac18084ab1d76259c7c780b112b20d1419e8085027e148c1cd830d0c3e095c7cf88ec84af05cc0b38780827f00bc058896712b20d141b88f8f007e3aec18084ab032e11ac236833d150a0212071cd411b7606ec6f540858156073c0c5839b1c86148c28d8e49071219347c083e307ee16540b9816f0cb204d42058464805f00bc28f80851bfe352c6bf8d0d1bf207640db8810810b00bc291851f021214e41ec80850a1a18b421e862301c604fc30f845f02aa23b2071c10901c6013c29c848b034504fe017851f0212021429183d9027e19ea042c0b1069a0bfc75d83850c7a0104042413f805e148c08483d90a3e14e444780b1027e260421986630c5a10f4176402f805e00947d78dff1afe34340ec895d02e61e9a017c0b1021200bc29683ab04ae198c1cd402f8162223c37e85310be6133c26884d30b6a2f4c01781090c7e3aec52e87130cfe19744ab45f3821217cc31f80b11d76198c0208a5d0c020b7c7df45f382120f6435285f30cf60bfc31e46a582121bf4058888f027e10cc331863e87bb019427c4257816214c41d7836307ba095c017c035005d192e545895b0c951a862d3841300f9111e26a867f0a5a0c2c22384608c970b6432585508d3b03741e1469b92d22a2a349cc0715a51a4601a8a7088c311846dd468f9aca36fc0ec8cee8cef19dc5ca468d9a8235d40f78dee8cff19fc3988d308cff19fc0da8ca319dd19fe5ac81b3170d190e40d86430aa202ac0c5862b11a5190e02c88148347163426a81a28c5b1434071862d036e190a33dc50d01ae062a328c5390a620eac1b1865107ba1434191862b123624dc05e879880572a1c5338aed15e60c8c015463f87b214341cd863e8be7037c0c544f996ee13e45cd43b782fe0eda042c53901c60f7424584b10646021226ac4d50be636f40d98d048cef340c0da8d408ceb34240ec8d7a80c71e6c49a8063102d19c6003866f88d606ba336cb95166e034c5a243c38786350232ccb6917322e5c5c98b45170e2ddc24785951c89019e40180670ea1194602c8f1684af14e4071865104ae0c8c5cc4651839a18ee31d8b5887bb0f746f2457b9be635dc0ef8c2a8723259c19b83910a2b19442bd439182fe0e444e189c70b4217ec2548f2d1392155428a457b9bc60c945c94447888e3794223857a8ca30c7c1908b968c9b24b4698464b83ea153a324c1091036256c2a8804f0a3e1724245852312ae166c2c681a303ea153c16b8af912e6234a2cdc59b0c92028461443a187420e8c49c46498b360e8c4a68f6b129d114e229864701a631c40db8c568c8f2f740db8c2a8c87035c22f879e891712142458d068a7314e46f946419bd6340c0e18b948c7f035c22f87bc8c7b2d645cc863b83b22dda318c62f19be085c63e462f842a08b4649462d999a32fc0f68c568be717cc26a43d987b237b2315c62b1a0a2d640e28cee8c5718ac0df81c1172d18ae6de81c3170d18a66fa8d7703e631c2311cd7119fe07646ee45f3837606dc67745d981a203645a2459b928625042fc893e88b311645f745978c6629747c8457f92de2974235819689df06b40d5846b000e065a1b5cc2f17de07bc5ff418d89de06341b58d44892f111c6f68497185915ee1a98c2c8aaf379461381df1ae50636277818d037a37cc1ab8c2a89ef248c49085ff12490ede2bf8eb30b422be425f83b6870b13dc1c243b1820e2be41c783b08a1f3ecc2f281b7134e26842878d068aa331cc5e081e518ad153e67f8ddd03ca30922a0c1ab035a0044548448388b2120c0f28dfb03f231ca234c4691a89038e0718d448a7334140ec8d7689ef13dc0db81bd16b1095e6fd8df31a0e35e45cc8d450916095a289c6e311e1143e27885fb1325029e05388208a1b31cc285cc5703b2318a284cb77173607cc5a244f983de2da227bcd05172e06d46a144f5876a1f12277cde3172606f469f44d59a8632fc0e08d3089370e3c38783b0892f0d4c6f244839a1207e462b446997de079465f4459985e07e45e044579bda115668181e51851114e5f780d318b9111e55c835506a2309a21ec45f1f15106e22f86ac872f274c1cb89ce8803100463a80d51735101e6a08b6901aa3172200c1f703f231ac62b8b4505ae06d40968f4887370e6c6a38d2903e631721cdc401073607bc63a44019af607e463143fd93161ee41ce898c87bb34040ec8d7287b335d40ec8d02878737bc0fc8c6e81c732fc0ec8d288107020c06780e2872f17e44e84391938627142ff89c68703228c3d888a6850b2224142888c86d70d5c5f743698aa61ad21b0c88b110e17ec446434f914a229c2fd88a0867b3e3c71d81970ac61682197c7c30f8217ec3de424984922802196c76106571d7c2fd875a864f12d424f84d4863b21a405d876886371dd47d68778861b228445285ff11450bf63df87c10bfe1ef217cc5fd12250bc6745807680db008c03642c1917622dc2fd88bc854f1fec3fe85fb0ffd09261248123031909266558bcf06ae32a20e7c1cf118223242fd88c6839f))))) (q (q (q (ReplayFast.packedGroup 6 0x115407282d506fe153c0c6c1fb0f7505de00080f3164604242a582c101c503ce079800105be206c46e8df312ce06347b38f410a462e646f6832502ed063600082df103613bc0798d7911ba14c46fd810912ce155c6f98c2d06220b745cc8323031a31cc02c896f0afe11ac16d81971e6a00240f885e5018e0eb44c4418d83e6033c40987b7075e1ee2079c00105be206c0798f411ece04244b388dd0af606342ab832302ef148c19b80e5092e0dd43e740f385be0424000881b06160c440c6857b09de0b740bb81af000e065c71d84a90ace168407981c5004505de12a81091036259c2ab8323090a11ac2568197032a010c1088b0b01e605dc09182890d7a130a188ca0508d63dd2185c2df1036237400042df850a00047b2830b05be02c40848001061a14c41d786910ca22e62185c00105be02c4186830b09720a140d7430d92b20a1c008866e861714c41d786910212194431d41b196ba27ac0d842df80020b0657e8285800e203a01dc48512d202c47188e01069a010401a803a8493113432741f58f7e1ef42fe87c283db0c8c7e3873681e703cc609418d966e077c5bb41778b2a3cbc079c1df1ac903960728c29019e31ba072c0db01aa2f02071cb5903ca2cda029c0530d65030e0798de8814f00e47794085924624842fe8926804725547b685ff0045011e3cf87a10bfe1e8a011c5f9129d003e2cc859d0652030a000c04701c6003c0008c331bfe03946868085004501b6026806c808f003c6ff80011866038c0728d0d004a06340118f83004a37146fb8a17014d008e6198d4b1bfe00945cf8023008e37e4242881112ce027c7a98aba808f30cc29681771be2011c06d8de906ea2ca20c6caa10f4105de24f819681cb079440840e3801e352c2f38b9f1f42352c7c181771bf1029e0a48cb0810b28147c180848113191c5f7400f85da0b64044852d0a46003c05381090002063437e80e301520b5c2cb81ed0b4212a450b8733140a039422c81f5013e1ebc19641f58bb20c6a072cf8b04ae0d3a071c96701ca05fc08480e30686168457c84a91e5a15542408e3f097d0636044852d0a46003c4b380a7021200040c684e905ae165c0f685a115f2068c24d41ed831602ac0e7809f08b10636044852d0a46003c4b380a7021200042ab80e30b4212a450b8f2d0aca1ccc5028ea10f5e0a9c19681730849038e0c580ab039e027c1b540a9832a38ec2368ee481130bb416c8001001e259c24b8375014e0b0407184e905aa02a40c681ed0a621684254808883db0a6c24f85b1073215a44ba856508a10636543841b15dd038e0538001001e259c24b8375058204fc4b280a9031a147c2d080e30722068e2548a04831b14c424f84d31f06065c021812d106a21341ee832c8153062c0b98396801f029c0848001103611a405485230a5a1c6c007854f0a7a068c7d985e5069e191c04f87c281530634000881b09d20ddc2258375014e02a44328eab0491068e0fb81f50e36256c2a840a9815213520c6c109000211a4053818d0a4614b438d85c9001e153c29e81f70a1d06360c6872f02120004053818d0346153c084800108d2029c0f6871b0a3e135432441a3834621945d5824992ae2194728865c834704242348461088e117c16a86ac831b042400084691036029c0c6854f034614f4325851f09aa13da0d1c18b0156073c04f859b03ee191c28f871a831b042400084691036029c0c682df0c9621947c5845f08c106360c581cf013e166c5ee81b31825029e5c284ab02120004053855f1fc6206c23481830b5a0634291852d0e36003c2a78fb30bca07dc32388131325063605384ab0002157c7f1881b030616b40848469031a153c0f6871b0a3e256c2e485510916013c0fa81a283db3ecc2f281f7088e264a0c6c001021212ac053855f1fc627c4234818d0a3e003a0c6c81b030612ac2ad855d0dfa14c426784d30b5e3b042ee8497083e04fc33f846100fa117c3fc86ac827f1e6c0f68882814f12ac00080a712ce3f8c2548a170482281430282850a5a20c416b8733027e0634124819114162002142c0a709563f8c12088310002029c4b38497095612a45028fe3142e1ccc16b813f8f5e203442985fd10a1029e084800108d2029c291852d0e36003c2a7853d0bca07dc7d983810fb2191a053c6050002206c09f8497181a029c73480091abe193a053c001092e0424053853103220a14185809f18520a9606f8b36827f04240008469103604fc28f895b0aa2003c2a781f5131e26342fe8992801f0b5c007413f82120004234871b0a6204fc2a781f70bca264a09fc81b09d20424234813f06220a9433f846107fa209424142a583220a140f6c173127904fe51c81d31f020b5c33f886481cb108c75440a981ca19fa053c531092e0c2c33b8e63014e06d4683835517b9029e5cc8355166d021625485a080573e5c1db400f89aa2192000c001001e352c4b48e011bfe023c0588959015a0d346868041006a12446f48b9f036a013401d8df90a5a37c41d380a918ed003e000808f12d202c44ac80ad1d360d340078041006a2e140428531070a0d6c1b2869b0cd6139c236847b014e0f442d08573073209341528439005627ca053c903014e094c1198928814f11ec23a846d030615b42b5824d076a0a9437940858002023c0588b85015a00d40208e9b12b2) (ReplayFast.packedGroup 6 0xb0c12842538586094a127c2c3049d0936161824c80d30b0c034417b858605ea1b8c2c314410dae161858883270b0c0c9435b85860e620e5c61303950b2630782c8867f184c3fc43318c1a2aba09bc5bd026d0cbe0b98754803717dc00d41f5818e07d2194c171118d043e65789088127043c0494311915e327447b430d8e760c2e3a787f285e70bcc0b3816d0ef50bce43c81730f290296052886c84af095c434816d0ed10b7e0878aa91d3604b216ec2dd02e205d43bd42dd8ffe05cc3b042a59812079466d427582e2218a0fac87702da1de20f6cd33198206fc5b541b1876a103c1fd413d8f5603d63f7817502e21d8a065c55910cd031e0b384448187059c32240a582e61e1204bc1751129021e2bc827480cf0474030844880c7160c5e5405b8bf21baa017cb3511ae2dd2012cb2f167e0764599400180362e7c00080250a3a14a42928e011be237e419280631022016c79c80671afe34340eb802f1865016e7008c7701aa0dfc02d4063803600042928df9014a2e7a02dc7991cb61e72012c01b173e00046a5851d0a5214947008df11bf206f40318c771e7235fc7d7802500b630ca031c1f901aa1e5a012c1bd003600940008443100a03d468680a312ce030a02dc01b00023e4c75d80b11a1a01041a6813d1bd100be04380b08037006c02d802f1eea12f44ff80011ece14a403182db0282145c21a891480c703245708097070d016e01780010036016402d851d0a5225bc1eb846b08ea12f428385750192031c08c82db0d11016e065802f00023ce400d8665030214a4301850307ae0424058805b00e62734192806300e618ac19f81910b2a252c1d1893e80c7041c5ae862b1272018c1d187988197006c017806789de258c2bf402f805e006c4ea89fe808f3dd425d805515fa06c4350402f800207d4065802f0a4a14a40238067054a3e6c7c982f309ee11942ca8c10808f00040fa802f0036149406581ed008e0b74277862a83db008c0c5852905e63e4c033402f8036000406581f50c0e1494294858d05be019c1528f9b1f260bcc017850903da11c40d782f188d60bc2179c64101be035c5a242df92ae0cbc292810905e6142431482df03863e4c16042f3807618aa152cc71172e03546f541f58002140c05880010036060430185290a3a149408482a500ce06440fa862b0a960b7a152c0010a0602c4000801b03020bcc27d85030a4a147429482a500ce1d6437e862b15f20bf43cd8799071a0e4c3ce42fd815e38fc43d42f188ea141a160c2c11a110b7e3148c11038a0704284831119860b0662b81f319990a9646e8e751fc507b61a6836d03da379c63681f31ae5081663181d718ad016e02d8b368037006c065c51d0001021604280dd054902266b98c8d077e35f2042cc2901b22e5202dcb7703ae2d6202bc07d1d12104c02b833280372a2c00d402b89c6016a00dc0010056006c01dc4a50c69006e01580011e7214a401d85030a020b0427181830112021400d8080810b008c0c588570cd6114a01dc0010056138c01d85071e7214a416080af0109022601580011e7214a416084e3070a255c3358066810b008c1c28857040a114c0c5401b8036335471f8f3e8077000427f82c10056138c0c186fd0076032c2d0403b9e7214a408484e30cd6021442b80890076117c23140858322021434e8458840b023c72a405b8b6624ea015c05b00020df4102805b02fe0b7c37e802a85bf0b04000805b040a3e4c252817f0a52065c79286fd000e002448085a115f20b7c06385811d2a12fc5d742df8736019c19742c18a4a0002144c4d300f509265e78c27077e30c2102c20500b600042528197000e002406287731e490816000805b1f2614a41be817f0736019c17e860303e9039606b80e4815f128424e40739a0a30ac0eb8d7680b7016c00085290212081403989cd015e24841248796815f0dac22f80dd0f3d01ce01a8fb7073601cc7ac808b015d081602d820484930e8c1d2839d123a246c1d4891e840b00042948fb70d1a13e422f80df0f3d05de01b82f081cb03745e040e386ce02c202dc0010a4a135201dc08908be03743ba4001800203942a580e500b634346ff80e302ee37e4408803b01e505de000805b1bfe0b0440880f383ca30ca071c05b1a1a038c00040e581ca016c6bf8dff0002136c4b388dd06220c346f48df9173e30cc769848f03be0d5c34340e580b635fc686805b1bfe0764000881101c737140df81c1173e2c8c6fc406781ca19b202dc00101e6038c0338dfb15ea2bdc00080f3040a150471882e302ee14c402d8b9900aa3dd4538807709760cc408983fa82ef27d4639854109d22c8c2968afd173237b40728f3b06fe1f7c16a85e51bb9019e00080f300ce038e25c8f0c80cf00040798109040a1504071817700b7017c00080f30a820b8c2748205021227d42a58e310aa21c6c1248289035e016c0334289800203cc12481090a960814718871b13ea154402f854105c613a425e8067871e0b8416a86430a9e2d7408381fb00cd0926298854109d227d42558833051206bc00881d3170a0b5412483b11cda29a2144c833095614c4274846b08ee0b545c282491cda0ec42b840e38a9638c44f880e300aa3dd403d8077082a044c56e8a6703ca28420bbc0f3000227d42a082050212152c296817709d20e2c71885510e36)) (q (ReplayFast.packedGroup 6 0x32821e1ce5f0add0ede1e58450863b391c05b421b9a3e077c5f4421394da29bc21c411b99c6345c10c8cf2803b0c74318400d876e084c10d86fd08fa0074173800d003211cc23f811b0e8a1c240b9871e8437084c17380970e0a05fc0c08185031209c4678897d1979084e0c181850552084c1db809705d20f0c15c82b70e49084e58883b70c220f0c04b818302fe003400c83d10426086c66581db03ba2f6c7778cf687a3025c0c1817f001a00640c28bfa878705fc0c2801b1a1a36a410a8c98876f1c743a180ed0c6d0c562118f128503006c6ef426f83c2334a134c2d70e2d0666472809682d30a042a28268812f05a4265809682d3025c07683c2812f1d9c04b87f30e722252097c69f025e34840ee8cda825f07540f18d94819b0ed42088113076e2b74215842908b6117418983150b1611d4235812f07a6066406182d5058a0abc137866b019a12e41e888d902d223444f181fb11d505a62158429084e05a457543b78b1611dc097811308220f4c1ee83d51d720edc75e43dd8822162c7d443d59e6e3af21e8c81112be278a1e7c3cf197207cc62843cf83f207bc62943b384de0a34136407981da01e2097c44d022604ba0facf8d14fd05a62088ab3142a0784535413d83ba314a08fc11f1776079c62c411f83c607845e34119821217f417940c3823e0464061877902d2030c0fa41198232047e30889e68233030c063c0ed018d032e08f85eb03ba1eba061c9630186016c06580b70e5a02dc54485bf0186016c3d483b28187030c76d813d1c96030e4b180c30786032a061c9631512046406183b382123dfc43282f305720eca061ca890232030a1e1c17312890ece2a2827f1d0d030e061817302ce0bcc4328409161e1e0a08cc119076602da1dbcfa704d90ece16a85830c26103c1238113087609ba166c257059a03d2169c2d311410e3e2258f4a863b08741c78229042631e205dc31d017602f443743b18eee016c3f143a9817223a21b5c879149221ca087c10f06d50e9e3b780ed0fa90e7e3b680ed0f910e763fb80ed10890e6e3bb80ed0fc50e660b9886c871b1dec02d87e686ef34ec5b981bf198d0b9669a8dcd037a2e220face5103e9082e0fa820b1185043e1728781059e043a1b5c7cd0f2a0b343e14347992a243219dc25301ce093a197c1b316c90cb619682cf05a223b2196cab11219082e105890a861b07d4461430b856a0e32172c2d1021d09ae6348c5f0366316a0bac16d13b505a60ba87fc81e303c44db414b88de083a087c7b505a61e12084c1090186043a084c8c10eee05b443a40b7816e1eac39181690ff503d607a8c9d115d03d60b38494816f03d405b887281e326ec2fc89b8810f083c10f402b85860b547368ee1070a0ddc218802b106501fe16a826a80b705cc282805b00fe021c302816701da1e0c3c8879501e2151c515827f0ef9021e03f805b0a0a059c1ff80ed0f061e441728793010e3b643c28a890f2901fe0b3872f00b6141407687830f2a052c3c982c500fe042400d407f81da141402d87830e5e1e540a58793058a16cc3098b7b0f1203c4380870306160e7c5b3878706621e141a3878100fe1e2a0a5c3ff0bf63b6202dc0ed0296016c0b382e58f2217fc2fe87930c0a1e5202dc2c31506059c282814b05ca0b0c07687910f2a1cb43c2805b0f2618445c287890c221dfc058877d014609e4611405b81da016c167878080b7150c02d414b81da1cbc0a581670f2a17ec186414b82ce184c076878d02960c3676b8792829703b43c087850c260b0c18584170efa1dfc123819f057a110202dc6790296016a17cc9110bfe0be2185c0ed02e21d2a172c0ed02e2174216ec0fb06d50ab60c2817f049d03b672880ec836306c42ff81b10bf626fa13acb431846071462340ed82e203b20d8c9c10bfa26f2076c1b10bee0b5c07682750b721b4477d85f10b0a1464600820f02c20b9213ac27502e60b140d8801b01da1d4c084c2b7021109d615681b18bea05cc4b181b105ae050c13a82c50b660abc076845d0ea61d743aa80870a0a13a4559427585ba258c13a81b107de05cc3ae81ed0ea906c607681b1058a2afc307827506760adc18541b187de05cc0d842bb881e0da4123896c836309d43b085ab0b96141420789630eaa0aec0768f0703620b3c3a841b18b563ac437a8971061a1b2c77b853f079e1d5a08cc11905b611742c181b104dd0ab60b9832c84eb03b41ac4243856e006a019cf77006507b6204896a81db0cbc161814305ae3b6c1cc8479073607b413a86111dae1eb42d98a1301621f6415682af0a0a0e740768eed04862f34141827b1265090e16182430e0e12ac0048080873b0e744258823107a067c13c8bec87370e6c37641ed865e07b40b882d71db611e41d3839b8c221dca0f6c2d71db611e419781710736027c0f686111dae1eb441c881f108e02c4167859e83db217c424883b1042184c167819f17e20a14744833d03d90e9e424883b104209e45b743a59846164c62743a39bee37121cec8611dae218a1cdc75f1dae1d721cbc96707a90cbe0b882c307320b7416b8edb08f20b0c19781730cc2176c1cb87508733182c5d44397859e067c15e8d3c8727006c15e8108867b00fc19e4391858615a21c7c2270c5d0e3616183b287130b0c45c43698afa0da21c2c2c317590dde16189f884a3) (q (ReplayFast.packedGroup 6 0x2040048a94837f11040d981be89e713cc3c187c701da1daa279c7c702ce1daa238c4711d1109a602f8268865b09541964449889206621cbc3971e4104860c1812085bb0b7400642ad855a003226cc727023902fe47787db0f2202fc3df4423884624aa26ac5270331131646d8512896b017400f44af99e22f6c6798c5501a6043a24acb8d03ba2dd2246cc8b1e4e35b2145c68f0516332c0f18d6a851707540ee8cf683b329cc0108af503b2299a10dc42f085a086c1458af289170514158434d9596085c52a432993be278421c421b962a2c4c21c412b892a0472090c4b50915046e08d8219024204aa0f2c4d5016104ae1bb81c70435024e0958211001a024c1a685450415046e0f2812119d6238c37f8211001a0b9c17589470b22046c1a682c519d6238c17589470b22071c67385c110be0ca44ed434d8256024c084411b91c60bac4a382e719c233ac54085a11f120b1465d81c704b6339c2e089b908be14b408d41e58242079408d8b5519d6238c175894701be04942c8845f0eb63eec3f141e584221bfc04b81e503d20d34296852f0b42367c3eb434d82420d345aa8ceb0a5214b4291852f19ce33946cf8ce9128e12340e284af098a13642e084f30d710d8e14b84f883cb3a6c05887190a9a0d8c1c74121812e079409088e3031208440068ebb05ce0f0622c886483cb085411781e903ca071c6d8423b847608bc10a8ace847729ec10c8a6083d30fc428841c7843e025c17584f70a4a071c10a81891b3e11920e3c21f0a52147427b82eb128e0b9c287811b038e08642c88ce108ca179422f827d04e226dc4ee86d510b1071e10f86ff03d233640e3808083d3087c17382eb1a22251c27b85250a3a14a468d850f023616540f8845f1339071e004809709da0ad40748211001a071c79c828f03d2197c22c84f70cd2219411d810884472b9c1118a64860f0a3c0048211001a3ce422c82eb012e13dc2928865021206244cd422187820882086cb8b0c7204320d0cef1060e0684715451197b208645f4450f99d2086469144f38d5e13ca27dcd691ba2077c60d43598a4e14945ae40f781ee007a0a9c1891b5904760a982c30a1e13ec08e8e51107d047608e82c306b1143e0a982c31152054c16185b682a70b0c0a984fb0a1b39441ac415382a6059c1618f7e8a130b0c09385b10b4113ee16188f50b5221aa263c485096206f426344f9826e24ea27ac8bf09e913de29285270b4113be00d8b0083af075c5c1438585aa0e1226ace9b02f61c642258e1a897b006c6e242af850a02b40a2808f055d0b96103824e84d30b940dc81c51aa1066e277819b05ae13bc1628e96833709a425e82c503361352277c269058a13bc50284a909a913be13482c5095a285c26ac611095509a6252803b032e2814021812d058a02dc2d982688997285c2548efc86f7099c1bd823f0db1130e7028d8103ba376a25ec963097a12fe16a83850a961b3225ec4bd041a185a25ec2c5042218447f144bb831209fc4cd44b9807a00d4256c12d016d127632e849a86ef0ddc6648cd90432332a24dc79f01da1d9224bc2c5095512463058490892b073c075803380663de2248ca8b0a22074a245c4e518c9030637e80c081271bf404942bb8dfa0aea17ec6fd05f9009e37e802689071bf443844818dfa238223fc6fd13650b2637e82c886631bf4198447d8dfa27a223ac6fd0b0d11ce37e868088df1bf42eb44698dfa1602230c6fd0dc9051637e814488b31bf471644578dfa194a22ac6fd0da5114e37e8e2e803f1bf400f4449812e0bac152c8e71742076415243e387c635fc60481e119b505a62bb85ab057205a2223c515172911165a98cb90372332a21ec1b3087a00f422081bf83ce33dc66281b916c106ce0f181bf171a06cc5b841bf837e06d469c443d8dfa111c21e81b919ee106c0ee8445199510f637e8cc503ce077421e84451971111e37e8b6103ce077421e8b53088b060c52744438fc2209a220c43d03c62cfc0df8c1c887b2cbc5ea81b917b510d66a18d5503ce07745f9866b1a5510ce2198d1903aa3622219c1e303ba334a214c1bb17a906de0e081b717d9109e21381c11631109e65f81bb19dd109663881551bb506c60d8845687bb383c6a981bb1b9d06c61ee81e303ce2f82078c1b101e1106e0f181e717b510262508e82880f38644a343ff87fe2ba2202c40514c62b941118ac0880b101452f8a78880b08541178acc88032ba453f821515a10ffe53f822f16550fc61f88c210446302a1f8c215045e303a1f0cd2503ae313a0abcf1112f6055c70f43d787c20fc42d1437786ee35b410a8d6086ef08bc1118d5c83df14a46798525012e0ffc67781db17b602c4280888f050a149c1bb8cfd0a3a33e4200845f1f1607cc0f78c55197a1a9c16d83d688031bf467e8cf10b0e07c42f289a70726229a1ffc52719fa14a4679851d19f22a2c1738cf107f7117c0f8880886ef025c28180b117b6076c67785d513363f42197c37707f606e419743fb971e06d467e43ef85d20b9c04b83ef07c70f8c0ea840487c734340ed8bea81e703cc6868beb03ce3482079c3e301e637fa1f1c1e307c50fbe17482e7012e302466d81e11f7905b60b6873c87c7078462643dd9a2a078461f43d5824a2cb21e8c3d107aa36841128dd487ab0f4411882171b610f466598c970432) (ReplayFast.packedGroup 6 0x2d478d84e106b22be41c380c9014b04744328189095e09c407a80a50621096e1618f2484a72b5c4dc424989423c6c29b8619027108ce129823309e5063e2798f37043d055614f829d0c310396166830b10e60b4c46240db80e618ac065c0cb038207542b340cb8196076c0ab81c5165d032e2b381c516a502160db8864805b021417480b1005a25a4718850f016e03947888365019500b604b8085050a0554353808b05be0bfc06d80b1068200b417585270a5e145c4b781b90939055604280b101b6148456a40db810a198c174818f05d60ba404280db111e143c2d982ae81b7021401682e905d6025c29385210a5614bc309888f0cc60924145844508660f6409e815501ae096c28780db08b207043c085690581096e05b865b05c20e6c13c839e849338c478884b883f7081c279418f9e2202da0c6c3a911da02f447f416d916a1f440b288fa82af146c609411f84ae0cb418840e589d225dc273815681a313143718792819713a40c18095062e109470f800707ee0e1c40a4085805a0ba417585270a4214ac29784d50112025c2e4826f036206ec0e0805f0d2a0504042811f0196035c6628d0f0ab615040aa81fb12c61e02042cd0918ae33fc07280848197047c0f380d717ce2f7c042c37f0319017e13785c903820714597862b03ce2d82016c2e905d6025c30585270a4214ac29786110c26259c016805f066e0344044816d031e001c0218085025a032c0d580c30815063e04b819708d638ec4b38085070a06b20b6c967007e0dea06dcebb0781034604b89670a962c1c0428089945e2192042c37500be0cdc134808501be02242a78325064230ea044c05f03ce0d5406d85150f9d021628588911b960714705402d82fe025c044854b160e02a425f816d010a00b406883dd08c2142c06e814d021e109435d803904b90346583854b012e079c0688b3d03762cc2068c09703ce02a425f8b070a9605fc5028695007212a40a084250a1a06ec27c8bf6805b025c05484bf160e152c0bf80d103ce063c34a803902821094187802d17e230e40fc8bc2831f2ce45988495168103462a580d117462ed424a8b7081a305fc01c842510c9021605484bf160e152c4b3817f010a00e406884251be63774133830e810b0cdc04284470a221e62068c097015212fc583854b02fe281434a80390952050421280d110ca06ec69e8d4101ca043a0b6c967160e0dd42a5818f02da2e1c6db8d311b8236ec500869503ee0ff20b6c96703ce05b40d18b34831f0dd45c68dd31a72371c6e78dcb183a1a540fb835307f905b61ba81e717da137461085c7120d022604b831f140a288401c846b09523dd4044809712ce19f4154837b072e08fc79a8505091a157c0f88fb7029207740ed850a829336fc0ef8c128113025c502846b1eea12a401c8a2112ce05b433e82a906f60e5c11f8f3506ea14145858089031e09240a481eb102622720b6c097140a11ac7ba84a90072259c0b6825b05ea0dee0bf82af062a02c212dc09703ba096c04b81dd1a9a35646ab859303e226742b988a284b706ec2328fb70b2607ac703416d940a11ac7ba84a902da36246968a3f037611920b6c097140a11ac7ba84a908da00e4510817f0732130c21a8d8b1b1a096c0fb85c7130a1f044cf845706f605b21ccc3991a5e36146cb81bb092b07dc7db43998b26171c4ed8573118d0c7e4b38187066e0e6400184950aee15e45bf8b7903ce0c7c59983011702164c2e389ca8af3259c0ee81db17462ed45d38b3f03e20c7c18089870b262eda2bbc39912ce0cdc5cc8b9116ee2e6c22381df03e2261c59b859306022e7224ac495170d0e665d98b9703ba2df2166c0c304af095c16682f3021e0b3c1cc42838506276a2b9c05b0cfa0e5c15444619b8e38140dd8d4c884b387c4bb8460861b109415b82b9061914465cb8b8703762da2213ccbd03c22fb20dbc427036e07840ed8567037632e20dbc51b036e10a2212c5111efe1f1c0b3856881a314346a18c2b1b7a10946ed8c7104b603443c2450d83ce306c5f98c35188a2f1412d85c702aa23e2285cc43183a06ec5fa407780a601da13bcadf03762a4a133cdbf0376351212ec7490bd608fc133876d04ee097225ac3ed07d20eec25a44458a1a188a09eca430a16078c09e41b9851619fc0d98545088a06e40ee8cc487b30f642b981dd03c633422b9cd8703aa34522b4c763057a1e4a2a2cb5303ba2d8209ec13d14850816102855085eb0bd460281e71b110bd60ee81db188509be20d82f480e701cc13781db0a89159e6658bfd03c235922afcdc103b6307a2aecd911bf6075468e455b989237ec0f08d1c8ab3347c62581e11bf9155e44c8905017a23ca2a8cbbd177607545e0454583aa2f8a29cca4503ba078c66c4433886614e21d2c3a5188a306c2c88c46874b0e942c7882e84c315141304531874614c40f381db14ed153e3e984f10f9d151e05881988a8b03cc2e485950837106c60e81e119ed098607985c91e5e165413045318a622ff40ee8c1c8a6314c40ee8c430b2a3132298cc050b2a302228dcbfd03aa2f6a1d1c3a31bee36f42c78dc28a3306fc33f426f84de3012289c11f0aa1052e20b8246801738ec0ca800b0295143628681dd03aa343a286cccf03c6360a279c50d09e614467bf81731b5d143e01a803d025913e62c981088883)))) (q (q (ReplayFast.packedGroup 6 0x13c1da80e308ce0484099824102da04841da80e308ce013c0998241009203bc04b81dd160e0082099c3b501c6119c090841f026610bc027882d0bba12a41dc860d0ae104ce024815709e50486077804f076a038c23382c3012e064c148802103be28645018f2d022b0efc51240ef809e0ed40718467077203bc18484a9105a09042b88127085e107c30785dc81df0ed41dd805d808608fc082404f81de2b7c565804f023a0d3410c8a171641013e0778acb15be0ed40718467161a10b420f805d06f20fac1f68af5022a00842a5826d15260964027814f115a22aa027c54b1526048456f8259012e05f41da80e308ce2c341778a17027e124c29982030cce186c32a81a9009e135c3198a3c82430ee425984b1163a2c4c24f8120809f2a4c02780e307d60f7c0d381a503f209dc58e8443064e2c4a08ac431085e1ba2077c05d086210bc077854b00420ac408e8097090e049c0ef814c81df0ed41dd83ed07be03bc021811502720b0c0994139812e045407783eb07da09b4216841f076a038c233805d06f210c4217817b02fe07a450b82590bbe04e40f38aed15f627cc1ab8219135e26d44d4832303de086a09cc3b501c6119c50c81a1136a0bec4d8411581de0fac1f6826d085a107c1da80e308ce01741bc842f07be0dc450b85df012e3e0c0f48443022a04fc0f385c7027103be02e80ef06e2068c0f040ef885a107c1da80e308ce01741bc809714760fac1f6826d076a038c2338209058604742d8820f15b2283c4f78a4b15b60d5c19180ef1099083e10782730456084c506422b842e09645234213876a038c2338ac713da2b241ab83231099083e1da80e308ce083c10980ef042e100c5634213876a038c2338a5114a627941ab8323135d083e1da80e308ce286450180ef0805082651d83eb07da09b4218842f085a107c0bd817f03d20964104869303ce280c091832884130ed407184670fee210c20180a3143107a650781e715a505fe56281e7141905ee54381e7141101760bf8431085e00fc02e820903260ac42a5808f1d7612d202ec03f02fe10c421783bb07d20fb40bd82b103d2152c047846d003e281475d805c84130c041288a2083d310c4217866b056107861da80e308ce05b2071c96701c5071e1618200827f28940f38b20827328945068a1d02722822071c0e3012d04e612c8593137904561f583df0b4a2bb457d8ad315e6284454383570b2606ec49f40e3827e045411f824b07d20f7c0f7833906fa0f7c09f8115049608fc0f783eb0b4a0b0c0718139038e079c0ef8aed15f62b4c579802106ae164c2a5893f03762a1a0e3c13f022a092c11f81ef038e0b0c57a81e903c2152c01041ef893e0e420f4c13f022a2b7c11f8acb152609641f583ed04da092c1ef85a5057e2c4c13b8930827304fc08a824b085e107c16185df038e08fc07183eb07da28945088a0d141e286450f81e10b8e00842a5826d141209644da8e8f06a226f450d85930a5a287208ac115027107860ee81db143d04560d18115038f038c058411587be0fa408a837d027e0b0c0b6c16d012d053e50f8af5029e29520d0ca110b8e28920b6c1a100920c240b681e7144906861da850482db012418481e714060efc50c415782ae295c1148ae482af08ac11b8a4a829b280c5128225141904fe510813987be0fa408ac3350a5a0ce2071c3af07d20f7c19a8f830665035e071811509de0f7c20f8431085e10b41f6811b0272082c15e81350a1e0bfc718802103aa01541098a2908be035c3ba413987da2aa40ce411b9c8202da08ac3ed02f6390451b80b6819b15440f08c52819700b404b801b00020df41f140b5918e22c413d87fc8133118c45b80a10ee902163b487bd018603b4087407583d20fc45ed405594fa29fc21c404784660cec073821f09e500e6016803900aa011c148811d09c6141c25084a5038e0c1c04040558072138c04b80470a0e128c25084a5010201d402a8865016e0d2c279830d0312006c68640558072011c040807509c6141c228805480eb0b5c4bb40558a0a13a42508499012e082c05781090a860154186835b05da2bc44ba40558036380a023c2c50c220bb401c82d709c60b542a081d3002e14a40048183012a14741a482a30a4a066c04c809b0c0a219405b8a5906622acc08480471f020cbc5af8119098205b2023c3bd0306105419983f707ea0fa4189813104be11cc08285d3041100e60588097016a00e430884ff00ea0bb40cd85250a520fbc03989cd0036117c0428115036e032c0238055035e3e9c4ff8477019a08cc131824d0ae1045609f83a10f3d021604b8073022a036c32d4075816202d401c819b0a4a14a404280970c220f8c4e6845f00e6006c27f82ed022a01d42f4811b036e221c4a5814d0b2a055a08dc415035e06ac13280cd062606841994115812e196c05b81b705b627fa042c0970336036c266865a8073025c17880b5016200e426a852500e6025c17682d705aa06b40424039894a065c0218039025a3c9401680f58ee602da05ac2c3005a14941628139016a03d42d08e53081e0c742d340f5816a025c162813905ce096c08e82c301620e2404480b70312258c08a820f023607bc1bb40b5805a025c292825b023a394405a84f710ca12ec08440b5812e0b14728851d005a2a2c09c82e70a52149412d82c30162) (q (ReplayFast.packedGroup 6 0x340098561079604e4229813f1cfa11fa007c2e71ca2025c16180eb014e105c01682471eea047c01b8f330252018c397852d001e0a247b182850149047e031872f023a1b84173811f0441013e027838c81d700b47808b17023a0b0c01685a10b6205a437f84d31f023a6c7b880510c12296c72882c3012e00b42d085b101d60b9c0524169805a3c042be8e6514b60b0c70c891682cf140423a416385ae0aa20aecebb08b1016602c86a682b3155c1c64157911603b44a6406182ae102c030840c82af106424d4153811e38ca0a8c54d071e1c62036c48900d9053e2748ab7102900be5af81c1005d05260a48aa503be0f42038c32300e103761618cdd1e961852001c0d901ba000a0a3c2fd00f9026e0a38e1b0872026c152414d823a10045928a7f0522226a07bc0f901ed039e16180e7051a28c42f7414982921d320a5c23b04462b0a0a4c149181e085c610414984620894605406d864612c403684c88233082c08481cf023217e41a3413f851e0a441b141398aca00342a9856109ea0c64632413387c23662090c24718c9045629e85ef09be1152060c0c11c9103f62ae80fd03ba078c66b410f803a093427940d58c7a15140f181d516fd034e06a80d3167e078c5974087808e021c279410b89e62e2c00e41079a260a040f18e0881ff375c0f38c2280af11c41b6805681fb19d42ae40f5884213aa075c52d0a5e1682067c287011e3a6c11940a1882e120a041c24f09e501ae2148be2809700943bd4031804a1f9a017c1bb038a2d42002c89709f600c4002802f06e2012c5fe81dd1825012e0ef81e71ac9001601880f5112e00a419180050142077c40c81e71a4e1a2c6b28627058604742438195191611ac4b78c61019e012c04180eb00d502865f68bfd03ba304c16181950ce238ea002c03101ea00a4177848502f212c402681cd01423f5c07e8bfd03ba136c0f581c91826305408e828d000a302a07ec03101ea06f4191806d098d03d644b80f503be079c6b381c71ac903d644b8c1717fa071c0ee81488143195c3518323098d00c644b8d6b183a076c6df8371005e00c40938dd4800b07f40ff80048063076c6df81c71b960474161853f090e065471d8ca107a211ac003803100161a0c12a823d1fae06bc69c406d86461ae435f86850c4a1cdc050806c81df0e8c06381dd105236342c88d8e818f028c3ee8dd50b1e3742051c0a31c2a164c70940a38b2a1644708401d803a0872022c749008a1d2c0b3875a810b00b417640458eb603b43a4401f80a2007a012c0850186028c04280250e9203b42e84025804a021405180c7058a025c08e82c3056a05ac0b887630ef216ac0b483db0eee1d6478380ef01fa011407a8c030d8213c429f86ab0edd03d601280f481df009404280a3018e04740b882b5058a1de41ed8759012e05a43bb80ef01eb1b9c37883c50ed103be16287790b56025c04282b5004a300c36084f10a7e2ec43b740c78eda0e7c3c281630ea9028e04280c7014603b4162820a814702140618085018e03b405180ef010a03b408e816703da1e42051c0c7010a03b405180ef82ce1e12051c097010a031c076802502ce03bc01c87890162184c27880a3189903be012811d018e16ac04285cb0eb203bc016836881df0b0c012811d018e16ac04285cb0eb2112c1c180ed0bc603bc37386f1021e3ac2077c11d05860ad4365853f0c26101c5d840c7810a047416182b5004a025c1628e5101861de43b1876d0b5610fc59d810b0dea13c44b8876f0d8214fc7e485490eee1d64309844b17620da41c18406810b00942f1830b0ee900962f1805d010a00940c5408580ba013c1954025804a047402e85e306360e4c3fa402580ba013c04b85e3042203bc042803901620c6c12180f501d603b41d382d70fca02642788c3717a21794624809705ae050c4b18f0702ba38941228a9b12b62fd40128be5036a255a042c05d01de03d40428963018d02162f180ff059e021207fc27300ba03bc07a85e30636050c16b845d009e17dc0758211001a0aec0808c9e81eb1e4c2fd878e81df01742f181630635017602e80e38a0600e202ec04f00ba17dc07a405d809e025c162805d018613cc12187490eda09cc6dc80b1033609ba02ec77500ba1f1a063c7c90bf61f2a027c5e3009e038c16e80ef0bf611bc063831a81df038c027841101de160c16a81071f5103be027809701c61d043e3877504862afc728878f0bc610443e482d112ae0544138818905ce33c2071c04f012e178c0c583d309e6038c07f877481c7178c2fe839b0231013e02783b10bfa013c04b85f70bc61dd43f1818b00ba0474279801b005636e43e48039016206440cd82790835017607f8096809f025c20b804f00ba038c38580ef0f8e03fe162824281df27f4164803881c7013c3f2805d009e025c2fb85e302960e4c161811d00fe1f243de8957035a0834138815280bb1dd4027c5f70bf6030c02d8779058e052c279876d012e17dc1628db9003602c43b48765035a3f8c138819f084d01261da8505009e096c21883ed009e038c0248f3902b20df402e8a3b016d038e7c9804e809301740278097094a0ed40718467086210bc1dc83eb07be00841588049105a09042b885cf0b62169a024c04903b6286408a8a0280bb013c021837d076a0eec0ce80fe809f0ed41dd804f00ba) (ReplayFast.packedGroup 6 0xc63098e650556046a012c0030109004e0cb85b10086081c1284005800a36540f38c08800b076c0ee8c4c8007000c009802d023a0b0c04b80051e4a064c093848705c600c2002c003012e0b0c2d88371004a004c162803f039e062c7928193090e083404f8005006604ac1ea403f800600b4284403180160522017ccd51cd5003e0178b5f001e0bdc5ab400f838625fa001c0970006004c08e82e70062225c044827104fe09f40078e5112c60e72007c0b7001e0422018c2c505ce00c401f8293004a00b41618a9d008202dc7208e471446258c1f380eb1716168a020c025005a003c51a8a7501d500fe00182c500620b9c08e82c30dfe0a14058803f016e003c287812d190a15ba01fc0b1004a004c0168e411446050c7888ebb07ce03ac159804103960c52018c2e7007e00f40128013058600341428a9d028a17844a98030807f009401682c3052a0a4c30a80e70063003c0754003800600c4012801305860034016811d05ce00e4162851d02ce02ac0118189199633e40f88cf0800700c400182c3001a00b408e800f015e0b9c01c82c506ce149427b84fd00ae029445f81110b4e394c54f8477035a265432d4031805a00c4057800f00060b0c00682e700720b141b3852509ee13f402b80a5117e04442d38e53153e11dc0d6802f0cb500c601282c3001a00b408e82e700720b140b3802304e209fc07889630211000e161800d005a0b9c01c82c50a52147428084fd02ce00c4044811d0312000c0224031804a062c18d80310222016a001c025013e000c01f81ce808b00940098bd717be2f841fd8be6807f0b0c006802d001e051a01bcbb91c1a384c6268d5b014601b2012c097004a00fc01b8013005a0a9400982c3001a00b41f7816700710096029802505860ad4018804b00f20bca01bc053007e00dc01682c300c62d0c6118045024a071c2d88a17187a311c13a83a500e101160968045024a0e52031c2c3012e01d4792806280eb025c17382c30b6200fc009802d00ea13b40ef80051b1e07140444075812e0b9c16185b1007e004c0168f2501120014034c1c51c25018e01b8013005a2e0c0ef8bb880a700dc009802d00a6061c03180d900062e0c04b81df0a522ee2031c053007e00b416185b1006e0b9c13a808880a700fc01b8013005a018c04b82a500a62d0c06f85291881014e01b8013005a03640eb403f816200fc01b82c300a61874100895902a204b2029c0b1153a00fc0078037005a04741618053007a3a6c7918091011a10442258eb9026a0fcc29d894700ea01a2029c03f006e04b201fc2c3153a178405b803f005a047416182390bda0a4c48a8b8a807f0b0c006803f05ce057201bc03700260b0c006802d023a025c0298a2718460dc45f58449045e085401c8c4f129217541498f1d05761022029c37100a600d4016811d058639ac03483ff0472251c14a81e480d300b404b82c3001a0b9c0ae80b7011a024454e811d00d23ccc38c83cb00ee100426c84390b72039203bc02d052a053404d4069801e00b408e82c30bda2e2c16283c280a700e41b7836d00a600b408e823901ba251a029c03906ce0b0c006802d023a12842ea84fd0132029420081e51d3610dc18282bb0e31007e01a808b003d00de04b8371013a004c016811d05860a941f7803901c600dc27b823900a6024c03e830302ed014e009802d026500de016837100260274152803909fa1404071852903ea0b0c0348099006e04540bb4037806e0b0c0068111078e112c1e6856d06e614d41a2807700a603da052c2c31e3a04447414099805a047416180a50bda044478e40758586175403482488027025c03a811d0586041422080990522004c37f409980ea0b0c551810500720a6414b811d01020a4438c854d0026043203ac02d023a0b0c148828f052e0a6408980a7018a0b1420286ff128e052c0f280eb00ea17c40b08e690416042409f87190bfe0f244b08098822b003c2b7411385320a3c01682c3058a004c22d8a75123205841f283f907d615bc09f83cb026202da009c2c5052e0a3c1488127022618cc78880b7001e03ac072801282270b1414b828f05862a644bc800f081e02dc7208f1103960fdc08b814e82230b0c006802d06d2103c090410d88960ed47a5814b06b9041614c803905860034016828f0a02045207cc2f91ef503ae0e7818b02e605940b78f7b1c4e00ca062c2c30151029e1478297001e00b4732815b016d0296016811d058617b4741823880ff0854116813b1b5101ae15c888a801f00b420b800f0b062d7408983b3096e10ea007c0eb05860434007406397d603645b24013805a1362007c72f082e00b412380eb0586003c04b82c50e263cb4031807f035a047c17380130e322c5c0628e9b1e7e14b40524063858603ac0078417005a091c00685530ac2319409683b50586003407c83cb05ce04d41f98111028a04da007ce5110ca00b420b800f0b4e15f416180eb014e091c7ba811f006e003452c806301622a7414284811e45018e16180eb014e105c01682471eea047c00785a705ce394404b803700c61cbc006806b014a050411a84690ac20412035c2c301d6029c20b802d048e3dd40078a59023e047404b81890b4e15f41738e51058a00dc799812900c61cbc294852302723dc41d683af076e2c6c44b88df00d6095c04c41398586))) (q (ReplayFast.packedGroup 6 0xe428e86130a4a2be42ba80e309fa02bc04b800b0e5e00142b280011ca2028444780c90306027401a80b5009d000604b86130016155400180e30a4a14a428e803909fa02bc397800500020054007878d0906319438885410356001c00880ad014e02740358864801f000c01c861309fa14a42928015000a06140c08183019e003c7a4401595f201f420982fd0666005474840018002335402b81d3017d000e3098005012e010c0018db91dae11bc05884f300f6024c02082270452006c16b847d020232040f38bc88037000c76b84f3012e184c0028db9016201ec038808b008611bc397801b016e0cc402784e503a22ab4051803b0175000e04b80050c26002c00f84f3005200f402080cb00a2014c0318049067e000a014c097000a010c309872f05ae11f40248029056e0ae423c81571162229401888ca803f025c00280430c261cbc3c6801f05ae11f423c8049005e01ec03581bf00fa011c766804502bd00be3098097000a010c00f82d708fa01243c684790016159439780b1005e1734026806b001e06cc28f806106360d3c153806716b62d440fb8b6280c30b5c23c8005012e016c15e806104a62d42035c157057a0d82026c0b3065e055c15e888d10fe0b3c43e4049800a025c0208001005e01ea00fc005003e010e0c1888f00a900f61868096806309c45b7401f816e001400f80550c26025c03d800b0ac600c439780a100fe13940e88aad014602d401dc6951e9e14b457c401f8062184c3978005012e39ac54e802f003e023c7c0807500ca011c05a807e8063025c309800b000a000400d8285153a00a40d5803110ca024421e824d053601da018c0c109e610f415b806a8053025c3c6803c8037184c000800905aa01da004c055012e15040df8864800b006c018802d012e002400280cf016e132c1c881ef0b4212940448108803700c4004835b004a0a8c02484e9054210e401687730076006c4b3819b08a202dc265834a8037025c018802d12ce066c1ba802505b2152c054877305360eac1d7852d00860e44005801b08da074c7c081190051010e26580b680632c1c04b802d1f263e3c14384a90062009419e82d7021100c60378031018e010c043804c816b03440c685fb0aad021e2c980cc80ff062c3a0804e8097025418b400580120904002802d092e38dc2278038802702d4076804a800b001401282d7041500160128009005a004c11f809705b20b5c14d806d000a0df4256406d80da073a009c02d0012090404b800b8b4214940094009805a288400080090336025c005803d818600f2004c0091e4202a40434009833600b404b8a21000200f4061800b012e00b45108001007a016c792802d012e288400085b104020024002854b0051002604b85b1005a38ec7968e3d0012168427981cf09220522001c00300fd033e0018162819b000c07740cb800612f2063c003018d0316001810e8183000c08540bf8006032a059c003020d029e00180da80bf000c02f4073800601ca052c00304c1028e0018512813b000c1f1409b800606da04cc0030515024e001826e8123000c0dc408d80061462045c0030a8d02260018530810f000c21140858006122a041c0031cc101ee00180f280f3000c0d8407780060bb203ac003025d01c6001824280df000c1d1406d80060e4a000c003000101a60018b84803b000c00e4065800604f2031c0031a190156001819880a7000c582405180062c0201ec03d135a0af4454404d83ba3662021c00300621f7200dc0030b42006c1d18042809726e442d827b13b50016001800515c5011e76684d308261b141d68469094e168201ac0030aa208140ed80030199008601a8020806f000c215841d00a900a604b80ff005209d40f38069177100a604b80470096079c5dc8e0d1c26356c01b8029064601347968a1700de090465a862101c236ca025cc3d189a311c5a18bf9091e0c8c014804d09623f52023c097008e079c0928b42808f2ee401b8123142e32d2022c0031eb2014440a81988087000c06480bf18ed0106001801a807f0f341e58152806b000c53e81d5160100c600180ef018e16540ee8828804f000c097896901e5005e0018017005a03cc2558199004e006c018820b0b8617142ac403182c20b5c0a180ea8033000c10f8082802f00c400b8003005a04bc00d80410b8612ac01f852d07b200d406a845f01be1f9200bc003007e14b428f802d095604bc00d80410b8602b400180fd07b2004400480170032022c57e8349027a0dfc4cc83cf03f207cc0f18d2c807f000c0138031086600b4255812f003600fc02080110012005c00c808b0122163c2e1813d134625443f480b9017a243c4ec80c100f6272c03280d4807f000c018802d025e12ac2198027003601042c785c312a239ac01f4041800614e201fc00301aa10cc0e2828a806319ac23d8030807b0adc15c88c28063000c11980850536093c0c740278c26004e2d0852b00260ab426784d107ae009c20784531081009e00180131f1e08cc01e84cf09a2147c013803f0062000c067403f8006011c11980870df6040a018c00303b20f5c11982ad0062028407a8453068602ca018c003008e1a641194027800608cc0238a5b0d31004e00184d1004a009c009819905ca13cc14d821e804f000c01284cf09a200c450281990536009c1c88eb7010d) (q (ReplayFast.packedGroup 4 0x1a5a005c07b0126073c019802300da03b4141400980120b5c0124009800a025c00185b3010602c4049807b0c9e113400080090146002c0064009800600042d980830c9e11340028097016201ec02084970c6602545568a6900560022005c0030c9e113400280970b66020c058807b001e024c00080b90015003e302805d071900360208605012e0dac15b805b09e62354484802b04f223da005c0410c0a0e0404b82b700b613cc4ce8921005609e44c14003807201a401282d505b200040018039000a025c292800b0046003403980a713fe026a006c5250a3a3ce456a800680171474294802505ae0b5416c82cb0002000c01c8005012e027479c80810536150456a80c5003203a401f85050212082c432867902b209aa003c0ab0316073c0368023013e001c06880bd01da275a003cbbb177e07045e24003800e00e40028f9b1b720d7c1b78097004a0b5c005829d053e000c18680408017009416b8285000e00340008039000a3e6c1b3800b09720212005cdb9060a0062003c005007236e400380250ee60d6c000836f012e035c33985bb053e093c54780fb016d001e012835b0072025c12680d702a9000e0108037087100063098005012e002c0018039015e13f429280e30002003427988bf1e7e169c2078e8302020072000c0030a52) (ReplayFast.packedGroup 3 0x1680050006001c00080551b7202c2000c003000a001c04b807500820264000800d039e002403682b71ca2033c0fd8012801301540c580f90156008c05c8065156a01640484007801a025c2748003000a005c00580090002001c0078011011e02c43358e9b09ce15ac54c80c5076a0d6c2258c18802301ec0c580f9004602ac046805f01721994051400f89d2003c296804b07163dcc03d80a300da0342007cf7300f602940c580f900da05d2003c5230a3e256c4b4802700f2001c051804103161a54069400d85b201da005c1431ca2025c0b0845d001200040018005002e13a4005808f016219ac273856b076a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22102 : (runProg 6 (evenMask 217) (s22102,get4 s22102 0) p22102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h78 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4921 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1275 u29 29),Z6032,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2244 43),Z6963,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3291,Z7795,Z3291,Z3291⟩⟩,⟨⟨Z194,(R (R Z5079 u78 78) u84 84),Z194,Z194⟩,⟨Z1429,Z6350,Z1429,Z1429⟩,⟨(R u113 Z2521 113),Z7198,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩,⟨⟨(R Z508 u78 78),Z5295,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1756,Z6598,Z1756,Z1756⟩,⟨(R u120 Z2772 120),Z7454,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5507 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2017,Z6816,Z2017,Z2017⟩,⟨(R u107 Z3033 107),Z7607,(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨Z35,(R Z4950 u84 84),Z35,Z35⟩,⟨Z1315,Z6088,Z1315,Z1315⟩,⟨(R u109 Z2315 109),(R Z6999 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨Z263,(R (R (R Z5110 u78 78) u87 87) u112 112),Z263,Z263⟩,⟨(R u93 Z1506 93),Z6414,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2553 113),(R Z7253 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5335 u84 84) u87 87) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1850,Z6694,Z1850,Z1850⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7485,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,(R Z4157 u78 78)⟩,⟨⟨Z958,(R (R Z5580 u87 87) u112 112),Z958,Z958⟩,⟨Z2062,Z6857,Z2062,Z2062⟩,⟨(R Z3100 u92 92),(R Z7693 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩,(R (R Z4796 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4993,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1342,Z6160,Z1342,Z1342⟩,⟨(R u45 Z2335 45),Z7026,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩,⟨⟨Z341,(R (R Z5184 u78 78) u112 112),Z341,Z341⟩,⟨(R (R Z1542 u29 29) u32 32),(R Z6494 u92 92),(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,⟨Z2648,Z7403,Z2648,Z2648⟩,Z3800⟩,⟨⟨(R u109 Z659 109),(R Z5395 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1918 109),Z6728,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2947,Z7533,Z2947,Z2947⟩,(R Z4416 u87 87)⟩,⟨⟨Z1004,Z5707,Z1004,Z1004⟩,⟨Z2177,Z6892,Z2177,Z2177⟩,⟨Z3169,(R Z7738 u92 92),Z3169,Z3169⟩,(R (R Z4824 u72 72) u87 87)⟩⟩,⟨⟨⟨Z158,Z5055,Z158,Z158⟩,⟨Z1385,Z6308,Z1385,Z1385⟩,⟨Z2456,(R Z7097 u92 92),Z2456,Z2456⟩,Z3553⟩,⟨⟨(R u1 Z414 1),(R Z5214 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1610 93),(R Z6556 u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2713 113),Z7436,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3863⟩,⟨⟨Z776,(R (R Z5430 u86 86) u87 87),Z776,Z776⟩,⟨Z1981,Z6789,Z1981,Z1981⟩,⟨Z2986,Z7586,Z2986,Z2986⟩,(R Z4750 u72 72)⟩,⟨⟨Z1112,Z5956,Z1112,Z1112⟩,⟨(R u107 Z2227 107),Z6940,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3210,Z7776,Z3210,Z3210⟩,(R (R Z4889 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4925,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1287 93),Z6046,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2248 43),Z6970,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u96 Z3297 96),Z7814,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5085 u78 78) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1436 u32 32),Z6368,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u49 Z2525 49),Z7216,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩,⟨⟨(R u43 Z522 43),(R Z5304 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1779,Z6616,Z1779,Z1779⟩,⟨Z2787,Z7458,Z2787,Z2787⟩,(R Z4002 u72 72)⟩,⟨⟨Z894,(R Z5558 u87 87),Z894,Z894⟩,⟨Z2044,(R Z6842 u92 92),Z2044,Z2044⟩,⟨(R u107 Z3044 107),Z7623,(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4776 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4954 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1319,Z6110,Z1319,Z1319⟩,⟨(R u109 Z2320 109),Z7003,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372⟩,⟨⟨Z272,(R (R Z5122 u78 78) u112 112),Z272,Z272⟩,⟨(R u93 Z1513 93),Z6422,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2557 113),Z7258,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3760⟩,⟨⟨Z593,(R (R Z5347 u84 84) u112 112),Z593,Z593⟩,⟨Z1873,Z6710,Z1873,Z1873⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7492,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,(R Z4234 u112 112)⟩,⟨⟨Z982,Z5590,Z982,Z982⟩,⟨Z2076,Z6869,Z2076,Z2076⟩,⟨(R Z3104 u92 92),Z7704,(R Z3104 u92 92),(R Z3104 u92 92)⟩,(R (R Z4800 u72 72) u86 86)⟩⟩,⟨⟨⟨Z88,Z5000,Z88,Z88⟩,⟨Z1352,Z6182,Z1352,Z1352⟩,⟨(R u45 Z2339 45),Z7031,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3493⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5191 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u96 Z1558 96),Z6514,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2652,Z7412,Z2652,Z2652⟩,Z3816⟩,⟨⟨(R u16 Z682 16),(R Z5405 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u109 Z1931 109),Z6751,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2965,Z7537,Z2965,Z2965⟩,(R (R Z4733 u72 72) u78 78)⟩,⟨⟨Z1045,Z5795,Z1045,Z1045⟩,⟨Z2199,Z6902,Z2199,Z2199⟩,⟨Z3179,(R Z7747 u92 92),Z3179,Z3179⟩,(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z5059 u78 78) u87 87),Z162,Z162⟩,⟨(R Z1408 u92 92),Z6316,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2505 49),(R Z7136 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩,⟨⟨Z459,(R Z5221 u86 86),Z459,Z459⟩,⟨(R u96 (R u88 Z1660 88) 96),(R Z6568 u92 92),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨(R u113 Z2726 113),Z7441,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3874⟩,⟨⟨(R u16 Z782 16),(R (R Z5449 u86 86) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1986,Z6797,Z1986,Z1986⟩,⟨Z2991,(R Z7592 u92 92),Z2991,Z2991⟩,(R (R (R Z4754 u72 72) u78 78) u87 87)⟩,⟨⟨(R Z1117 u24 24),Z5978,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u107 Z2232 107),Z6944,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3234,Z7781,Z3234,Z3234⟩,(R Z4901 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4937 u84 84) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z6066,Z1307,Z1307⟩,⟨(R u107 Z2272 107),Z6991,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u120 (R u96 Z3305 96) 120),Z7844,(R u120 (R u96 Z3305 96) 120),(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5090 u78 78) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1497 93),Z6384,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),(R Z7238 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩,⟨⟨(R u107 Z547 107),Z5311,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1815 107),Z6672,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2815 120),Z7466,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4062 u86 86)⟩,⟨⟨Z908,(R Z5564 u87 87),Z908,Z908⟩,⟨Z2049,Z6848,Z2049,Z2049⟩,⟨Z3065,Z7627,Z3065,Z3065⟩,(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4965 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1323,Z6120,Z1323,Z1323⟩,⟨(R u109 Z2324 109),Z7007,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3380⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z5136 u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u93 Z1517 93),Z6432,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2579 49),Z7264,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5360 u84 84),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1881,Z6717,Z1881,Z1881⟩,⟨(R u120 Z2887 120),(R Z7522 u92 92),(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R (R Z4350 u86 86) u112 112)⟩,⟨⟨(R Z988 u87 87),Z5678,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6873,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u109 Z3139 109),Z7728,(R u109 Z3139 109),(R u109 Z3139 109)⟩,(R (R Z4811 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5031 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1356 u92 92),Z6206,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7068,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3500⟩,⟨⟨(R u16 Z355 16),(R Z5196 u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1591,Z6532,Z1591,Z1591⟩,⟨(R u120 Z2665 120),Z7417,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3825⟩,⟨⟨Z696,(R Z5415 u84 84),Z696,Z696⟩,⟨Z1955,Z6779,Z1955,Z1955⟩,⟨Z2973,Z7552,Z2973,Z2973⟩,(R (R Z4737 u72 72) u87 87)⟩,⟨⟨(R u93 Z1088 93),(R Z5830 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2203,Z6913,Z2203,Z2203⟩,⟨Z3197,(R Z7759 u92 92),Z3197,Z3197⟩,(R (R Z4871 u72 72) u112 112)⟩⟩,⟨⟨⟨Z166,(R Z5067 u78 78),Z166,Z166⟩,⟨Z1415,Z6332,Z1415,Z1415⟩,⟨(R u113 Z2509 113),Z7140,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3581⟩,⟨⟨Z478,(R Z5233 u87 87),Z478,Z478⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6580,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2754,(R Z7445 u92 92),Z2754,Z2754⟩,Z3880⟩,⟨⟨(R u16 Z790 16),(R Z5487 u86 86),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1990,Z6802,Z1990,Z1990⟩,⟨Z2996,Z7597,Z2996,Z2996⟩,(R (R Z4761 u72 72) u78 78)⟩,⟨⟨Z1163,(R Z5992 u92 92),Z1163,Z1163⟩,⟨(R u107 Z2236 107),Z6951,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3261,Z7786,Z3261,Z3261⟩,(R (R Z4905 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4945 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1311,Z6074,Z1311,Z1311⟩,⟨(R u45 Z2310 45),(R Z6995 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3322⟩,⟨⟨(R u65 Z237 65),(R (R Z5100 u78 78) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1501 93),Z6400,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2549 113),Z7246,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨(R u107 Z557 107),(R (R Z5328 u84 84) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1830 107),Z6682,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2821 120),Z7479,(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R Z933 u84 84),(R Z5570 u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2054,Z6852,Z2054,Z2054⟩,⟨Z3080,Z7632,Z3080,Z3080⟩,(R (R Z4790 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4976 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,Z6148,Z1327,Z1327⟩,⟨(R u109 Z2328 109),Z7013,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3432⟩,⟨⟨Z308,(R Z5169 u78 78),Z308,Z308⟩,⟨Z1537,Z6440,Z1537,Z1537⟩,⟨(R u113 Z2614 113),Z7398,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3794⟩,⟨⟨Z618,(R (R Z5385 u84 84) u112 112),Z618,Z618⟩,⟨Z1887,Z6723,Z1887,Z1887⟩,⟨(R u113 Z2928 113),(R Z7527 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4362 u86 86)⟩,⟨⟨Z997,(R Z5700 u112 112),Z997,Z997⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6880,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7734 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z4818 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5048 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1362,Z6296,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7078,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3517⟩,⟨⟨(R u16 Z364 16),(R Z5206 u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z6542 u92 92),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u49 Z2682 49),Z7421,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3845⟩,⟨⟨(R Z772 u80 80),(R (R Z5423 u86 86) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1967,Z6784,Z1967,Z1967⟩,⟨Z2979,Z7562,Z2979,Z2979⟩,(R Z4745 u72 72)⟩,⟨⟨Z1102,Z5850,Z1102,Z1102⟩,⟨(R u43 Z2212 43),Z6935,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3206,(R Z7768 u92 92),Z3206,Z3206⟩,(R Z4882 u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5072 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1422,Z6342,Z1422,Z1422⟩,⟨(R u113 Z2513 113),Z7191,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3599⟩,⟨⟨Z500,Z5256,Z500,Z500⟩,⟨Z1731,Z6592,Z1731,Z1731⟩,⟨Z2759,(R Z7450 u92 92),Z2759,Z2759⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5494 u86 86) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1994,Z6811,Z1994,Z1994⟩,⟨(R u43 Z3009 43),Z7601,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R (R Z4766 u72 72) u78 78)⟩,⟨⟨Z1167,Z6012,Z1167,Z1167⟩,⟨(R u107 Z2240 107),Z6958,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3265,Z7790,Z3265,Z3265⟩,(R Z4915 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4922 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1276 u29 29),Z6034,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2245 43),Z6965,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u120 Z3292 120),Z7796,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5080 u78 78) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1433,Z6352,Z1433,Z1433⟩,⟨Z2522,Z7200,Z2522,Z2522⟩,Z3632⟩,⟨⟨Z509,Z5296,Z509,Z509⟩,⟨Z1768,Z6599,Z1768,Z1768⟩,⟨(R u120 Z2774 120),Z7455,(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5527 u87 87) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2018,Z6817,Z2018,Z2018⟩,⟨(R u107 Z3035 107),Z7608,(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4951 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1316,Z6092,Z1316,Z1316⟩,⟨(R u109 Z2316 109),(R Z7000 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨Z267,(R (R Z5112 u78 78) u87 87),Z267,Z267⟩,⟨(R u93 Z1507 93),Z6416,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2554 113),(R Z7255 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3756⟩,⟨⟨Z579,(R (R Z5337 u84 84) u87 87),Z579,Z579⟩,⟨Z1853,Z6696,Z1853,Z1853⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7486,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z959,(R Z5584 u87 87),Z959,Z959⟩,⟨Z2064,Z6859,Z2064,Z2064⟩,⟨(R Z3101 u92 92),(R Z7695 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩,(R (R Z4797 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4994,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1343,Z6164,Z1343,Z1343⟩,⟨(R u45 Z2336 45),Z7027,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩,⟨⟨Z344,(R (R Z5185 u78 78) u112 112),Z344,Z344⟩,⟨(R u96 (R u93 Z1546 93) 96),(R Z6496 u92 92),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨(R Z2649 u56 56),Z7406,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3810⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5396 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z1924 109),Z6730,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2958,Z7534,Z2958,Z2958⟩,(R Z4450 u112 112)⟩,⟨⟨Z1005,(R Z5791 u112 112),Z1005,Z1005⟩,⟨Z2178,Z6893,Z2178,Z2178⟩,⟨Z3171,(R Z7739 u92 92),Z3171,Z3171⟩,(R (R Z4825 u72 72) u87 87)⟩⟩,⟨⟨⟨Z159,Z5056,Z159,Z159⟩,⟨Z1397,(R Z6310 u92 92),Z1397,Z1397⟩,⟨(R u49 Z2490 49),Z7098,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3557⟩,⟨⟨(R u1 Z417 1),(R (R Z5217 u86 86) u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 Z1611 93),(R Z6560 u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2714 113),Z7438,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨(R u16 Z778 16),(R Z5435 u86 86),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1982,Z6790,Z1982,Z1982⟩,⟨Z2987,Z7587,Z2987,Z2987⟩,(R (R Z4751 u72 72) u78 78)⟩,⟨⟨Z1113,Z5960,Z1113,Z1113⟩,⟨(R u107 Z2228 107),Z6941,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z7777,Z3211,Z3211⟩,(R (R Z4895 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4932 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1292 93),Z6050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2252 43),(R Z6982 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u120 (R u96 Z3299 96) 120),Z7823,(R u120 (R u96 Z3299 96) 120),(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5086 u78 78) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1439 u32 32),Z6372,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u49 Z2526 49),(R Z7217 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩,⟨⟨(R u43 Z531 43),(R Z5305 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1780,Z6620,Z1780,Z1780⟩,⟨Z2807,Z7459,Z2807,Z2807⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z905,(R Z5559 u87 87),Z905,Z905⟩,⟨Z2046,(R Z6843 u92 92),Z2046,Z2046⟩,⟨(R u107 Z3045 107),Z7624,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4961 u86 86) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1320,Z6112,Z1320,Z1320⟩,⟨(R u109 Z2321 109),Z7004,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨Z273,(R Z5129 u78 78),Z273,Z273⟩,⟨(R u93 Z1514 93),Z6426,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2558 113),Z7261,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩,⟨⟨Z606,(R Z5349 u84 84),Z606,Z606⟩,⟨Z1875,Z6712,Z1875,Z1875⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7496,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,(R Z4236 u112 112)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5620 u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u120 Z2078 120),Z6870,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u45 Z3108 45),Z7711,(R u45 Z3108 45),(R u45 Z3108 45)⟩,(R (R Z4801 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5001,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,(R Z6194 u92 92),Z1353,Z1353⟩,⟨(R u109 Z2360 109),Z7032,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5192 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1572,Z6518,Z1572,Z1572⟩,⟨(R Z2653 u56 56),(R Z7413 u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3817⟩,⟨⟨(R u16 Z683 16),(R (R Z5409 u84 84) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1939,Z6755,Z1939,Z1939⟩,⟨Z2968,Z7538,Z2968,Z2968⟩,(R Z4734 u72 72)⟩,⟨⟨(R Z1063 u29 29),Z5814,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2200,Z6906,Z2200,Z2200⟩,⟨Z3181,(R Z7750 u92 92),Z3181,Z3181⟩,(R Z4847 u72 72)⟩⟩,⟨⟨⟨Z163,(R Z5060 u78 78),Z163,Z163⟩,⟨(R Z1409 u92 92),Z6320,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2506 113),Z7137,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩,⟨⟨Z471,(R Z5228 u87 87),Z471,Z471⟩,⟨(R u96 (R u88 Z1666 88) 96),Z6572,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨Z2731,Z7442,Z2731,Z2731⟩,Z3875⟩,⟨⟨(R u16 Z784 16),(R Z5452 u86 86),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1987,Z6798,Z1987,Z1987⟩,⟨Z2993,(R Z7593 u92 92),Z2993,Z2993⟩,(R (R Z4755 u72 72) u78 78)⟩,⟨⟨Z1159,Z5980,Z1159,Z1159⟩,⟨(R u107 Z2233 107),Z6945,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3236,Z7782,Z3236,Z3236⟩,(R Z4902 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4938 u84 84) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1308,Z6068,Z1308,Z1308⟩,⟨(R u107 Z2276 107),(R Z6992 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u120 (R u96 Z3308 96) 120),Z7845,(R u120 (R u96 Z3308 96) 120),(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z5094 u78 78) u86 86),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1498 93),Z6386,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),Z7239,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩,⟨⟨(R u107 Z548 107),Z5312,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1818 107),Z6674,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2816 120),Z7467,(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R Z4104 u112 112)⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5565 u87 87),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2050,Z6849,Z2050,Z2050⟩,⟨Z3067,Z7628,Z3067,Z3067⟩,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4970 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1324,(R Z6132 u92 92),Z1324,Z1324⟩,⟨(R u109 Z2325 109),Z7008,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3412⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5157 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u93 Z1518 93),Z6434,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2588 49),Z7288,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3773⟩,⟨⟨(R Z615 u92 92),(R Z5362 u84 84),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1884,Z6718,Z1884,Z1884⟩,⟨(R u49 Z2902 49),(R Z7523 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4352 u86 86) u112 112)⟩,⟨⟨Z991,(R Z5682 u112 112),Z991,Z991⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6874,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7729,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R Z4812 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5035,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1359 u92 92),Z6214,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7069,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3501⟩,⟨⟨Z357,(R Z5201 u84 84),Z357,Z357⟩,⟨Z1592,(R Z6534 u92 92),Z1592,Z1592⟩,⟨(R u120 Z2671 120),Z7418,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3830⟩,⟨⟨Z724,(R Z5416 u84 84),Z724,Z724⟩,⟨Z1956,Z6780,Z1956,Z1956⟩,⟨Z2975,Z7553,Z2975,Z2975⟩,(R Z4738 u72 72)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5831 u112 112),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2204,Z6915,Z2204,Z2204⟩,⟨Z3201,(R Z7763 u92 92),Z3201,Z3201⟩,(R Z4874 u72 72)⟩⟩,⟨⟨⟨Z167,(R (R Z5068 u78 78) u112 112),Z167,Z167⟩,⟨Z1416,Z6334,Z1416,Z1416⟩,⟨(R u113 Z2510 113),Z7141,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3582⟩,⟨⟨Z480,(R Z5234 u87 87),Z480,Z480⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6582,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2755 u56 56),(R Z7447 u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3881⟩,⟨⟨(R u16 Z792 16),(R (R Z5489 u86 86) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1991,Z6805,Z1991,Z1991⟩,⟨Z2997,Z7598,Z2997,Z2997⟩,(R (R Z4762 u72 72) u78 78)⟩,⟨⟨Z1164,Z5994,Z1164,Z1164⟩,⟨(R u107 Z2237 107),Z6954,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3262,Z7787,Z3262,Z3262⟩,(R (R Z4906 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4946 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1312,Z6078,Z1312,Z1312⟩,⟨(R u45 Z2312 45),(R Z6996 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3324⟩,⟨⟨(R u65 Z239 65),(R (R Z5101 u78 78) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1503 93),Z6406,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2550 113),Z7247,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3713⟩,⟨⟨(R u107 Z558 107),(R (R Z5331 u84 84) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1837,Z6686,Z1837,Z1837⟩,⟨(R Z2839 u87 87),Z7481,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4136 u78 78) u87 87)⟩,⟨⟨(R Z934 u86 86),(R Z5571 u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2056,Z6853,Z2056,Z2056⟩,⟨Z3089,(R Z7688 u92 92),Z3089,Z3089⟩,(R (R Z4791 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4977 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1333,Z6152,Z1333,Z1333⟩,⟨(R u45 Z2330 45),Z7017,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3447⟩,⟨⟨Z309,(R Z5170 u78 78),Z309,Z309⟩,⟨Z1538,Z6442,Z1538,Z1538⟩,⟨(R u113 Z2616 113),Z7400,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3795⟩,⟨⟨(R u45 Z622 45),(R Z5387 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1888,Z6725,Z1888,Z1888⟩,⟨(R u113 Z2937 113),(R Z7530 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4364 u86 86)⟩,⟨⟨Z998,(R Z5701 u112 112),Z998,Z998⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6886,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7735 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4819 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5049 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1365,Z6298,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7081,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3519⟩,⟨⟨Z366,(R Z5207 u84 84),Z366,Z366⟩,⟨(R u96 Z1604 96),(R Z6550 u92 92),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2688 49),Z7422,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩,⟨⟨(R Z773 u80 80),(R (R Z5424 u86 86) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1973,Z6785,Z1973,Z1973⟩,⟨Z2983,Z7563,Z2983,Z2983⟩,(R (R Z4746 u72 72) u112 112)⟩,⟨⟨Z1103,(R Z5866 u112 112),Z1103,Z1103⟩,⟨(R u43 Z2213 43),(R Z6936 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3207,Z7771,Z3207,Z3207⟩,(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5073 u78 78) u84 84) u86 86),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1423,Z6344,Z1423,Z1423⟩,⟨(R u113 Z2515 113),(R Z7192 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3601⟩,⟨⟨Z501,(R Z5280 u112 112),Z501,Z501⟩,⟨Z1742,Z6594,Z1742,Z1742⟩,⟨(R u120 Z2762 120),(R Z7451 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5501 u86 86) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1995,Z6812,Z1995,Z1995⟩,⟨(R u43 Z3018 43),Z7602,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R (R Z4767 u72 72) u78 78)⟩,⟨⟨Z1168,Z6016,Z1168,Z1168⟩,⟨(R u107 Z2241 107),Z6960,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3267,Z7791,Z3267,Z3267⟩,(R (R Z4916 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4923 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1278,Z6036,Z1278,Z1278⟩,⟨(R u43 Z2246 43),Z6966,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u96 Z3294 96),Z7808,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z5081 u78 78) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1434 u32 32),(R Z6364 u92 92),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u49 Z2523 49),Z7201,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩,⟨⟨(R Z510 u78 78),Z5297,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1774,Z6600,Z1774,Z1774⟩,⟨Z2777,Z7456,Z2777,Z2777⟩,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5530 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2032,Z6833,Z2032,Z2032⟩,⟨(R u107 Z3037 107),Z7610,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4952 u86 86) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1317,Z6094,Z1317,Z1317⟩,⟨(R u109 Z2317 109),Z7001,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨Z268,(R (R Z5113 u78 78) u87 87),Z268,Z268⟩,⟨(R u93 Z1509 93),Z6418,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2555 113),(R Z7256 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩,⟨⟨(R u16 Z582 16),(R (R Z5338 u84 84) u87 87),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1856,Z6700,Z1856,Z1856⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7488,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,(R Z4182 u78 78)⟩,⟨⟨Z960,(R Z5585 u87 87),Z960,Z960⟩,⟨Z2067,Z6863,Z2067,Z2067⟩,⟨(R Z3102 u92 92),(R Z7696 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (R Z4798 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4997 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1350,Z6168,Z1350,Z1350⟩,⟨(R u45 Z2337 45),Z7029,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5186 u78 78) u112 112),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z6498,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R Z2650 u56 56),Z7407,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3811⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5401 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1925 109),Z6739,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2959,Z7535,Z2959,Z2959⟩,(R Z4494 u112 112)⟩,⟨⟨Z1009,Z5793,Z1009,Z1009⟩,⟨Z2180,Z6896,Z2180,Z2180⟩,⟨Z3173,(R Z7740 u92 92),Z3173,Z3173⟩,(R Z4826 u72 72)⟩⟩,⟨⟨⟨Z160,(R (R Z5057 u78 78) u84 84),Z160,Z160⟩,⟨Z1403,(R Z6312 u92 92),Z1403,Z1403⟩,⟨(R u49 Z2496 49),Z7103,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3559⟩,⟨⟨(R u65 Z437 65),(R Z5219 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1614 93),(R Z6562 u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2720 113),Z7439,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩,⟨⟨(R u16 Z779 16),(R (R Z5438 u86 86) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1984,Z6792,Z1984,Z1984⟩,⟨Z2988,(R Z7588 u92 92),Z2988,Z2988⟩,(R (R (R Z4752 u72 72) u78 78) u84 84)⟩,⟨⟨Z1114,Z5962,Z1114,Z1114⟩,⟨(R u107 Z2229 107),Z6942,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3220,Z7778,Z3220,Z3220⟩,(R (R Z4896 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4934,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1293 93),Z6058,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2270 107),Z6983,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u120 Z3301 120),Z7829,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5087 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1493 93),Z6376,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),Z7218,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3654⟩,⟨⟨(R u107 Z542 107),(R Z5306 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1781,Z6638,Z1781,Z1781⟩,⟨(R Z2808 u56 56),Z7460,(R Z2808 u56 56),(R Z2808 u56 56)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z906,(R (R Z5561 u87 87) u112 112),Z906,Z906⟩,⟨Z2047,(R Z6844 u92 92),Z2047,Z2047⟩,⟨Z3052,Z7625,Z3052,Z3052⟩,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4963 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,Z6116,Z1321,Z1321⟩,⟨(R u109 Z2322 109),Z7005,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5130 u78 78),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u93 Z1515 93),Z6428,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2575,Z7262,Z2575,Z2575⟩,Z3763⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5351 u84 84),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1876,Z6714,Z1876,Z1876⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7497,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5645 u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u120 Z2081 120),Z6871,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u109 Z3134 109),Z7725,(R u109 Z3134 109),(R u109 Z3134 109)⟩,(R (R (R Z4808 u72 72) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5021,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1354 u92 92),Z6198,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2361 109),Z7033,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩,⟨⟨(R Z352 u87 87),(R (R Z5193 u84 84) u86 86),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1589,Z6526,Z1589,Z1589⟩,⟨(R Z2654 u56 56),Z7414,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3818⟩,⟨⟨(R u16 Z685 16),(R (R Z5410 u84 84) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1943,Z6758,Z1943,Z1943⟩,⟨Z2970,Z7542,Z2970,Z2970⟩,(R (R Z4735 u72 72) u84 84)⟩,⟨⟨Z1065,Z5821,Z1065,Z1065⟩,⟨Z2201,(R Z6907 u92 92),Z2201,Z2201⟩,⟨Z3182,(R Z7754 u92 92),Z3182,Z3182⟩,(R Z4848 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z5061 u78 78),Z164,Z164⟩,⟨(R Z1410 u92 92),Z6326,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2507 113),Z7138,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3574⟩,⟨⟨Z472,(R (R Z5230 u87 87) u112 112),Z472,Z472⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z6574,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨Z2734,Z7443,Z2734,Z2734⟩,Z3876⟩,⟨⟨(R u16 Z786 16),(R Z5453 u86 86),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1988,Z6800,Z1988,Z1988⟩,⟨Z2994,(R Z7595 u92 92),Z2994,Z2994⟩,(R (R Z4756 u72 72) u78 78)⟩,⟨⟨Z1160,Z5986,Z1160,Z1160⟩,⟨(R u107 Z2234 107),(R Z6949 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3258,Z7783,Z3258,Z3258⟩,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4939 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1309,Z6070,Z1309,Z1309⟩,⟨(R u107 Z2277 107),(R Z6993 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3318,Z7851,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5097 u78 78) u86 86) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1499 93),Z6388,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z7240,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3691⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5313 u84 84) u86 86) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1827 107),Z6676,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2818 120),Z7475,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4124 u78 78)⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z5567 u87 87) u112 112),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2051,Z6850,Z2051,Z2051⟩,⟨Z3070,Z7629,Z3070,Z3070⟩,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4971 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1325,Z6136,Z1325,Z1325⟩,⟨(R u109 Z2326 109),Z7011,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3413⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R Z5160 u78 78) u112 112),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1519,Z6436,Z1519,Z1519⟩,⟨(R u113 Z2602 113),Z7289,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3774⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5382 u84 84),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1885,(R Z6721 u92 92),Z1885,Z1885⟩,⟨(R u113 Z2921 113),(R Z7525 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4358 u86 86)⟩,⟨⟨Z992,Z5685,Z992,Z992⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6878,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3143 109),Z7732,(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R (R Z4814 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5037 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,Z6218,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7072 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3503⟩,⟨⟨Z360,(R (R Z5203 u84 84) u112 112),Z360,Z360⟩,⟨(R u96 (R u93 Z1599 93) 96),(R Z6536 u92 92),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R Z2678 u84 84),Z7419,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3842⟩,⟨⟨(R u16 Z732 16),(R Z5417 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1959,Z6782,Z1959,Z1959⟩,⟨Z2976,Z7557,Z2976,Z2976⟩,(R Z4739 u72 72)⟩,⟨⟨Z1100,(R Z5844 u112 112),Z1100,Z1100⟩,⟨Z2205,Z6932,Z2205,Z2205⟩,⟨Z3202,(R Z7764 u92 92),Z3202,Z3202⟩,(R (R Z4878 u72 72) u112 112)⟩⟩,⟨⟨⟨Z176,(R Z5070 u78 78),Z176,Z176⟩,⟨Z1417,Z6336,Z1417,Z1417⟩,⟨(R u113 Z2511 113),Z7142,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩,⟨⟨Z483,(R Z5242 u112 112),Z483,Z483⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6586,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2756 u56 56),(R Z7448 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3882⟩,⟨⟨(R u16 Z795 16),(R Z5491 u86 86),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1992,(R Z6808 u92 92),Z1992,Z1992⟩,⟨Z2998,Z7599,Z2998,Z2998⟩,(R (R (R Z4763 u72 72) u78 78) u112 112)⟩,⟨⟨Z1165,Z5996,Z1165,Z1165⟩,⟨(R u107 Z2238 107),Z6955,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3263,Z7788,Z3263,Z3263⟩,(R Z4908 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4947 u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1313,Z6082,Z1313,Z1313⟩,⟨(R u109 Z2313 109),(R Z6997 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3325⟩,⟨⟨Z247,(R (R Z5107 u78 78) u87 87),Z247,Z247⟩,⟨(R u93 Z1504 93),(R Z6410 u92 92),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2551 113),(R Z7248 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3715⟩,⟨⟨Z565,(R (R Z5332 u84 84) u87 87),Z565,Z565⟩,⟨Z1847,Z6690,Z1847,Z1847⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7483,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R Z4138 u78 78)⟩,⟨⟨Z936,(R (R Z5578 u87 87) u112 112),Z936,Z936⟩,⟨Z2058,Z6854,Z2058,Z2058⟩,⟨Z3092,(R Z7689 u92 92),Z3092,Z3092⟩,(R (R Z4792 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4978 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1338,Z6154,Z1338,Z1338⟩,⟨(R u45 Z2331 45),Z7021,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3454⟩,⟨⟨Z310,(R Z5171 u78 78),Z310,Z310⟩,⟨Z1539,Z6446,Z1539,Z1539⟩,⟨(R u113 Z2617 113),(R Z7401 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3797⟩,⟨⟨(R Z639 u29 29),(R (R Z5392 u84 84) u112 112),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨Z1889,Z6726,Z1889,Z1889⟩,⟨Z2942,Z7531,Z2942,Z2942⟩,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z999,Z5705,Z999,Z999⟩,⟨Z2155,Z6888,Z2155,Z2155⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7736 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R (R Z4821 u72 72) u87 87) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5050 u112 112),Z139,Z139⟩,⟨Z1371,Z6300,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7086,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3521⟩,⟨⟨(R u16 Z368 16),(R (R Z5208 u86 86) u87 87),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u96 Z1605 96),(R Z6552 u92 92),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2694 49),(R Z7434 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3859⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5426 u86 86) u87 87) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1975,Z6787,Z1975,Z1975⟩,⟨Z2984,(R Z7578 u92 92),Z2984,Z2984⟩,(R Z4748 u72 72)⟩,⟨⟨Z1104,(R Z5867 u112 112),Z1104,Z1104⟩,⟨(R u43 Z2225 43),Z6937,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3208,Z7772,Z3208,Z3208⟩,(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z5074 u78 78) u84 84) u87 87),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1427,Z6346,Z1427,Z1427⟩,⟨(R u113 Z2517 113),Z7193,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3602⟩,⟨⟨(R Z506 u78 78),(R Z5287 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1754,Z6596,Z1754,Z1754⟩,⟨(R u120 Z2763 120),(R Z7452 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5502 u86 86) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1996,Z6813,Z1996,Z1996⟩,⟨(R u107 Z3028 107),Z7603,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R (R Z4768 u72 72) u84 84)⟩,⟨⟨Z1257,Z6020,Z1257,Z1257⟩,⟨Z2242,(R Z6961 u92 92),Z2242,Z2242⟩,⟨Z3270,Z7792,Z3270,Z3270⟩,(R Z4919 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4924,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1281 93),Z6044,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2247 43),Z6967,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u120 Z3295 120),Z7813,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1435 u32 32),Z6366,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u49 Z2524 49),Z7206,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635⟩,⟨⟨(R Z511 u78 78),(R Z5298 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1778,Z6608,Z1778,Z1778⟩,⟨(R Z2785 u86 86),Z7457,(R Z2785 u86 86),(R Z2785 u86 86)⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨Z883,(R Z5556 u87 87),Z883,Z883⟩,⟨Z2043,(R Z6839 u92 92),Z2043,Z2043⟩,⟨(R u107 Z3042 107),Z7619,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4953 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1318,Z6100,Z1318,Z1318⟩,⟨(R u109 Z2319 109),Z7002,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3359⟩,⟨⟨Z269,(R (R Z5114 u78 78) u87 87),Z269,Z269⟩,⟨(R u93 Z1510 93),Z6420,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2556 113),Z7257,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3759⟩,⟨⟨Z589,(R (R Z5339 u84 84) u87 87),Z589,Z589⟩,⟨Z1859,Z6708,Z1859,Z1859⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7491 u92 92),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,Z4202⟩,⟨⟨Z962,(R Z5586 u87 87),Z962,Z962⟩,⟨(R Z2072 u56 56),Z6865,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z3103 u92 92),Z7703,(R Z3103 u92 92),(R Z3103 u92 92)⟩,(R (R (R Z4799 u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4999,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1351,Z6178,Z1351,Z1351⟩,⟨(R u45 Z2338 45),Z7030,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3491⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5190 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u93 Z1552 93),Z6506,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2651 u56 56),Z7410,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3813⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5402 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1930 109),Z6742,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2962,Z7536,Z2962,Z2962⟩,Z4589⟩,⟨⟨Z1042,Z5794,Z1042,Z1042⟩,⟨Z2197,Z6897,Z2197,Z2197⟩,⟨Z3176,(R Z7744 u92 92),Z3176,Z3176⟩,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z5058 u78 78) u86 86),Z161,Z161⟩,⟨(R Z1407 u92 92),Z6314,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2499 49),(R Z7128 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3561⟩,⟨⟨(R u65 Z440 65),(R Z5220 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R Z6564 u92 92),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u113 Z2725 113),Z7440,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3873⟩,⟨⟨(R u16 Z781 16),(R Z5446 u86 86),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1985,(R Z6796 u92 92),Z1985,Z1985⟩,⟨Z2990,(R Z7590 u92 92),Z2990,Z2990⟩,(R (R (R Z4753 u72 72) u78 78) u86 86)⟩,⟨⟨Z1115,Z5972,Z1115,Z1115⟩,⟨(R u107 Z2230 107),Z6943,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3232,Z7779,Z3232,Z3232⟩,(R (R Z4897 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4935,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1304,(R Z6062 u92 92),Z1304,Z1304⟩,⟨(R u107 Z2271 107),Z6990,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u96 Z3303 96),Z7833,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5088 u78 78) u86 86) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1494 93),Z6380,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),Z7225,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3677⟩,⟨⟨(R u107 Z545 107),Z5310,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1782,Z6660,Z1782,Z1782⟩,⟨(R Z2810 u56 56),Z7464,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4052 u78 78)⟩,⟨⟨Z907,(R Z5563 u87 87),Z907,Z907⟩,⟨Z2048,(R Z6847 u92 92),Z2048,Z2048⟩,⟨Z3063,Z7626,Z3063,Z3063⟩,(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4964 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1322,Z6118,Z1322,Z1322⟩,⟨(R u109 Z2323 109),Z7006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z5133 u78 78) u112 112),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u93 Z1516 93),Z6430,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2576 49),Z7263,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3765⟩,⟨⟨(R Z613 u80 80),(R (R Z5358 u84 84) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1879,Z6716,Z1879,Z1879⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7499,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩,(R Z4338 u86 86)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5672,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u120 Z2087 120),Z6872,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u109 Z3137 109),Z7726,(R u109 Z3137 109),(R u109 Z3137 109)⟩,(R (R Z4810 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5024 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1355 u92 92),Z6204,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2363 109),Z7036,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨Z354,(R (R Z5194 u84 84) u87 87),Z354,Z354⟩,⟨Z1590,Z6528,Z1590,Z1590⟩,⟨(R u120 Z2659 120),Z7415,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3823⟩,⟨⟨Z688,(R (R Z5411 u84 84) u112 112),Z688,Z688⟩,⟨Z1953,Z6760,Z1953,Z1953⟩,⟨Z2972,Z7545,Z2972,Z2972⟩,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨(R Z1067 u29 29),(R Z5829 u112 112),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2202,Z6908,Z2202,Z2202⟩,⟨Z3195,(R Z7755 u92 92),Z3195,Z3195⟩,(R Z4868 u72 72)⟩⟩,⟨⟨⟨Z165,(R Z5066 u78 78),Z165,Z165⟩,⟨(R Z1411 u92 92),Z6328,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2508 113),Z7139,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨Z475,(R Z5232 u87 87),Z475,Z475⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6578,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2743,(R Z7444 u92 92),Z2743,Z2743⟩,Z3878⟩,⟨⟨(R u16 Z788 16),(R Z5481 u86 86),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1989,Z6801,Z1989,Z1989⟩,⟨Z2995,(R Z7596 u92 92),Z2995,Z2995⟩,(R (R Z4760 u72 72) u78 78)⟩,⟨⟨Z1161,(R Z5990 u92 92),Z1161,Z1161⟩,⟨(R u107 Z2235 107),Z6950,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3260,Z7784,Z3260,Z3260⟩,(R Z4904 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4944 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1310,Z6072,Z1310,Z1310⟩,⟨(R u107 Z2278 107),(R Z6994 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3320⟩,⟨⟨(R u65 Z233 65),(R (R Z5099 u78 78) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1500 93),Z6392,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u49 Z2532 49),Z7244,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5322 u84 84) u86 86) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1828 107),Z6680,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2819 120),Z7477,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5569 u87 87),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2053,Z6851,Z2053,Z2053⟩,⟨Z3075,Z7630,Z3075,Z3075⟩,(R (R (R Z4785 u72 72) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4974 u87 87) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1326,Z6140,Z1326,Z1326⟩,⟨(R u109 Z2327 109),Z7012,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3417⟩,⟨⟨Z300,(R (R Z5167 u78 78) u112 112),Z300,Z300⟩,⟨Z1536,Z6438,Z1536,Z1536⟩,⟨(R u113 Z2605 113),Z7292,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5383 u84 84),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1886,Z6722,Z1886,Z1886⟩,⟨(R u113 Z2924 113),(R Z7526 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4360 u86 86)⟩,⟨⟨Z993,(R Z5699 u112 112),Z993,Z993⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6879,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7733 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R (R Z4817 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5042 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,Z6226,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7073,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3506⟩,⟨⟨(R u16 Z362 16),(R Z5205 u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z6540 u92 92),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨Z2681,Z7420,Z2681,Z2681⟩,Z3843⟩,⟨⟨Z761,(R (R Z5419 u86 86) u87 87),Z761,Z761⟩,⟨Z1962,(R Z6783 u92 92),Z1962,Z1962⟩,⟨Z2978,Z7561,Z2978,Z2978⟩,(R Z4743 u72 72)⟩,⟨⟨Z1101,(R Z5845 u112 112),Z1101,Z1101⟩,⟨Z2206,Z6933,Z2206,Z2206⟩,⟨Z3205,(R Z7765 u92 92),Z3205,Z3205⟩,(R Z4880 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5071 u78 78),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1421,Z6340,Z1421,Z1421⟩,⟨(R u113 Z2512 113),Z7144,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3598⟩,⟨⟨Z489,(R Z5253 u112 112),Z489,Z489⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6588,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2757 u56 56),(R Z7449 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5492 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1993,Z6809,Z1993,Z1993⟩,⟨(R u43 Z3005 43),Z7600,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4765 u72 72) u78 78)⟩,⟨⟨Z1166,Z6008,Z1166,Z1166⟩,⟨(R u107 Z2239 107),Z6957,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3264,Z7789,Z3264,Z3264⟩,(R Z4909 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4949 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1314,Z6086,Z1314,Z1314⟩,⟨(R u109 Z2314 109),(R Z6998 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3328⟩,⟨⟨Z261,(R (R Z5108 u78 78) u87 87),Z261,Z261⟩,⟨(R u93 Z1505 93),(R Z6412 u92 92),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u113 Z2552 113),(R Z7249 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩,⟨⟨(R u16 Z576 16),(R (R Z5333 u84 84) u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1849,Z6692,Z1849,Z1849⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7484,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,(R Z4142 u78 78)⟩,⟨⟨Z941,(R (R Z5579 u87 87) u112 112),Z941,Z941⟩,⟨Z2060,Z6855,Z2060,Z2060⟩,⟨Z3099,(R Z7692 u92 92),Z3099,Z3099⟩,(R (R (R Z4794 u72 72) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4986 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z6156,Z1341,Z1341⟩,⟨(R u45 Z2332 45),Z7023,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨Z320,(R (R Z5178 u78 78) u112 112),Z320,Z320⟩,⟨(R (R Z1540 u29 29) u32 32),Z6448,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨Z2626,Z7402,Z2626,Z2626⟩,Z3799⟩,⟨⟨(R u109 Z657 109),(R Z5394 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u45 Z1892 45),Z6727,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2946,Z7532,Z2946,Z2946⟩,(R Z4414 u87 87)⟩,⟨⟨Z1003,Z5706,Z1003,Z1003⟩,⟨Z2175,(R Z6891 u92 92),Z2175,Z2175⟩,⟨Z3158,(R Z7737 u92 92),Z3158,Z3158⟩,(R (R Z4823 u72 72) u87 87)⟩⟩,⟨⟨⟨Z141,Z5054,Z141,Z141⟩,⟨Z1383,Z6306,Z1383,Z1383⟩,⟨(R u16 Z2455 16),Z7094,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3530⟩,⟨⟨(R u16 Z371 16),(R Z5210 u86 86),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u96 Z1608 96),(R Z6554 u92 92),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2708 113),Z7435,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩,⟨⟨(R Z775 u80 80),(R (R Z5429 u86 86) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1979,Z6788,Z1979,Z1979⟩,⟨Z2985,Z7579,Z2985,Z2985⟩,(R Z4749 u72 72)⟩,⟨⟨Z1105,Z5954,Z1105,Z1105⟩,⟨(R u107 Z2226 107),Z6938,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3209,Z7775,Z3209,Z3209⟩,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5076 u78 78) u84 84),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1428,Z6348,Z1428,Z1428⟩,⟨(R u113 Z2519 113),Z7194,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨(R Z507 u78 78),(R Z5293 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1755,Z6597,Z1755,Z1755⟩,⟨(R u120 Z2771 120),Z7453,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5506 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2006,Z6814,Z2006,Z2006⟩,⟨(R u107 Z3031 107),Z7604,(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R (R Z4769 u72 72) u86 86)⟩,⟨⟨Z1258,Z6028,Z1258,Z1258⟩,⟨(R u43 Z2243 43),Z6962,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3276,Z7793,Z3276,Z3276⟩,(R Z4920 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22102 ok22102)
