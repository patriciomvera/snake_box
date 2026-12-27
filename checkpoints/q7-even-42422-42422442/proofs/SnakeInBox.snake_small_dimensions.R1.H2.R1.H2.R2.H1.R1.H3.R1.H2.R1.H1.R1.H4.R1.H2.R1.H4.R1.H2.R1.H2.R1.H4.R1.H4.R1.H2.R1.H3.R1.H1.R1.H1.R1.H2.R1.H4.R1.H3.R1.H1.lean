import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s37825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662515) (lf 1098966279941685268) (lf 57349)) (node (lf 3959676955) (lf 3244397) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 8855256894083166552088) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 9371810780636921724982) (lf 8120901657) (lf 8120901657))) (node (node (lf 13745036271621) (lf 16712016089) (lf 6272640672762163413028) (lf 13745036271621)) (node (lf 8412526040113556504708) (lf 107212987154460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581217) (lf 900818886352863260) (lf 1581217) (lf 1581217)) (node (lf 1843297) (lf 950352989795991572) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3326217) (lf 8781505960878864318514) (lf 1171471)) (node (lf 130303739125925) (lf 16644595832) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 7379508364282998194206) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 1044923083607834632) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944596496389) (lf 3375425) (lf 15944596496389) (lf 15944596496389)) (node (lf 12148170901) (lf 139651063988348) (lf 12148170901) (lf 12148170901)) (node (lf 62128917192777) (lf 12885917760) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 8560054939110678544396) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 1335431) (lf 112434676557187077582389300) (lf 9002893894868871446548) (lf 1335431)) (node (lf 88521357615247) (lf 3375481) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389091357) (lf 7600959361861928157208) (lf 8389091357) (lf 8389091357)) (node (lf 761883) (lf 7822320312737077985344) (lf 761883) (lf 761883))) (node (node (lf 13490004101) (lf 8389615725) (lf 8707718976887310499876) (lf 13490004101)) (node (lf 1908903) (lf 107215269134364) (lf 1908903) (lf 1908903)) (node (lf 112713432342661) (lf 100063880069148) (lf 112713432342661) (lf 112713432342661)) (node (lf 942115) (lf 950352990869733412) (lf 942115) (lf 942115))) (node (node (lf 711647915559436422) (lf 3424537) (lf 1071984262045827152) (lf 711647915559436422)) (node (lf 62126769446929) (lf 864791194952532022) (lf 62126769446929) (lf 62126769446929)) (node (lf 100344827939109294114947084) (lf 1144001175227432990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196226605860044900) (lf 7231916385199915925512) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 810731505810817156) (lf 3457353) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 7084360451406527102992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327135043605) (lf 17046683772) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574799) (lf 1062926485121794060) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 4630683653) (lf 2023543) (lf 1062940782262845478) (lf 4630683653)) (node (lf 123705863954577) (lf 3408255) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244535) (lf 1116976278794076184) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 1008911877969543232) (lf 2056415) (lf 2056415))) (node (node (lf 10403045515) (lf 17114800369) (lf 7231916403891613597738) (lf 10403045515)) (node (lf 102815948431499) (lf 819744752982736926) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503794375) (lf 1144019866924613660) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 1098994318964588586) (lf 1597603) (lf 1597603))) (node (node (lf 44533509398537) (lf 3260709) (lf 44533509398537) (lf 44533509398537)) (node (lf 63225610018867) (lf 1144021520219095098) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523139599) (lf 7822230229749414133804) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175145161) (lf 1098953083654373384) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671546515) (lf 3391829) (lf 10671546515) (lf 10671546515)) (node (lf 12953510069) (lf 819738698689249304) (lf 12953510069) (lf 12953510069)) (node (lf 778329) (lf 837768495059386420) (lf 778329) (lf 778329)) (node (lf 1144046262788341966) (lf 87970460336142) (lf 1144046262788341966) (lf 1144046262788341966)))) (node (node (node (lf 4764803079) (lf 9372063017957968363702) (lf 97867272945714) (lf 4764803079)) (node (lf 1368227) (lf 107212048400400) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 12080021532) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820701) (lf 87970326142988) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017453136398098442) (lf 3162371) (lf 855780691592855600) (lf 81000834017453136398098442)) (node (lf 3020251149) (lf 12080930868) (lf 3020251149) (lf 3020251149)) (node (lf 99135164195684672269221896) (lf 1144030862041055260) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 6051171642093026263048) (lf 16443613413) (lf 16443613413))) (node (node (lf 792713258540826760) (lf 3195187) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 6863008549520194945170) (lf 1144024269602144328) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 139650057355316) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 1062937482385784844) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805780631) (lf 3490145) (lf 10805780631) (lf 10805780631)) (node (lf 2040001) (lf 105563317338136) (lf 2040001) (lf 2040001)) (node (lf 1728663) (lf 8265096207105371308084) (lf 1728663) (lf 1728663)) (node (lf 13577312604388730732592) (lf 8707655914397899292686) (lf 13577312604388730732592) (lf 13577312604388730732592))))) (node (node (node (node (lf 548871) (lf 9224480056519836713138) (lf 738671708118220820) (lf 548871)) (node (lf 12550627475) (lf 3285391) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998013082) (lf 7084387477402337886232) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 1144014369366966326) (lf 14564368537) (lf 14564368537))) (node (node (lf 9740205143287027277830) (lf 8389615723) (lf 8560054952304818077732) (lf 9740205143287027277830)) (node (lf 1324114368157466630) (lf 548892) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 581699) (lf 1008905279020367900) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1098994317488193556) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43432789811215) (lf 3293453) (lf 1044939574134571070) (lf 43432789811215)) (node (lf 130304007577741) (lf 1597564) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9150395795362336374814) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 6272631650169745866760) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 864770297587531792) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553901283135817486237712) (lf 123158993305676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057823917) (lf 7010555458514021908492) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1597579) (lf 136905641320629) (lf 9003056024455457079316) (lf 1597579)) (node (lf 105014166282383) (lf 3473785) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362444829) (lf 7600977376260437671960) (lf 4362444829) (lf 4362444829)) (node (lf 1007699) (lf 9371846814931498893376) (lf 1007699) (lf 1007699))) (node (node (lf 13490135177) (lf 14093884496544902529118) (lf 8707745998485074772004) (lf 13490135177)) (node (lf 1351817) (lf 116561319460892) (lf 1351817) (lf 1351817)) (node (lf 117111747289221) (lf 1008908577555300380) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 90165524168740) (lf 1990885) (lf 1990885))) (node (node (lf 927828394321764486) (lf 3391773) (lf 1099009158747635792) (lf 927828394321764486)) (node (lf 1369155863667154960) (lf 954870335600754742) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 112713566560397) (lf 105564659515436) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605860028488) (lf 8781442887394336833544) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 954862087049461892) (lf 3391821) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388647) (lf 9371756716550672252944) (lf 12282388647) (lf 12282388647)) (node (lf 102762974708232082422267924) (lf 7527091336166825705524) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13503521126143666995278) (lf 8781695091172493295628) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 11074084997) (lf 8523800691) (lf 882798996190953514) (lf 11074084997)) (node (lf 123708011454609) (lf 3539327) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956087) (lf 918821190502694940) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 1144019866925105216) (lf 1728667) (lf 1728667))) (node (node (lf 13624500363) (lf 17114734785) (lf 8781442906086034505770) (lf 13624500363)) (node (lf 837764100167843978) (lf 900827138461597726) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503777927) (lf 109959484866588) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 1062972119417978928) (lf 7852597349) (lf 7852597349))) (node (node (lf 79724190736521) (lf 3211559) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 1008911880586788928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 8264979109117012951084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 6272532573176966791180) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3539285) (lf 12282159239) (lf 12282159239)) (node (lf 1581239) (lf 1080947480969052184) (lf 1581239) (lf 1581239)) (node (lf 778263) (lf 9150449850652492824628) (lf 778263) (lf 778263)) (node (lf 62129856946257) (lf 1098966279539032078) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 9597689991) (lf 1693419988264583256) (lf 1044942876427747396) (lf 9597689991)) (node (lf 10773132750418740527108) (lf 878288798956634136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 864796144299327646) (lf 13422362652) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 950356287794053132) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787531) (lf 3252619) (lf 8560172052492199690288) (lf 112709673787531)) (node (lf 59926672416805) (lf 12483584058) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 131949717749788) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 639585919246123016) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 112163273277516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 12214829110) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 7010501415318493364236) (lf 1941613) (lf 1941613))) (node (node (lf 14563877013) (lf 3195235) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 10201563160) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 9150666023434607001652) (lf 2023575) (lf 2023575)) (node (lf 16175194345) (lf 855761999895183374) (lf 16175194345) (lf 16175194345))))) (node (node (node (node (lf 77978150488493595035746308) (lf 68727329415253) (lf 8707655917696434176020) (lf 77978150488493595035746308)) (node (lf 1946329101) (lf 3441009) (lf 1946329101) (lf 1946329101)) (node (lf 4362559533) (lf 8855274908481676066840) (lf 4362559533) (lf 4362559533)) (node (lf 16711885001) (lf 9150449853951027707962) (lf 16711885001) (lf 16711885001))) (node (node (lf 110510650499207) (lf 8523833403) (lf 8560081973902582349860) (lf 110510650499207)) (node (lf 11879637157) (lf 98960543219740) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 1144013269854748700) (lf 1663171) (lf 1663171)) (node (lf 15101272225) (lf 116009886548010) (lf 15101272225) (lf 15101272225))) (node (node (lf 9961593097067773902854) (lf 3440913) (lf 8781695118660283990078) (lf 9961593097067773902854)) (node (lf 8707655931444491223180) (lf 819754092724666420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 819742001921966110) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 8560027915313891016712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237060) (lf 3260741) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 711647914283483152) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 123159530176596) (lf 696403) (lf 696403)) (node (lf 1080994218402152620) (lf 8707655913298387664908) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 872488965) (lf 136905641074869) (lf 882795697656070180) (lf 872488965)) (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389042221) (lf 8855364980474223640600) (lf 8389042221) (lf 8389042221)) (node (lf 1007643) (lf 918839885421969472) (lf 1007643) (lf 1007643))) (node (node (lf 2885787659) (lf 115457101795695841518534718) (lf 8707908128071660404772) (lf 2885787659)) (node (lf 1908913) (lf 10939760668) (lf 1908913) (lf 1908913)) (node (lf 7822338331541218279556) (lf 900825483422728220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 950356289807319082) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854093) (lf 3408159) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686381) (lf 864793393975787578) (lf 16174686381) (lf 16174686381)) (node (lf 130305886822541) (lf 116559775957036) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257865) (lf 855758701360300040) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080579607) (lf 3408207) (lf 2080579607) (lf 2080579607)) (node (lf 12819292311) (lf 7379562399781945344016) (lf 12819292311) (lf 12819292311)) (node (lf 134704738771093) (lf 9150404814656219037748) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058063) (lf 6493920524759159963662) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 13221601413) (lf 17114800375) (lf 1071950180540858410) (lf 13221601413)) (node (lf 1008911880453079184) (lf 79169333723152) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823216705567) (lf 86869740339228) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 1080987064193646688) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143932939) (lf 16711950529) (lf 882798990822244394) (lf 42333143932939)) (node (lf 1053944578863022218) (lf 107212987924510) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 40136939708425) (lf 1144026463994478620) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 5239505895649074839560) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015049) (lf 3162411) (lf 97316511015049) (lf 97316511015049)) (node (lf 133602945179827) (lf 1144019869408149568) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 105565196386356) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255266859) (lf 8781289767206029213708) (lf 8255266859) (lf 8255266859))) (node (node (lf 10330573011789929414664) (lf 3490135) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2039991) (lf 6715326495137909162008) (lf 2039991) (lf 2039991)) (node (lf 103367511432038938879508502) (lf 9150485879449511854132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129856716849) (lf 8707601871202370748430) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11208351879) (lf 16712130805) (lf 127554087092304) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 864780748853870616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 15033171996) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1062972117002059788) (lf 794719) (lf 794719))) (node (node (lf 112711552868493) (lf 3318163) (lf 1062946276331094064) (lf 112711552868493)) (node (lf 3020201997) (lf 12885450816) (lf 3020201997) (lf 3020201997)) (node (lf 972888033719779464) (lf 94568603549726) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449944167) (lf 8781316786604770230280) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3178813) (lf 10134659219) (lf 10134659219)) (node (lf 7852171315) (lf 116561319788628) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412305) (lf 12483264570) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722662989) (lf 8707601870102859120652) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7969714099905612644488) (lf 3342691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840795) (lf 7822230218754297856024) (lf 3959840795) (lf 3959840795)) (node (lf 5973385289) (lf 7084387493895012302902) (lf 5973385289) (lf 5973385289)) (node (lf 132507057856689) (lf 1071934784022380558) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 1335429) (lf 66528306045013) (lf 9002812830075578630164) (lf 1335429)) (node (lf 10551960982613777399830) (lf 3195253) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3959857181) (lf 7822284261949826400280) (lf 3959857181) (lf 3959857181)) (node (lf 778333) (lf 918836586887086138) (lf 778333) (lf 778333))) (node (node (lf 9731907717) (lf 16846315707) (lf 801730898994544676) (lf 9731907717)) (node (lf 1450151) (lf 107214597963804) (lf 1450151) (lf 1450151)) (node (lf 97926681115941660810297348) (lf 927841584031383580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 10738196560) (lf 942181) (lf 942181))) (node (node (lf 113809185431687) (lf 3277077) (lf 8781695121958818873412) (lf 113809185431687)) (node (lf 1450033) (lf 1116991674574110772) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 9150449838557864919070) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 7231889363602151653384) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516071190661) (lf 3293511) (lf 99516071190661) (lf 99516071190661)) (node (lf 65425170161703) (lf 105562780467216) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728707) (lf 136354475212896) (lf 1728707) (lf 1728707)) (node (lf 1080994217999302828) (lf 8707718963693170966540) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 1409392645) (lf 1117027414004367540) (lf 1071946882005975076) (lf 1409392645)) (node (lf 88521357598865) (lf 3441021) (lf 88521357598865) (lf 88521357598865)) (node (lf 11658900736126495391788) (lf 9150539907251877609496) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1810635) (lf 927847084676726848) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 17114783935) (lf 792724799251415078) (lf 9597722763)) (node (lf 10994520700901422022666) (lf 13087522846) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1630279) (lf 1008911876090232860) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 116009885892650) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398543) (lf 3522847) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686353) (lf 1008913531397734458) (lf 16174686353) (lf 16174686353)) (node (lf 1062962225558880396) (lf 11543740460) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712016101) (lf 9002893888271801679880) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893331) (lf 3539279) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 1143993478646038544) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 7379535397975390371892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017742) (lf 765699907113009166) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 7231862348606289805445) (lf 16577880247) (lf 1062946279820984368) (lf 7231862348606289805445)) (node (lf 319523) (lf 878307490117713936) (lf 319523) (lf 319523)) (node (lf 106115691405471) (lf 864785690750451740) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389402717) (lf 950352988990685192) (lf 8389402717) (lf 8389402717))) (node (node (lf 42334217707533) (lf 139654621561024) (lf 1071950177185169450) (lf 42334217707533)) (node (lf 26941055131661) (lf 878301994438541356) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 1008922871206674460) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 7010393326728413020168) (lf 15906709733) (lf 15906709733))) (node (node (lf 97317584773261) (lf 3178801) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816619585683) (lf 954873085252239432) (lf 102816619585683) (lf 102816619585683)) (node (lf 999912930287337614) (lf 123157382692916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906726091) (lf 765699906978791436) (lf 15906726091) (lf 15906726091))) (node (node (lf 1261056275853246472) (lf 3375457) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1482905) (lf 94568200896536) (lf 1482905) (lf 1482905)) (node (lf 2023641) (lf 918833288352202804) (lf 2023641) (lf 2023641)) (node (lf 62129454063665) (lf 8781415869095107444750) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 7305658333200028598407) (lf 2040053) (lf 1062977066146562152) (lf 7305658333200028598407)) (node (lf 12148056197) (lf 954870333587488792) (lf 12148056197) (lf 12148056197)) (node (lf 106115691323553) (lf 17046683676) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 116008006844430) (lf 1843423) (lf 1843423))) (node (node (lf 7527046280383705464964) (lf 3547567) (lf 8781695110963702595632) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 13826023502) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296242312) (lf 105563719991326) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449927751) (lf 792721504474628104) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013756563) (lf 3211583) (lf 12013756563) (lf 12013756563)) (node (lf 7852171301) (lf 1144037463741677664) (lf 7852171301) (lf 7852171301)) (node (lf 44535388905489) (lf 116561118134336) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623630630956) (lf 6494019602851450667020) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946378251) (lf 3309929) (lf 1946378251) (lf 1946378251)) (node (lf 138001528610995) (lf 810731504132325400) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120967257) (lf 7379562420672666271798) (lf 8120967257) (lf 8120967257)) (node (lf 1990771) (lf 882793497827508244) (lf 1990771) (lf 1990771)))))) (node (node (node (node (node (lf 90117) (lf 16846348531) (lf 6493992585651732906004) (lf 90117)) (node (lf 10671579283) (lf 3342701) (lf 10671579283) (lf 10671579283)) (node (lf 855786745484361882) (lf 9150404799263056248856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 8265096208204882935862) (lf 15101272277) (lf 15101272277))) (node (node (lf 40133852274697) (lf 2056315) (lf 747687703466000420) (lf 40133852274697)) (node (lf 1368103) (lf 107213926793244) (lf 1368103) (lf 1368103)) (node (lf 12953460897) (lf 918833285130780700) (lf 12953460897) (lf 12953460897)) (node (lf 12986944728738600517712) (lf 950356288330924052) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204107) (lf 3178765) (lf 9003074055346641010738) (lf 17043571204107)) (node (lf 130303739125901) (lf 1015843) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 7527082316872943042590) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 1062937482117349384) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154611) (lf 9663905808) (lf 16443154611) (lf 16443154611)) (node (lf 53331750363153) (lf 139650862661696) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873069) (lf 8707628891700623392780) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1597575) (lf 112434528969722038816768052) (lf 1062930883168305172) (lf 1597575)) (node (lf 105014166282395) (lf 3408249) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362510381) (lf 7822320290746845429784) (lf 4362510381) (lf 4362510381)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315))) (node (node (lf 10268844169) (lf 8389566573) (lf 8781505953182282924068) (lf 10268844169)) (node (lf 1450149) (lf 109964249595932) (lf 1450149) (lf 1450149)) (node (lf 125908377215173) (lf 1144014369366392860) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 950356289404665892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7600770206283894702214) (lf 3490073) (lf 1099005860212703312) (lf 7600770206283894702214)) (node (lf 1369129474381414416) (lf 878307492667850806) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100344827939107644646129676) (lf 98967589650476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960349040712) (lf 792708306576998408) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954846693886673028) (lf 3490121) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503480342) (lf 7379508356586416799760) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 6863008549512073887796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324303) (lf 1071933684510752780) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 4630814725) (lf 8121147507) (lf 792727003643379754) (lf 4630814725)) (node (lf 123708011454623) (lf 3441023) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244511) (lf 10603446300) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 1080969472007602240) (lf 1826971) (lf 1826971))) (node (node (lf 11476787339) (lf 17114800353) (lf 792726998274670634) (lf 11476787339)) (node (lf 129205167038635) (lf 878301993499017246) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512007) (lf 954873077803057180) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 116010288545840) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389073414974177288) (lf 3309861) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 63225878454323) (lf 900827140743299136) (lf 63225878454323) (lf 63225878454323)) (node (lf 61028331806735) (lf 810742499248603180) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712016073) (lf 8781695088973470040072) (lf 16712016073) (lf 16712016073))) (node (node (lf 12282159251) (lf 3424597) (lf 12282159251) (lf 12282159251)) (node (lf 1499317) (lf 864774695634042904) (lf 1499317) (lf 1499317)) (node (lf 729159) (lf 7379562419573154644020) (lf 729159) (lf 729159)) (node (lf 1144045712696983758) (lf 1044923084010487822) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 2617368583) (lf 2039929) (lf 1098976176351641650) (lf 2617368583)) (node (lf 1400995) (lf 1144021517400522768) (lf 1400995) (lf 1400995)) (node (lf 140200551866551) (lf 12214255644) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369933) (lf 950349690724188172) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 8707718983484380266544) (lf 81000834017453136196747268)) (node (lf 7315234859) (lf 12080144436) (lf 7315234859) (lf 7315234859)) (node (lf 99135754527527676485877768) (lf 1117015860944044060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 6272532570977943535624) (lf 15906676933) (lf 15906676933))) (node (node (lf 792721505079378060) (lf 3227955) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8929061901273753084066) (lf 927853686511222860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 102266795671606) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 1098966279404814348) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688345) (lf 116558433779736) (lf 16711688345) (lf 16711688345)) (node (lf 1826967) (lf 9150539922645040398388) (lf 1826967) (lf 1826967)) (node (lf 132507192107241) (lf 8781442890692871716878) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 155659) (lf 2007157) (lf 8560027921910960783380) (lf 155659)) (node (lf 12550627467) (lf 3342703) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 7379535382582227583000) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 7379562422871689527354) (lf 15101272265) (lf 15101272265))) (node (node (lf 9740205143287027277828) (lf 8389615675) (lf 8707628904894762926116) (lf 9740205143287027277828)) (node (lf 10847144912192639614982) (lf 1597468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 1080962874132037660) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 1098959680724262932) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 43432789794827) (lf 3162383) (lf 1062953972912488510) (lf 43432789794827)) (node (lf 130303739076749) (lf 17047249022) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 810734802667208734) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 6493992579054663139336) (lf 16040911015) (lf 16040911015))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148056213) (lf 900799095143366672) (lf 12148056213) (lf 12148056213)) (node (lf 101553901350691461298454544) (lf 13691224140) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057627309) (lf 7231916387398939181068) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1597587) (lf 134706483601589) (lf 765702107344224292) (lf 1597587)) (node (lf 105014032031887) (lf 3506553) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389140525) (lf 8855355973274968883224) (lf 8389140525) (lf 8389140525)) (node (lf 679963) (lf 7600977398250670227520) (lf 679963) (lf 679963))) (node (node (lf 7379382255801213173892) (lf 14093884496544902398014) (lf 1044925280483409956) (lf 7379382255801213173892)) (node (lf 1908901) (lf 123156241842204) (lf 1908901) (lf 1908901)) (node (lf 125907840311429) (lf 1116994970222805020) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1062965521542905892) (lf 1876163) (lf 1876163))) (node (node (lf 927828394254614662) (lf 3440925) (lf 8781713156148537688168) (lf 927828394254614662)) (node (lf 11216124835161333661712) (lf 1008913531129298998) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130305886871693) (lf 109962706092076) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 801715505831755784) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087250813060) (lf 3440973) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282388631) (lf 819734305340571664) (lf 12282388631) (lf 12282388631)) (node (lf 121510599237829) (lf 7600878312461798129716) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203907735787) (lf 8781713105571002810380) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 13221568645) (lf 8523800679) (lf 93469226434602) (lf 13221568645)) (node (lf 864779649745617040) (lf 1597475) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 69823350956063) (lf 954849988058529820) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 918844283468480584) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 17114603713) (lf 9002803834970951778346) (lf 7453250302387237781643)) (node (lf 1053944578930204834) (lf 918841536971112478) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8486430125394151096454) (lf 1144024264971190300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 1071972721602969648) (lf 7047258181) (lf 7047258181))) (node (node (lf 88520417992845) (lf 3227943) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031319405306755432466) (lf 1080971125838446656) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 9150422824656682041388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 6493893502061884063756) (lf 7315742795) (lf 7315742795))) (node (node (lf 6715326495144419672198) (lf 3359063) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953510041) (lf 1116976278524887064) (lf 12953510041) (lf 12953510041)) (node (lf 974919) (lf 864790092823658548) (lf 974919) (lf 974919)) (node (lf 62129856946225) (lf 6272631653468280750094) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 10134560903) (lf 13872496543863466164312) (lf 1062957274937262148) (lf 10134560903)) (node (lf 10773348927599370608674) (lf 13087473688) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1144019871287689398) (lf 13690830876) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305037) (lf 1004399483322499084) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835723) (lf 3260675) (lf 8707746005082144538672) (lf 112711552835723)) (node (lf 3288702989) (lf 13087752250) (lf 3288702989) (lf 3288702989)) (node (lf 128107668906181) (lf 136347764326428) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 720657313366704136) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1144026468625399884) (lf 1482805) (lf 1482805)) (node (lf 62127843434569) (lf 139650191573046) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930667) (lf 7231862344203410636812) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10805780617) (lf 3228003) (lf 10805780617) (lf 10805780617)) (node (lf 4228341811) (lf 139648178307096) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002143725928598) (lf 1080962874937835572) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507192074417) (lf 882783597659455502) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1106053) (lf 68727597867109) (lf 9002803822876323872788) (lf 1106053)) (node (lf 10478164980977407000588) (lf 3457393) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362559517) (lf 9150422813661565763608) (lf 4362559517) (lf 4362559517)) (node (lf 14564270233) (lf 864793391358541882) (lf 14564270233) (lf 14564270233))) (node (node (lf 10268778631) (lf 17114816755) (lf 8707655926492527198244) (lf 10268778631)) (node (lf 1368229) (lf 107214463729692) (lf 1368229) (lf 1368229)) (node (lf 1613893) (lf 837769590141796380) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 96767761342512) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 87420906365067) (lf 3522833) (lf 1062957271447371844) (lf 87420906365067)) (node (lf 1062946280693907596) (lf 878301994975412276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928551710789) (lf 7379562407478526738462) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 8707601867903835865096) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3293509) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 94567664025616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942163) (lf 14228095060) (lf 942163) (lf 942163)) (node (lf 8855504637150434525356) (lf 8781442889593360089100) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1409359877) (lf 134705544077493) (lf 90170691551268) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 3375485) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389042205) (lf 9150512885654113337368) (lf 8389042205) (lf 8389042205)) (node (lf 104576584825608356753915930) (lf 9371864829330008408128) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5033271307) (lf 17114816751) (lf 9003056033251550101540) (lf 5033271307)) (node (lf 15637815433) (lf 13087244316) (lf 15637815433) (lf 15637815433)) (node (lf 8412634141899923931268) (lf 918839882200645660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 950357389318963242) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898509) (lf 3440927) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607917) (lf 878307492936286266) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629901) (lf 123156845821996) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 8560145008904202862600) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1677910023) (lf 3440975) (lf 1677910023) (lf 1677910023)) (node (lf 16577454263) (lf 7527136352371890192400) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206597) (lf 819754096549871668) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735759) (lf 666610815545278478) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 11074183301) (lf 16712130791) (lf 882802294725836848) (lf 11074183301)) (node (lf 8265006124671624741008) (lf 107212047613968) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823216672799) (lf 1144001175226662940) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 1117015861212676192) (lf 1810525) (lf 1810525))) (node (node (lf 42334217674763) (lf 16175079617) (lf 8560172049193664806954) (lf 42334217674763)) (node (lf 1417261) (lf 1144021518340046878) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 1008919572671741980) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 720652915320127496) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773263) (lf 3195179) (lf 97317584773263) (lf 97317584773263)) (node (lf 102816485367955) (lf 1144021520621748288) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717199) (lf 112162266251316) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 7231790286609372577804) (lf 7181262891) (lf 7181262891))) (node (node (lf 1261056275853262868) (lf 3359067) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16711606425) (lf 7084261376612771282968) (lf 16711606425) (lf 16711606425)) (node (lf 1777875) (lf 900818889842688052) (lf 1777875) (lf 1777875)) (node (lf 62129722695761) (lf 765690007347609614) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13355835527) (lf 136905775554793) (lf 129753110380624) (lf 13355835527)) (node (lf 12148121765) (lf 878307490654584856) (lf 12148121765) (lf 12148121765)) (node (lf 4362592305) (lf 16107044892) (lf 4362592305) (lf 4362592305)) (node (lf 778319) (lf 122606285078542) (lf 778319) (lf 778319))) (node (node (lf 112711552835717) (lf 3326211) (lf 1071953475720052784) (lf 112711552835717)) (node (lf 7315234853) (lf 13087801408) (lf 7315234853) (lf 7315234853)) (node (lf 1044945627757707400) (lf 98966650126366) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986815079) (lf 9002677715489687502856) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403094675) (lf 3244349) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 1144030866671910996) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434513) (lf 109964048269376) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930637) (lf 9002749775282748817420) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269787) (lf 3178857) (lf 1269787) (lf 1269787)) (node (lf 8254873651) (lf 8264952076524132401176) (lf 8254873651) (lf 8254873651)) (node (lf 8120901717) (lf 7822257256844736544822) (lf 8120901717) (lf 8120901717)) (node (lf 16175177905) (lf 1098956382189256718) (lf 16175177905) (lf 16175177905))))) (node (node (node (node (lf 1597573) (lf 66528305913909) (lf 9002866873271107174420) (lf 1597573)) (node (lf 10551960982613777399822) (lf 3277173) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389091381) (lf 8265006119719660945432) (lf 8389091381) (lf 8389091381)) (node (lf 761939) (lf 927843786141843514) (lf 761939) (lf 761939))) (node (node (lf 110510650499205) (lf 16846250171) (lf 8560090981101837107236) (lf 110510650499205)) (node (lf 11879637129) (lf 102265520603164) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 954863182198259740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 14966587472) (lf 876647) (lf 876647))) (node (node (lf 113810124972175) (lf 3293461) (lf 9003056050843736145988) (lf 113810124972175)) (node (lf 35737416605713) (lf 1116999922052169780) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947140) (lf 864777998195752990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 765686708812726280) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108257235077) (lf 3375433) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437260579116744491030) (lf 113259361976336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1990867) (lf 15033401440) (lf 1990867) (lf 1990867)) (node (lf 1957999) (lf 882782498147827724) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483134469) (lf 9150688575524852891828) (lf 1098968479770247204) (lf 2483134469)) (node (lf 106113677910169) (lf 3506557) (lf 106113677910169) (lf 106113677910169)) (node (lf 11658900732827557789724) (lf 1008889887736987672) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 2056413) (lf 9150539929242110165056) (lf 2056413) (lf 2056413))) (node (node (lf 10403029131) (lf 17114718399) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 10994736881380184383522) (lf 810734797835231262) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302198343) (lf 1080969471201902620) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 1044951123436044330) (lf 1925283) (lf 1925283))) (node (node (lf 26939175837705) (lf 3178789) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080969475564863632) (lf 1080971125435793466) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1062970472097464460) (lf 139649520484396) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638241481) (lf 1044909887320621064) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671562903) (lf 3244369) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 711652306021744664) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 7527109350565335220276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 792721504877281294) (lf 1144046262788374758) (lf 1144046262788374758)))) (node (node (node (lf 1105927) (lf 17114783975) (lf 1071953479075741744) (lf 1105927)) (node (lf 352291) (lf 900827137522073616) (lf 352291) (lf 352291)) (node (lf 140200686117051) (lf 900814488306286620) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321693) (lf 855758701561626632) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 139654084690112) (lf 8707908131370195288106) (lf 42334217805837)) (node (lf 59926672416811) (lf 918828892922937388) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 1080980466318344220) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 7231754255613330292744) (lf 16443580645) (lf 16443580645))) (node (node (lf 97317584773257) (lf 3211569) (lf 97317584773257) (lf 97317584773257)) (node (lf 133603213631667) (lf 1008916280780783688) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071978770998050958) (lf 131953475846196) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15906726059) (lf 792721504743063564) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520954929301) (lf 3408225) (lf 88520954929301) (lf 88520954929301)) (node (lf 2039989) (lf 6862963498122637312024) (lf 2039989) (lf 2039989)) (node (lf 1777815) (lf 9150512901047276126260) (lf 1777815) (lf 1777815)) (node (lf 13577312605488510992464) (lf 7231916388498450808846) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1122313) (lf 16712114409) (lf 1071986464424575084) (lf 1122313)) (node (lf 15369412773) (lf 1080971123154092056) (lf 15369412773) (lf 15369412773)) (node (lf 12953575601) (lf 819754091852234780) (lf 12953575601) (lf 12953575601)) (node (lf 1827023) (lf 1062972117136277518) (lf 1827023) (lf 1827023))) (node (node (lf 918828891648401546) (lf 3178761) (lf 9003056039848619868208) (lf 918828891648401546)) (node (lf 97318390292621) (lf 14228676692) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 10604216350) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 855771899257929736) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3244351) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 131954482577520) (lf 7852171285) (lf 7852171285)) (node (lf 62128917192781) (lf 123158187999296) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 7010528436916257636364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3959660571) (lf 3342697) (lf 3959660571) (lf 3959660571)) (node (lf 105015911211163) (lf 9371756720948718764056) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 7822284278442500816950) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 87970862989332) (lf 7852679219) (lf 7852679219)))))) (node (node (node (node (node (lf 90119) (lf 16577880243) (lf 6567779561946705330196) (lf 90119)) (node (lf 10671579275) (lf 3162479) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998078634) (lf 819738703387082776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368585) (lf 9150593966940080570422) (lf 14564368585) (lf 14564368585))) (node (node (lf 9739988966106397196292) (lf 8523849851) (lf 6494019616045590200356) (lf 9739988966106397196292)) (node (lf 1324087979878400006) (lf 286748) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1597507) (lf 927840484519739420) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 950357387842568212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43431850270731) (lf 3244301) (lf 882809985938522174) (lf 43431850270731)) (node (lf 97318390243469) (lf 1335420) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 7600869293167915466782) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 1071944681372106760) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3506497) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 810727101253779472) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 13422788680) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307900154029) (lf 8781415867995595816972) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1204363) (lf 112434676543674628493180980) (lf 1071938082557263892) (lf 1204363)) (node (lf 88521357582479) (lf 3424633) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510365) (lf 9150485864056349065240) (lf 4362510365) (lf 4362510365)) (node (lf 1007711) (lf 9150485886046581620800) (lf 1007711) (lf 1007711))) (node (node (lf 110511187435657) (lf 14020088513050675347548) (lf 882795692287361060) (lf 110511187435657)) (node (lf 11879620745) (lf 112163272884252) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 864793387331960860) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1004399484933111844) (lf 1892581) (lf 1892581))) (node (node (lf 927820697673220230) (lf 3522841) (lf 1071986461069115472) (lf 927820697673220230)) (node (lf 1369155863667154988) (lf 900827140072210486) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 100344827939109294114897932) (lf 100067101294636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196222757368004680) (lf 8560081958509419560968) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 954862087250813074) (lf 3539273) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730988573316399126) (lf 9150395787665754980368) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 7084369478396991160372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291535) (lf 1098955282677628940) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 9463472261) (lf 8523817079) (lf 801734202898137130) (lf 9463472261)) (node (lf 123705863905425) (lf 3473791) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823350956091) (lf 810734797835190300) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1116998269026631744) (lf 1728715) (lf 1728715))) (node (node (lf 13624270987) (lf 17114800321) (lf 8560081977201117233194) (lf 13624270987)) (node (lf 129204227498123) (lf 878304192522305566) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503843527) (lf 1080973869248479260) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 1044951123838697520) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605750796) (lf 3326245) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92484965266054652776169490) (lf 918841539252813888) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 7379535393577343860780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063176) (lf 8781713103371979554824) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671546503) (lf 3473749) (lf 10671546503) (lf 10671546503)) (node (lf 12282405017) (lf 954846689523630104) (lf 12282405017) (lf 12282405017)) (node (lf 974937) (lf 7822284277342989189172) (lf 974937) (lf 974937)) (node (lf 1974385) (lf 1062937482520002574) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2617434119) (lf 13872496543863466164312) (lf 104464342712382) (lf 2617434119)) (node (lf 1466531) (lf 89620398440472) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 12482723868) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 1004392886252634124) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136398098436) (lf 3219847) (lf 8781505959779352690736) (lf 81000834017453136398098436)) (node (lf 3288703013) (lf 13087703092) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527527676485861384) (lf 123153624596508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 6493893499862860808200) (lf 15906676901) (lf 15906676901))) (node (node (lf 792721505079378056) (lf 3277107) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8929043885775664726162) (lf 954875284275494988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434573) (lf 105565330604086) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 6272631652368769122316) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805780629) (lf 3539297) (lf 10805780629) (lf 10805780629)) (node (lf 2039961) (lf 123155503644696) (lf 2039961) (lf 2039961)) (node (lf 2023623) (lf 9150593965840568942644) (lf 2023623) (lf 2023623)) (node (lf 16175194349) (lf 9002803819577788989454) (lf 16175194349) (lf 16175194349))))) (node (node (node (node (lf 548875) (lf 68727597867123) (lf 9002749779680795328532) (lf 548875)) (node (lf 837756402512576650) (lf 3375473) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 7527109335172172431384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711950553) (lf 7527136375461634375738) (lf 16711950553) (lf 16711950553))) (node (node (lf 84122371432583) (lf 8523833459) (lf 7231916400593078714404) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 98959536447516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 1116991671687872540) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 116009483894820) (lf 15101305049) (lf 15101305049))) (node (node (lf 43432789794823) (lf 3293455) (lf 1071961172301447230) (lf 43432789794823)) (node (lf 792728653582860428) (lf 819754091852234787) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893197963) (lf 7822239229252087496734) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 7231862342004387381256) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 3195205) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154597) (lf 954842291477118992) (lf 16443154597) (lf 16443154597)) (node (lf 101553901350691461164236816) (lf 139651667968076) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 130307497500845) (lf 792710505600253964) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 7158066364012550996100) (lf 136905641205973) (lf 792723705108496420) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 3539321) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389140509) (lf 9150503878454858579992) (lf 8389140509) (lf 8389140509)) (node (lf 1007691) (lf 8265060184905422045248) (lf 1007691) (lf 1007691))) (node (node (lf 1138699) (lf 14093884496544365527102) (lf 1062939679261327396) (lf 1138699)) (node (lf 15637717129) (lf 123158389325852) (lf 15637717129) (lf 15637717129)) (node (lf 125908377182341) (lf 102262903357468) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131))) (node (node (lf 1187857) (lf 3522845) (lf 9003074085033454960744) (lf 1187857)) (node (lf 12953460909) (lf 107214598537270) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 112161729380396) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145191) (lf 8560090965708674318344) (lf 16175145191) (lf 16175145191))) (node (node (lf 1237015) (lf 3457357) (lf 1237015) (lf 1237015)) (node (lf 16577388723) (lf 7084387473004291375120) (lf 16577388723) (lf 16577388723)) (node (lf 134705007239381) (lf 8264961099116549947444) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192090831) (lf 9003083041655174840332) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 10000375941) (lf 8523800631) (lf 1044928582776586282) (lf 10000375941)) (node (lf 1008894837821472912) (lf 107214597963811) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576148511) (lf 1008893184392282140) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 1008916276016054344) (lf 1663131) (lf 1663131))) (node (node (lf 1155085) (lf 16712081633) (lf 855777393057972266) (lf 1155085)) (node (lf 1053936882281627786) (lf 954870333990141982) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1646665) (lf 1008918473160097820) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 104459175329854) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015053) (lf 3309863) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031319406406267060242) (lf 105564056027200) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644899552838074382) (lf 100067638165556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 7010402336126691033100) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (node (lf 16711688375) (lf 83571205439512) (lf 16711688375) (lf 16711688375)) (node (lf 581655) (lf 9371810779537410097204) (lf 581655) (lf 581655)) (node (lf 62129856913489) (lf 6493992582353198022670) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13355786375) (lf 1693419988264484952) (lf 1071964474192019524) (lf 13355786375)) (node (lf 10773348923200854310916) (lf 878301993096364056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1144019871287689374) (lf 13825064988) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832804045) (lf 116007872626700) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743109) (lf 3285391) (lf 9002893910262034235440) (lf 95117487743109)) (node (lf 7315267629) (lf 12885426211) (lf 7315267629) (lf 7315267629)) (node (lf 128106595131529) (lf 1144050653250650140) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 6493920521460625080328) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3422724115) (lf 3506487) (lf 3422724115) (lf 3422724115)) (node (lf 3557187621) (lf 1008919579315667022) (lf 3557187621) (lf 3557187621)) (node (lf 44535523123217) (lf 105565599039546) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722712141) (lf 738667310071709708) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 119307817394313) (lf 3260771) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341803) (lf 6715425574329711493144) (lf 4228341803) (lf 4228341803)) (node (lf 1777753) (lf 1116991671956865076) (lf 1777753) (lf 1777753)) (node (lf 16175194289) (lf 1044913185855504398) (lf 16175194289) (lf 16175194289))))) (node (node (node (node (lf 1138821) (lf 68727597867093) (lf 7010564470111323176980) (lf 1138821)) (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 8389140539) (lf 837753101896597528) (lf 8389140539) (lf 8389140539)) (node (lf 16711884953) (lf 9371810782835944980538) (lf 16711884953) (lf 16711884953))) (node (node (lf 13490004103) (lf 17114816747) (lf 9002803831672416895012) (lf 13490004103)) (node (lf 11208532105) (lf 100059182293020) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 864791188308672540) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 10738098256) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 3391763) (lf 1071964470836330564) (lf 113809185431691)) (node (lf 1062944631225090188) (lf 878307492533633076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 7527136360068471586846) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 747672310303211528) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 7527046280379342618640) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 139652204838996) (lf 679955) (lf 679955)) (node (lf 1080994218401956012) (lf 9002803818478277361676) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 2483101701) (lf 1117027414004498644) (lf 1044925284241702948) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 3391869) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8388976669) (lf 927825094444171288) (lf 8388976669) (lf 8388976669)) (node (lf 1827037) (lf 8265069192104676802624) (lf 1827037) (lf 1827037))) (node (node (lf 2885804043) (lf 17114816703) (lf 8781713118765142343716) (lf 2885804043)) (node (lf 1908873) (lf 139648916504604) (lf 1908873) (lf 1908873)) (node (lf 8412670170696942895236) (lf 927847081589604380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 950363986388828202) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854089) (lf 3473695) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030833297) (lf 918841538850160698) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062970472097464516) (lf 131952938975276) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175145189) (lf 882780299124572168) (lf 16175145189) (lf 16175145189))) (node (node (lf 3691192343) (lf 3457359) (lf 3691192343) (lf 3691192343)) (node (lf 12282290327) (lf 9150449830861283524624) (lf 12282290327) (lf 12282290327)) (node (lf 134704470204565) (lf 9371765743541136310324) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485263) (lf 9002677718788222386190) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 13221666949) (lf 16712130743) (lf 96767761317936) (lf 13221666949)) (node (lf 1008911880453030032) (lf 13087408144) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11732417495893935570974) (lf 11543085084) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510321749) (lf 1144037459111149664) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957921293) (lf 139654621692128) (lf 1044928579018293290) (lf 24740957921293)) (node (lf 26941055131685) (lf 11543085091) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 113258019799068) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 6272523563778688778248) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417976457) (lf 3244331) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213615283) (lf 918844288233209928) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532684431) (lf 113261777895476) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 9002677717688710758412) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573011789929414664) (lf 3391835) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581237) (lf 9150296712871999160344) (lf 1581237) (lf 1581237)) (node (lf 1827033) (lf 9371846808334429126708) (lf 1827033) (lf 1827033)) (node (lf 62129722695729) (lf 8560054940210190172174) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11208417415) (lf 2040055) (lf 130852622024784) (lf 11208417415)) (node (lf 11611185285) (lf 900827138058944536) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028272) (lf 16643981340) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 1004392886386851854) (lf 1040479) (lf 1040479))) (node (node (lf 774698310208405636) (lf 3350935) (lf 1098975073886928944) (lf 774698310208405636)) (node (lf 59926403915789) (lf 13423370312) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 100066161770526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 738678308946083848) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3277117) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 1080987068958376032) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 112163071557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 6494001588452941152268) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080612379) (lf 3211625) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276715) (lf 8855247886883911794712) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 9150422830154240180278) (lf 5973385241) (lf 5973385241)) (node (lf 16175145137) (lf 9003083042754686468110) (lf 16175145137) (lf 16175145137))))) (node (node (node (node (lf 1138823) (lf 68727329300565) (lf 882786896194338836) (lf 1138823)) (node (lf 10551960982613777367054) (lf 3309941) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3959791645) (lf 864774699660869656) (lf 3959791645) (lf 3959791645)) (node (lf 761931) (lf 1008908579434659898) (lf 761931) (lf 761931))) (node (node (lf 10268778629) (lf 1144052310303654074) (lf 9002812838871671652388) (lf 10268778629)) (node (lf 15637815463) (lf 107214866432028) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 1080963973643681820) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 129756533358700) (lf 942187) (lf 942187))) (node (node (lf 113810124955787) (lf 3375385) (lf 8781713136357328388164) (lf 113810124955787)) (node (lf 62126769446957) (lf 107214464319540) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344237589254090412032012) (lf 9371810767442782191646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500738633) (lf 8560054936911655288840) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578662) (lf 116557896908816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 16107143280) (lf 1728659) (lf 1728659)) (node (lf 69826572574827) (lf 8560172032700990390284) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 4630618117) (lf 1103514964915290292) (lf 882796797167697958) (lf 4630618117)) (node (lf 123705863954585) (lf 3359103) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658900736126092673052) (lf 9150666008041444212760) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1810587) (lf 954868682440998976) (lf 1810587) (lf 1810587))) (node (node (lf 11476770955) (lf 140204578824383) (lf 8781713119864653971494) (lf 11476770955)) (node (lf 10994736873683535806474) (lf 810734798842003486) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 98531217785703672605851654) (lf 1116998268757737500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 1062965521945559082) (lf 1990851) (lf 1990851))) (node (node (lf 44531361882121) (lf 3195173) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 102265521143866) (lf 1466419) (lf 1466419)) (node (lf 1062970472097415308) (lf 6862999537914772619308) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905372803273) (lf 1062924286098538504) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10268893319) (lf 3293521) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 10200776728) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 7600896326860307644468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317913796814) (lf 855771899660582926) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 1006706695) (lf 17114783927) (lf 1098975076840013872) (lf 1006706695)) (node (lf 417827) (lf 918841536031588368) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 954857684640038940) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 116007604191240) (lf 6241820749) (lf 6241820749))) (node (node (lf 80999653353768227677749252) (lf 1144050660901912768) (lf 7231925414389403238448) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 1080958476085649452) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874249) (lf 1117009263874179100) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 630578719991365640) (lf 15638241477) (lf 15638241477))) (node (node (lf 6493974569610265067656) (lf 3244337) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133602945163411) (lf 1080973874818842696) (lf 133602945163411) (lf 133602945163411)) (node (lf 1071978770998018190) (lf 136351522422836) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846282987) (lf 855771899526365196) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122774184073) (lf 3440993) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711590041) (lf 98966247473176) (lf 16711590041) (lf 16711590041)) (node (lf 1728711) (lf 927840487606960180) (lf 1728711) (lf 1728711)) (node (lf 13577312605488510795824) (lf 792711605111881742) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 13745036271623) (lf 2040041) (lf 1099008062188847212) (lf 13745036271623)) (node (lf 99517413499013) (lf 107212585271320) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953460897) (lf 837768490630152220) (lf 12953460897) (lf 12953460897)) (node (lf 2089183) (lf 122606285127700) (lf 2089183) (lf 2089183))) (node (node (lf 918828891447050372) (lf 3211529) (lf 8781713125362212110384) (lf 918828891447050372)) (node (lf 130304007577771) (lf 15033983072) (lf 130304007577771) (lf 130304007577771)) (node (lf 7181279307) (lf 6715425577628246376478) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 882793497022201864) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3326271) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 1144046259834699888) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 131954281152576) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824868412175078228012) (lf 7231889365801174908940) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080595987) (lf 3178861) (lf 2080595987) (lf 2080595987)) (node (lf 138001528610987) (lf 6863008534118911098904) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 8855301946572114755638) (lf 8120901705) (lf 8120901705)) (node (lf 16577896691) (lf 1044923084413141012) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 155655) (lf 16846315699) (lf 7010501419716539875348) (lf 155655)) (node (lf 12550660251) (lf 3211631) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078618) (lf 9371765728147973521432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885013) (lf 1008906380411404342) (lf 16711885013) (lf 16711885013))) (node (node (lf 9740205138888510980100) (lf 8389615731) (lf 765702101975515172) (lf 9740205138888510980100)) (node (lf 1324114369164140578) (lf 1335324) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 565315) (lf 954862082686615580) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 116008409497620) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43431850270727) (lf 3260685) (lf 8560172060188781084734) (lf 43431850270727)) (node (lf 130304007577765) (lf 1015875) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 8855247890182446678046) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1098966279136378888) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 819734300642738192) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 116561923440716) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823949) (lf 9002776796880513089548) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1335435) (lf 136905641320661) (lf 1098959680724140052) (lf 1335435)) (node (lf 105014166282391) (lf 3449251) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389140533) (lf 900803496679899160) (lf 8389140533) (lf 8389140533)) (node (lf 680011) (lf 900825486912454720) (lf 680011) (lf 680011))) (node (node (lf 13490069641) (lf 2089087) (lf 8560172045895129923620) (lf 13490069641)) (node (lf 15637815461) (lf 116559171977244) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 954865381221548060) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 950357388916310052) (lf 1925349) (lf 1925349))) (node (node (lf 927828394321764490) (lf 3375389) (lf 1099008059235991632) (lf 927828394321764490)) (node (lf 1369155862660481040) (lf 918841538581725238) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 130305886871749) (lf 102266124582956) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196226605860044872) (lf 8707655911099364409352) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7822230218758660702340) (lf 3375437) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819292339) (lf 810727106085814288) (lf 12819292339) (lf 12819292339)) (node (lf 102762974726248130400632852) (lf 7379517383576880857140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541573222) (lf 8707908114877520871436) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 10000343173) (lf 8121147447) (lf 855777398426681386) (lf 10000343173)) (node (lf 123708011454617) (lf 3506559) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356211743) (lf 864777994168942620) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 9372062987713613070400) (lf 2056403) (lf 2056403))) (node (node (lf 11476885643) (lf 17114734817) (lf 8707655929791062081578) (lf 11476885643)) (node (lf 129205167022219) (lf 878307491057238046) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165191) (lf 1117002666804314140) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 1062965522348212272) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457605750792) (lf 3162407) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319406406334308386) (lf 954870336271843392) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100948774286038799349235726) (lf 7822257251347178405932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 720654015100207116) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 3490133) (lf 12282224791) (lf 12282224791)) (node (lf 16711606453) (lf 1008889885857382424) (lf 16711606453) (lf 16711606453)) (node (lf 729111) (lf 8265006135112823734324) (lf 729111) (lf 729111)) (node (lf 62129856946281) (lf 1071944681774759950) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4765048839) (lf 1693419988264583272) (lf 107762877595716) (lf 4765048839)) (node (lf 1351717) (lf 107212584484888) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 12885426204) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369885) (lf 950352989259120652) (lf 8389369885) (lf 8389369885))) (node (node (lf 95117487743115) (lf 3227907) (lf 882802289357127728) (lf 95117487743115)) (node (lf 26941055082509) (lf 13087719478) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1117024657037197340) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 7010402333927667777544) (lf 16443547845) (lf 16443547845))) (node (node (lf 792721505079361672) (lf 3309875) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8929061900174174208146) (lf 1080976073842098252) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 131953610063926) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224444023324234301610) (lf 6493992581253686394892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876937) (lf 3162467) (lf 10268876937) (lf 10268876937)) (node (lf 1116998272919437464) (lf 136349643374616) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1630359) (lf 1008905280899776564) (lf 1630359) (lf 1630359)) (node (lf 132507192107185) (lf 801718804366639118) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 548883) (lf 66528306159701) (lf 792714903646765076) (lf 548883)) (node (lf 1946378253) (lf 3408241) (lf 1946378253) (lf 1946378253)) (node (lf 4362559541) (lf 7600896311467144855576) (lf 4362559541) (lf 4362559541)) (node (lf 15101272217) (lf 7822284280641524072506) (lf 15101272217) (lf 15101272217))) (node (node (lf 9731907719) (lf 8523833451) (lf 792723699739787300) (lf 9731907719)) (node (lf 1035927981061849222) (lf 98966985670684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 98964368424988) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 122606553661476) (lf 15101304993) (lf 15101304993))) (node (node (lf 9961593089371192508422) (lf 3375377) (lf 8707908142365311565886) (lf 9961593089371192508422)) (node (lf 1062946280693907620) (lf 819754099167117364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 9150404802561591132190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 738665111048454152) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371454885892) (lf 3227973) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443154581) (lf 1143993478645252112) (lf 16443154581) (lf 16443154581)) (node (lf 1728595) (lf 13825441870) (lf 1728595) (lf 1728595)) (node (lf 1080994218402152652) (lf 8560081960708442816524) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 1089541) (lf 136905641205941) (lf 801730904363253796) (lf 1089541)) (node (lf 8191075032088930599054) (lf 3187075) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3557138461) (lf 918817895189413912) (lf 3557138461) (lf 3557138461)) (node (lf 614427) (lf 9150503900445091135552) (lf 614427) (lf 614427))) (node (node (lf 1006739467) (lf 14093884494345342271550) (lf 1071946878650286116) (lf 1006739467)) (node (lf 1450121) (lf 131954482479132) (lf 1450121) (lf 1450121)) (node (lf 8412670172896167502018) (lf 1144016568389681180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 950352991003951142) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3359007) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 1144021519950659638) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 113261241024556) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 7231979435594699227144) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1677910035) (lf 3359055) (lf 1677910035) (lf 1677910035)) (node (lf 12819292327) (lf 837748703850086416) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771141) (lf 8855256909476329340980) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735783) (lf 720657313769357326) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 11074117765) (lf 16712130803) (lf 1062942981286101034) (lf 11074117765)) (node (lf 1008911880453079192) (lf 878285499884830736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823216705591) (lf 1116979577059786780) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 1117009264142909524) (lf 2056347) (lf 2056347))) (node (node (lf 24740957888523) (lf 16712081601) (lf 8707718980185845383210) (lf 24740957888523)) (node (lf 8633913990596238000266) (lf 1080971123556745246) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 112158508154908) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 116011228069950) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520417992841) (lf 3326247) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619602099) (lf 107215269625920) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 102266661453876) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960491) (lf 639588118269378572) (lf 7449960491) (lf 7449960491))) (node (node (lf 1261021641035644936) (lf 3424599) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499289) (lf 1143997876691763224) (lf 1499289) (lf 1499289)) (node (lf 974871) (lf 7527172400960118521908) (lf 974871) (lf 974871)) (node (lf 62129856913457) (lf 738668409583337486) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 10134610055) (lf 1693419988130267224) (lf 1098986071956291652) (lf 10134610055)) (node (lf 10773348927598900822020) (lf 878304192119652376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1144019871287656606) (lf 14227767324) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123160135106764) (lf 1062965519932293132) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 112709673787525) (lf 3293443) (lf 1044931877553176624) (lf 112709673787525)) (node (lf 59926672416781) (lf 12886237248) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 139646433460252) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 666607517010395144) (lf 1892455) (lf 1892455))) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187605) (lf 1080980471888609364) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192783) (lf 116560715481146) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792478797) (lf 8560027917512914272268) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14563942553) (lf 3309923) (lf 14563942553) (lf 14563942553)) (node (lf 3959840811) (lf 7084360455804573614104) (lf 3959840811) (lf 3959840811)) (node (lf 6510288981) (lf 1144013269855338548) (lf 6510288981) (lf 6510288981)) (node (lf 16175177961) (lf 1062927584633421838) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 1204357) (lf 68727597867061) (lf 801722102901522452) (lf 1204357)) (node (lf 10551960965571011592206) (lf 3506545) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959857197) (lf 7527136356769936703512) (lf 3959857197) (lf 3959857197)) (node (lf 9150593986187708924056) (lf 7822320309438543102010) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 84122371432581) (lf 17114816699) (lf 7010564478907416199204) (lf 84122371432581)) (node (lf 15637733541) (lf 100066497314844) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 900819985864507420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 14161281104) (lf 876645) (lf 876645))) (node (node (lf 87420906365063) (lf 3178773) (lf 1098986069003206724) (lf 87420906365063)) (node (lf 1062946280693858444) (lf 954870335466537012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162629) (lf 7822284265248361283614) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500755017) (lf 6494019600652427411464) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 98965710602256) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 131956428636256) (lf 1745107) (lf 1745107)) (node (lf 1067481769849749676) (lf 855760900383555596) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630585349) (lf 1117027414004498612) (lf 1062939682751217700) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 3416479) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11658630516849915559964) (lf 8265096191712208519192) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1810643) (lf 9150512907644345892928) (lf 1810643) (lf 1810643))) (node (node (lf 2885902347) (lf 17114783983) (lf 9003074047650059616292) (lf 2885902347)) (node (lf 1044931881714614408) (lf 139651063988252) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 954868679756480540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 950367284923760682) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898505) (lf 3490079) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 954870335869190202) (lf 12953460881) (lf 12953460881)) (node (lf 990904631520952460) (lf 136350985551916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835899593) (lf 8560172030501967134728) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3691241495) (lf 3490127) (lf 3691241495) (lf 3691241495)) (node (lf 16577388711) (lf 864770301614358544) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 7084387492795500675124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452495) (lf 738678309348737038) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 13221798021) (lf 17114783987) (lf 1044931881311469616) (lf 13221798021)) (node (lf 303139) (lf 878301992559493136) (lf 303139) (lf 303139)) (node (lf 11732696719620923932726) (lf 837764092583575580) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510321741) (lf 116009886015530) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143965709) (lf 139654621692096) (lf 1062942977796210730) (lf 42333143965709)) (node (lf 3288703019) (lf 11543273516) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874309) (lf 1144027563506122780) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 6493884492663606050824) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 3326251) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602810945683) (lf 927851487487967304) (lf 133602810945683) (lf 133602810945683)) (node (lf 1071978770998051014) (lf 116560312827956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846266603) (lf 738678309214519308) (lf 16846266603) (lf 16846266603))) (node (node (lf 1261056275853262856) (lf 3318163) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953493657) (lf 711652312329994264) (lf 12953493657) (lf 12953493657)) (node (lf 1777863) (lf 9150503893848021368884) (lf 1777863) (lf 1777863)) (node (lf 62129722499121) (lf 8707628892800135020558) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13356032135) (lf 16712114409) (lf 134151156957264) (lf 13356032135)) (node (lf 15369347237) (lf 918841536568459288) (lf 15369347237) (lf 15369347237)) (node (lf 1581247) (lf 1015836) (lf 1581247) (lf 1581247)) (node (lf 778271) (lf 950352989393338382) (lf 778271) (lf 778271))) (node (node (lf 918813498284261508) (lf 3514795) (lf 8707908134668730171440) (lf 918813498284261508)) (node (lf 7315234829) (lf 13691805772) (lf 7315234829) (lf 7315234829)) (node (lf 1044953874296258696) (lf 102265185058846) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047274535) (lf 765699906710355976) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3162431) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 123158389555296) (lf 3557072917) (lf 3557072917)) (node (lf 62127843418185) (lf 113262583201856) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792233005) (lf 747674509326467084) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1946378259) (lf 3228009) (lf 1946378259) (lf 1946378259)) (node (lf 105015911276699) (lf 9150395792063801491480) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 837769594571014198) (lf 6510288969) (lf 6510288969)) (node (lf 1085498367919587504) (lf 738678309751390228) (lf 1085498367919587504) (lf 1085498367919587504))))) (node (node (node (node (lf 1204359) (lf 68727329169461) (lf 8781532965983954173972) (lf 1204359)) (node (lf 88521357615255) (lf 3252619) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389091373) (lf 9371810764144247308312) (lf 8389091373) (lf 8389091373)) (node (lf 1007709) (lf 7600959383852160712768) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370117) (lf 8389615733) (lf 855774094523088932) (lf 110511187370117)) (node (lf 1368201) (lf 105564055535644) (lf 1368201) (lf 1368201)) (node (lf 125907840344261) (lf 1116992771199516700) (lf 125907840344261) (lf 125907840344261)) (node (lf 876611) (lf 129757338665068) (lf 876611) (lf 876611))) (node (node (lf 113810124955783) (lf 3408153) (lf 1062977062656868432) (lf 113810124955783)) (node (lf 62125695672337) (lf 1144021519816441908) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344827885064449117683724) (lf 9150593953745941037086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642313) (lf 8707628889501600137224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136283269) (lf 3424585) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 9664692240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 16644014200) (lf 1744981) (lf 1744981)) (node (lf 62129856897103) (lf 1044912086343876620) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 2483200005) (lf 1117027413064843444) (lf 91270203179046) (lf 2483200005)) (node (lf 106113677910161) (lf 3383707) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564735) (lf 1080947481775046680) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 9371900858127027437632) (lf 1827019) (lf 1827019))) (node (node (lf 13624254603) (lf 9408965512754617893054) (lf 7010555475006696325162) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 878300893987373086) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893181639) (lf 105561438289948) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 1071972721200316458) (lf 1990819) (lf 1990819))) (node (node (lf 44533509398541) (lf 3227941) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284441139) (lf 107214866972730) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 7379508371979579588652) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 1071931485487497224) (lf 16712081641) (lf 16712081641))) (node (node (lf 12282175639) (lf 3375445) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 810731499300290584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 9150422829054728552500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374734) (lf 882793497424855054) (lf 1144046262788374734) (lf 1144046262788374734)))) (node (node (node (lf 2617319431) (lf 16577781943) (lf 855781796473192498) (lf 2617319431)) (node (lf 1351843) (lf 1080971122617221136) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 1008900880973791260) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 122604673957896) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017446539126980612) (lf 136355549806784) (lf 801737496064311344) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 12080021539) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 116556554731548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 720654014831771656) (lf 15638241445) (lf 15638241445))) (node (node (lf 720655664502898824) (lf 3162419) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 109964250021960) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 12080611380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 87970326118412) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520954929289) (lf 3473761) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581209) (lf 100065759117336) (lf 1581209) (lf 1581209)) (node (lf 2023635) (lf 9371873829932193398836) (lf 2023635) (lf 2023635)) (node (lf 13577312605488242360368) (lf 8560081961807954444302) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 40133852209159) (lf 2040025) (lf 1099009161700474990) (lf 40133852209159)) (node (lf 125906229502117) (lf 1144021517937393688) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581233) (lf 864790088797028380) (lf 1581233) (lf 1581233)) (node (lf 1826975) (lf 950349691261059092) (lf 1826975) (lf 1826975))) (node (node (lf 918828891648401540) (lf 3293449) (lf 9003074054247129382960) (lf 918828891648401540)) (node (lf 95119232770189) (lf 16107724912) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 7084360459103108497438) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 87970057682952) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496403) (lf 3350935) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170917) (lf 139648916504700) (lf 12148170917) (lf 12148170917)) (node (lf 62127843418129) (lf 136352327729216) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623227781164) (lf 765688907835981836) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2080595979) (lf 3195245) (lf 2080595979) (lf 2080595979)) (node (lf 102816351084699) (lf 8264961083723387158552) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 864791192335286326) (lf 5973286937) (lf 5973286937)) (node (lf 16846332147) (lf 1071944682177413140) (lf 16846332147) (lf 16846332147)))))))
set_option maxRecDepth 524288 in
private def p37825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cf41b783710d8e1f547778f4106820d3400484870d3e0a2479a894722d6238c28889fd0ef50d0634e8341050e251c471895913fa0c942138778869b0a8c79182ab1e763cf43ea86c71dba0a4c78a86f71cba397c8ef8287128e252447188e512b247844b089e9064a0c9c1e7834d0d4611cc09881690e923cc477481a71e7e0ec41d9919ca3bf0a4c78a8395072e477c79851e192b227cc8f0519fa3da47241558f3b05263c5437b89f71e563c6c8cf82d90682254c4728949051200248f78f3d0d8e47aa8f7c2931e2a0aac79d86f723da3c6c16c895311ca252414480090002255447489eb12a2238c4fb8f2b233e0d0413a827706d60dbc1b88eef1e8247bc79a85b5107e0f940d551ef93160dac36586a30e8e1d3c79f87e523de126c2cf8eff03ca06aa8f7c5110f1d47b64fb8f2b23da014c1b78eeea3db27dc795836b04be0a0437483711e812e564ae8287129723a44a54adb84be0a043758f350dca3cf41518f231dba14e428c8adb172947ae8f1874d12ae27c635188f513e14726169836b05463c8c12f91c905021b941768f3c85df0b4c1518f2304be005405e82811dba1b941778f3ca3d31dec8f3c5110a3245ac79a51df88ee21e48ef51e583ca3bfa8cec5b10b6a17ac2798c59891e01cc2aa8709099527de1b5825f13ee3bbc029919d05021aa489a817506d631628f1c74d0575472e1d38f30a33b27dc777817500a60dac1518f2304be0b4c8ce8f1b23960a4c155919f1e2a3cec1ca82d90dee44d44a8895312aa1ac435b86bd0ff2200444c88e311ca23a47a0895913e625244f586c90512002402d86a3005a1d3c1058f3f081247748f0c3250e4211c443191df9dfe07941f351dd8f8a476e45d87baa3b31e3c8ebc7570eb219428eac86311ad0b6616982a305b23c8a8e7c7550f75472e8ce89f71dde05d41b5825f06c20e548cfcf1b05a60a8c8e58f22a33b27dc777817500a60dac12f919d18b20d828cec3011e7a0b4c0ba805305463c8c12f83f505823cc4239919d0d7a00b402d829305563c5479d86f70faa0a241928947145e25628cec17500a60dac12f913518b30f3c0d049f786d60a8c791919d1e363164169830105fe09dc79e8edd04220dec7a082930556200478a8f3b0dee1b1c3ea919f07ea3cc4239832512ba23a44fb872110c620da8cfc80105463c8c12f8363074e0f247988473194931668cf836b04be0a0400a801718b20d9c35b82ce98b3097c1b582812392013c76e82a31e460fd4798821106f611cc7a091d5079231628e4c04f1dba0a8c1758f22a33b47241ca91cf06d646748eac25f0dd22004140801706c9473e13b91cea3a73d048e8c801106d473e1b5837b1e8220048e6c879106d47261518f2323920b4c8e5c29305563c5479d86f7050e2524472895305b30b6415d8edd0e9a0c2c79e51c986d60a8c791825f05260aac78a8f3b0dee0a1c4a488e512a60b6476e804f05021b9479e874d05b60aea16cc0b105b20ae28e3c9491462254a8e2cf3d1e36470e3ad82cca38305b41a251bf91da25928dec21101620b8421b82b9236625c28ddc48d00ae1bac25951b9891a015c37584b4a36f251c14351b58c0e16f2478c8f1123546ce5178950a3631d6c3c951af929228c44b0453d82b23bfa29cc53d0c7214e28d6c5090a7546ae30984f69213275c484498f943e263a8d4c80106cd469e50091a5943e24fa8d1c6d1007e09c28d0c76501920b3a8cfc6e9233b0dec7a04adb81862b6c14086a70599466e47489eb0d45466606191978ec20b325cacedd06323ba40b0813117291e6633486030d251e563ca86a70f31465612d80630511464e51f892e82531bfc6544127824e007409451919e1e0ddc777518f9c96205c6e7518d8aee1c7c88f4ba5974a2fdc0418dd0a0170de41bd900aa317017c37b82889e73121c021849b092e3ce426b85a11ddd3ce67a084d71e7146260648650a30f030c3ad82d0a30b1c2c3aa87c2a30711d45128a271305460616b83ef1a4d45fe2e681d4934328544d0517d8cf2182c3494d079a02342438f8d06a2f719e42cb86030bd5457633c915ca2b319ec8ac508184b2095c12d908089d702f417d80f489cf13ac27385eaa2f31d843de51778ec60b328bac5eb0ca2200c361889510c145ce205917191362264361516f9a9208dc8b6c205005913e637b828a89e713e42eb84f2a2d712342da86e7096d45a63af875d0ca11ca651b89c08e4f1ca434a8726a2cf081406551658cc216948b1c21322c3270c513892a936f13ec28e455f8a1a157a47bc8f7136d456e30584bf22ae456c27b850b0dfe1d043dd45c98b9e1724455515f8cf612fc8aec5050ab1456e33c9159897e15728abc4bf0cf215628aac5050a691f063b082d08f7f1f0435787bea2a724bc51f891ca2a322ac8a7c93713c6291a202c7650ca1100e202864f080535260e08203046d32a636d874498bf3524654841118bd352620984291a91453633b81f50c31452e1038230a2930cfc1cf51478c0221a230cc447228117062c885c10c32169a8a2c6710bde195434351438462080c0d05141836e086289fc6570afa147289ecf3f1e7a1f2c791513b8bf61a0a05fc0bb017e194289cc6bb0d4e014c140513784b60fb415d513582ea0d92899c25704d944c6898803b006a3b6a898cf6b00623c32897c04d01ed) (ReplayFast.packedGroup 6 0x1c1b68f0e91c724ec0038f0f00761a763669132872f01548b5434786d609840038f0f23220db41bc8f2b1e820ea44009134800f0a4c0034345857a003435142ef8eaa1e4216cc20b041200b2003d1f505de001c1bf8d2323ea0d1478d8f1505460aac79d86f7072e472c47189fd13e6001c1bf8f2304ee0b641858f3d0faa1b1c3bc87211146218c8e942d985463c8c1a38eff08e63cc48fa83451e363c541558f3b0dee0e5c8e588e312b227ac12d8edd01620af44a988e51292281c144919500b63ba411482d91e7e1f3c19387a9025a14fc0914347a3ea0d1478d8f1505460aac79d86f7072e472c47189591e460c943e787d51e7e3cf41a382ab1e760a8c79191f5068a3c6c78a86f7072e472c4718959064a1f3c79f87d51e7a1d5437287c50f210e5e003837f23ea0bbc69183451e361d3c79f874d1e7a0d1e18582d99dba09d4003837f068a0a8c78d825b05de3c8c16c8f3107da11cc8de8d511dde0f7c0ba81a085b3001c1bf8397074e257a003cf2b068e09cc13b83451e36096c78a82ab1e761bdc79582d912a623944a48289000e2554474896305de0fbc1a587f923990d1e16c895511d2258c8fa82ef1a462b741f4834685b33c541558f3b0dee0d1478d91f505de0b6434e83e915b91a7612d82bb05721a74002800b051246bc1a551cb84b6251c4a88289000a0af289cca3f14410b661a28f1b04b60fbc16c49eba3c244e41398025068a3c6c12d825f13d60b641f483ed23960d824f5d1e11e2a0aac79d86f7068a0a8c177913904e62b8c0128f1b04b6097c4a9895511ca23a44a489eb050e46541ca8ee906c20d9405c80c10d621adc3fc889910020c4c2048f410d921a8c3a78f3f0fca47746ad51e19e2a0aac79d86f7227209cc13b80ad00520d1478d825b23ea0bbc12f8f2b07de353c15c820b22e6254c4aa86b111ca23a44a489630512001c1a591cd8ff647347a051399e2a44e437b82ab1e7546064518f3ca27302b41a28f1b04b647d456e83e90572254c472894905de348c78a91951dd202e41c58eef1dba47d489c48e191c2004289cc21118a92b768fa82ef1a460d1478d82a31e460dfc8c08f2a95b7082420346998dfe1fa48ed434584be0d141f486990ec20b4456d82ff0d321d848f080c3072d2b6e34c876123c20d141f491f504be0b3c00a80bd15b51a661498f1504b20aac79d91f505463c8c79f87cf0d3209cc1c6837f1e823cac36487fb23c21d6c79e87f711462b7489c51e1868a09cc1f4825f059525864008f40868b0d14795837f23c21a6634c830112c147861a28f2b06fe47848f451f78dca1e428f4c69905fe0e5a8f0c37f05de0a8c791825f01861f041fa89ed9e62259623988ed9aa2120477f434591da0d1c34c830112c20bfc1a2839692c30a8c79182ab1e763cf43ea82ef0fee356a1cbcedd05de0a8c7918ee902c204c45cb434585263c541a283971e620e544afc477117611bc1148efe8d3347d41778d22868f0a4c78a825905de0e341c58f411dde1fec0b6834a868b23b41558f3b05263c5437b825923ea0bbc1518f2304be0d1c8e083450d321a743fd8eef000e3d04029839105161ba4140894706020bfc4718f3d1dba27f43ea91e891db0aac79d82931e2a1bdc12c896111ca25244768f31072e0a1a476c2931e2a0aac79d86f712c223944a4825911da0e5414348ed85263c541558f3b0dee2584472894912be238c4ac833d04b247d417782a31e46097c72e828900b6018c77480c311da3d041c68d4f15ca348c1fd8275060200b479e87d50d8e4784193817b025a08b409048ed85263c544b088e5129209641558f3b0dee0a240318ee9018600244b288ed13da257c47189fd12e225648fa82ef05463c8c12f86c90ff61a8c3a382cd06020bfc79e8edd11461f5421d877f01ae0c9a8fac2d305463c8c12f82eb05ae0bb476e8f1b23e73cf405e91c2a3e31bc43e78720a3df286451889f4a3db167c2d08f3523d712348f3c531096d477e24386d30b42126a8e4c52d0a4e1942492ca2f12bd23e647c8924a33f22ec235519d8c9614ea50ec825031e23c450e4b95904a14445ca51398e921bc43bc86a313fa28bc4f34b958b3e168425b8f349407123425b43b380ee17aa1a6ca0914350d0e28880f6868328c44ad42ef87660d341a083e906d6097c17786e90502005c02991a91dde0dbc79542ef87660d341a0825f1e820d0c7958a0306f63c6c1778eee86870aac79d86c905263c5437b83b3069a0d041b5825f06860cfc1ba8eef00a60a0437286eb1e7a3cd424382ef1e361d3414389f78d46252451889e885df0dac89c8053069a0d041f4825f059e02f41778ada87670d341a0825f07663c6c4fb8f2b14070fa41b583ed1e620e9c1b18361100205d47a0837b1ddd27de1d98f1b069a0fbc1a048f58aaa17aa1d9c27505a60d341a082a31e460c0417f8f3d1dba106c1d98f2b06de0dc419f8eef1e820a4c15591e71e2a3cec37b82870d8e1f544a7877f0d3f23d450143b3869a0d0420783e906d60a8c791825f0d3e05d4777837b1e82200414982ab06c63c5479d839507651a7e1a68341081e0fa41b582a31e46097c1b0839505260aac78a8f3b07671bdc3ea8b9506490ec65178946869b09641498f14868327dc795836b05463c8c14982ab1e2a3cec37b91c923da09d48cf830105fe)) (q (ReplayFast.packedGroup 6 0x25045048919127e287c482893d146227d449d8a2f13ce044413282b105320f0c79d8f1506d21bdc00b802b02d2063c2cf85a11e6a00243538747096e12d428884cd01c61c94006880f0d4500262d08f350b3e1bdc10880071e1e095c36a803f04e224fc50f8905127a28c44fa877f01c6144425b84b10d4a1b8c2668f3d0e4a1c8c451880f0f8a0022134c0071e1e095c1c18f410daa0dac1c08eef007e09c449f8a1f120a280408882650d521ac435b86bd0ff2201c15882991e763c5413484f91e7a1e3c3c8851105fa0c24273477f815a02c456e44f9800e3c3c12b86d5007e09c449f8a1f140209a437b89411412286c49e8a3113ea397472f88a3104a167c2d08f350efe002476e8051096e1444297877d017e1d3478d843d85f60b3a004c0071e1e095c01f8271127e287c50089651e7e1bdc4b98905127628bc4f38947042210ec21e84f900120014351876d01c513e60038f0f04ae13e422091db1e611dfe391877f099a144425749658f8e474a134c0071e1e1b543e287ed0fe609a2485c4c3005923a63fc86b70d52001c78782570daa00fc13889411412286c49f8a1f120a208441188a30b423cf479a87f30f1e1e44288853105fa139e76e8f1b04220d1605880e284d33cfc79e88a323a507a624385a1093105de12b82d5016a0ae44aa8a1f127e09c2088cf2302ee04441f483a904ca001c78781e904d20a3c150870b1e763cfc36687cf068a3c6c1fa8f3105ca23a21a2c265000e3c3c12b82d50e9e0aec4aa8a1f127e09ac136836b007e44d4777426987d20ea413280071e1e004c00e801f00e20d94774836b07063d04134893b127a24fc5178a31143e25444ad8973068a3c6c1a3c0b511010d160038f0f05ca0fd4798847312ca0c8c79e812d02623b7418180f483d30fa41d482651cba397c358835f100a20041aa828f1e82004c03b807500e217ac77481e91e360fd41a389ec83d3001c78786d504ae0b5405a82b912aa287c49f826b06fa3bbc0f481a0822305dc1d48f2304ca001c787825709ce281c8b582d11e3644dc35887f910020a3c7a0801f00b601c415086d506c23ba479d836b07aa02d4135893b145e254448589e7057a22041a2874d07da3cfc79e8f310fca11a43de82150a7e044289bc4e704ca0ea450382d11e3645ac1b18369003e0a3c13482a107aa1bbc385893b1e763cfc51787cf0e9e281447487a71e62229c2354a0784ca1abc35b828f003e0da21a2c74f0de20d124f5c74f226d23a61348473127a0d0419244e78752099400e8025051e1ac41b441779e4605dc517893b04d3001c787825705ca23b47a0838304d23cf4368826b04da4644017804302ea281c79a426984ca20044748383000e3c3c12b8e5d1cbe1b844f5826904da464436b86cd226a3cd479d83ad091a01542da84e7096927ae37080071e1e00bc021803f00763cd47778edd091a16d48f348ed84ae1b541bc826a82ef3c547918265000e3c3c12b88ed02ee0dac1c083831dde3d0417289eb227a3c6c8de83ed1e62460479f86fb0e9e472a8c0c477233d44f60038f0f04ae3c8c172803f04d224fc50f8a010daa47743b0875b230244f28eec0071e1e095c79182e5007e09a449f8a1f120a477476e8211172a3ba406182d0a3bb02f4168513d9e7a3cfc89e91d38e921de25cac0af026203724f5c0071e1e095c79182e51dde00fc134893f143e25cc49e8a3112b63d044a88f1507d225948de8f3d1e361d6c5ca86d9056d23b64bb8951128e09940038f0f04ae0e544f583a7050a1bbc34a869b0df63cc4000800500c63cfc77488ed04da0af449e8f1b14621d84061895b05a20fa4239832508ae1f1445387ba91db001c1728f0e82ef3c547918265000e3c3c0bb836106ca20047a082e5000e3c3c1f48257237a3c6c1fa8f3108e60de447651bd92a2251c15d82b90d3600141444b9587d20fd47988473064a10dc3e282110f220c0c76e496587d2001c787825723c63c6c1fa8f3108e6228c21c417792a23c8c13280071e1e095c0128017005605a40bc81751dde00fc0bb896506c61aa435b87f9100e20047a086d506fa09bc49f8941143e28245008919143645ac8de82cf000e3c3c1be86d523a63cf44518b950ef9474e0038f0f06fa00fc72e8e5f06063b74108818f0b3e168479a91cda39212da8dec0071e1e00fc12b837d0daa09bc4a08a09143624644a88f1b05760af40588edd1a460c3c8f688250842063a8b5c0071e1e0b4c16a82cf1e3525960038f0f05ca0fa40038f0f04ae0aec78d83f51e6246444b24177800e3c3c0ba8eef007e005c0128951128e3c5479182570d2e1a6c144800500c63ba40bb83e911023c6c1fa8f3123220b94239826f127a24fc5188a1f12b625cc1928323086e10e409682111dba1dac07a83031e79220612b82d5057105de00381751dde05dc012826506c61aa4358880510023d048b58f3d11020ada8b5c7470e9a2b761688f1a9103001c787837d0e8e397472f82d11e361d3c79f87e30f7a15542f588810e8a139c3028f350b42355a4fec7c50f1d27ae0038f0f04ae0e541d482871e2923a61c183ab02ee0d92471c93b000e3c3c01d88e31e7623a479589eb13fa44ca503c5b5035127f61b580071e1e1b1436a8f41100221ec41b49eb800e3c3c4afc25704d123a649d80071e1e00ec12b826911cb) (q (ReplayFast.packedGroup 6 0xa3400482d305fa0c2478d8edd09f228bc4714009851a002408880071e1e397472f87571e6a0d0c78d82dd1cbe39740888009051a1d5c79a83431e3606341d48f15074e3cc41ca80071e1e095c27c8a2f127614f40038f0f00763b7429884e686871b8c1ff84010eb647241a14757831a0ea478a83a71e620e540038f0f04ae1b5c02187571e360b743be893b145e13e64a3895109f11df600391331e1d1d5e0c6828d00120d3c0888e5d1cbe0ffc200875723023b7413484e68eaf348c69484271a710a360038f0f04ae06341ca8f3d05e627ac49d8a2f07523c544a38009069e0d643ab8edd0076250c4eb8993127e287c4828a010da223a489b8a1b1e6a14e428c8d751aa6038c21380050efa1a6c1464a1b80aa06a2474c0071e1e00ec79e86d10b3e23a479a85b51e820de44518d5e93d7001c787818d00120d641a789eb00761d5c76e49eb800e3c3c17989618da244ca474c4870a32126a3abc04d23ca0682273c04d09cd06360038f0f0eae3cf417980071e1e23a476e803b0eae3cf40c687e71e821b5400483e904ca095c4b088a304e224fc4a08a1f141225cc50d843b042244dc777859f070244d43fc882491d31d5c79e80071e1e06343f38f410daa00241f4811104ae27ac17d8f1b12c223a43ab8f3d022227ac17d8f1b0e9a06343f38f4112c2001c78786d500120fa412b8003057e255450f893f04d527ae3ab8f3d031a1f9c7a080071e1e27ac01f8eef070225844518d429e73194405f8f3893d706344b089ea9e7314a407e49eb800e3c3c0c687e71e821b54088825704e2250c4eb899313d63c6c05e8eff02b213ac07d82b100a2013479c49eb927628bc4a887571e7a001c787800907d2095c8f148e98e9a23a4138491ba36624ea3abc0071e1e06343f38f410daa00241f4811104ae1d5c48d820b07fe081c78d896105ba27ac138893b145e254415c80b1016a3b747748309029a03d4009812093d7001c787802f008600ec79a8edd0a620c2407e47e784ca0e0c40083648eaf063400483e9022209940038f0f04ae1d5c403840107f20d9478d8f3106d60e041c182dd1dde3d0401f86d504e224ec4a18a2f13ae25444c989eb1e7e1f9c8b583091dba44f415c516b800e3c3c7a086d50f221e5437186d91e73144479a8f391e75246e0c6811104ca001c7878e5d1cbe246c28891c904d23cd476e86d7008644f48c0916b2302001c78780430dae121c0c6825712c244dc138859f1286126c8c8c9d71325460600382f11e1d45ae0038f0f04ae038c4828a1f127e2584138513d815a02c478d82fd238544de1088eef1dfe0e040f281a4923700241f48111000e3c3c12b913705a60bf41848f1b1dba02c448d82b892c309940038f0f06d60de44b083649237001c787803b12aa287c49f891aa26f04443f9879493db0ec449d491b822214f629e913c91d324ec5178951057514f6003869d1e1d139e29e80fe86871fcc3c9418d804a06341698265000e3c3c16e82f3238909a629585330ca1063600381751dde00241af835302f205a40158017004a0fa408882652322063479e834304d23d0437080071e1e00fc12b8837107a21ec2cf8f3b031e1b3448d827113ae250a134c0071e1e00fc12b86d504e224fc4a08a1f141225cc48c818f031610dc2cf85a104d207342388f350eae0f9c37184b50d861844158843d898213da1a1c2111dfe3b740ac830901e906360ba800723223bbc00b802500120fa40888f0f04ae1b448d1893f143e28044b9818d1e82228c21d82111dfe0d0c76e418d82ea001c8c88eef00120d7c1a98169022221e40c681cd07ce0cb4691418d800e3c3c12b91a31282282448c803f031a167c41c434382b213ac07b8f1b0a22139a134ce5d1cbe167c2d08f350dc64732004c11108fe04440038f0f001209944f6836310023d041b081751dde0df413488e910c6095c36a803f04e22504504891902f205a421e83e70422073476e8343031927b61d48f15072a09a4004811104ca001c78791371e8246a40ba8eef232200fc89e80071e1e095c36686f713da09c289bc111226e44f61588f3aa26f001c78783a91e2a0e5413486f711da27b649d8a2f13d92b760ba8a07809a06824f6c0071e1e095c8db477f8a52194225bcf3b0dee0a1a21ec2690012044413280071e1e095c1b183610d521af4400801702d205d47a08eef0daa00fc1be8271127a25045188a0913ea24640c7818b0b3e16840e68f3507ce12d443182b10532133479d8f150dee1c92134c0071e1e099413481108013044413280071e1e0024134c2f105ba0bcc76e8f1b1e7a02f43ad843c8013001c78783831e821b541c08eef007e0dac088826504ae09c449d8a2f128e25441348009096e0da41ca83a707523cc478a84f91e360bec05e82c889f30fb415d82b90d36001414644b7800e3c3c12b86d506d600fc138893f143e280401280171dfe056427580f501ee3c6c18484f8868700ac00b8025000e3c3c12b86d5007e09c449f8a1f1402397472f859f0b423cd425b8f1b0efe1b8c79e8eff11461d340ac83430ef912de17d843d23421a9c3b184b712cb14bc328477f8b423cd42cf802b002e001c78786d5096e47b427cc5111e7a228c273c74d0ef900260048edc801b1c04361400987023bbc1088269000e3c3c12b83831e821b541b5803f04e2) (ReplayFast.packedGroup 6 0x124428744b1891a12c2259c48d0965156633d85588997123c26542d184c60b42165c26305950b3e13182ce859b098c166455b8cf6156a2abc67b0aad157633d855c917f19f445f4f0f800e3c3a795c0091e550d9e132836686d309941b4436584ca0d921b0c26506c10d8e1328362a26b099489a42358cfe08d2117c67f045d452e33f914a846319fc11842338cfe08ca95bc60b243949a62309268a41b215c9064d498cfe352295ac1b903e108de33f8236a56713042f552b1842e18bc2a3513b8bf619c40eb921522754abe282853aa55b4934434463588ce18d2955c1b507454aa633d84bf0bd547ee33f91faa4fb01ec24984f0a43b19e490e4a3b83ea48424cfd27d133d271e4e38a3a933b26744d452a7a3a6137a8f0c67123c14a9608981170059495e300866724ad4a8e0dd92328d0f19c434352a18a0a4a7e3358534a53b08f48f1529b8cf208f489b52998cee06c410c52978b021f7a89ed13d08e94a560be9208a527289c4cf4989a42a073a496c98912594a462098d26a51f21b45108a3d947e19d451e88aa92c7287c4b1528d912219d4227884d115546f68de85c70b8a4542945c20322d94a26423886c933726bc4cd528781de00b22d2c5910b494a160c291caa2d719dc8b552838b9e21b2940c4bb09c5499e3329266a4ff1f84512927d944e2842497c92f147e288443648ef8022275c477527b8cb607d490fc677243d465e1319196a4f306c40e951418cee114c8a052778bce07c24e3c9e3138d244e4c48912935f28fc4d751c3808a03d20ecc2632385073e0ec85c7039d49d62c885f30312206c33085a68b6f165c2db4f418b2e3d02509ca151425497e338925ea33321748cc920aa4e7260423a523d8bea48f292fd1f9247128d692f8a34a333225c2318207233249a2938c45122a319d48a852618c024982937c6010cce16440c288150b4e49b604b8868a4af16440c29256a4d7067c0cb802ca4d319fc0e38207046d499e06b8212a4cb1414328526390d20dec0e9519f8bf2451440d919ea46b19c432c88852469270632f89c0a4c3074c4ba8868a4bf28dc51149c1910a21142c885f3102a270292ec661030a06c48e55151a2a2086292dc63b0c7a101a92cc59124af20542d351e38cfe478a8b5c21922d611d292ac71f0ee641e28fec6090b7518d631e863523f927062d389c1138e28dc4f18a23148228ec43288a90f8e229204bc7291445023604b808d0059494e3b9918ca4a3164424a85a2a27344e41cf4969947e25a2927ca2310d144e689c8968a49b47cc51049cb947e272c2e8524b90ae216c36151f9a3f211d2924c63123c9491e4058868930f26244c35245948a26d650a89b4a487061440a91caa483228c292523f8106075a91ec18503a5484633b8453242148ee40b8868a293211c8a452398bf2196c34352378ce2211c448844f246b22ac8fa8686a333466420452338cfe11948a552318bfa48be38f886c8d0717dc2c08682a45b166c328522b817e00b2914c88523c9489e04181d0a44b125483352218cfe4882908c88524224502911c5f70b061a12910c4592295478632d91e0831b165c0c6521fa3c206c44f282191273262449c521d8cd61a4a90dc93324330e7c4b5ca2712d5485e32d85fb23c2074c90ac9dd1243289c490521390a6213c3615211a29e47924f0c5d1123a28fc4e549859302261451f89e3125e278410c86210d0d44f689e8a3ca3ff47fc497520f912a224c361520d8b36224c40451b58b2e46d2905c67d112e119445f45bb8b2e19b42dd52098b2e16ea2dbc49d0b6d481e36c8790a40b165c2db515393c62782417d15303a520a6414882f0d85480e1a78406a4031eac3d786c2a37b19d48de51ff947e27628fec1c7046146f634389d9147e24bc51e91bca3f70814089822ea39717d42c891ca92df26244b751f993c2278c4c251cda39a27028fac9d923e728fc51e51ed825e084a8f4c675109a112445551e7840e19fc8a584070382071c1b251e58cea213422988aaa3c711840e3914aa3c317ec34351dd897e13da8edca3714693b4e06b80831da5474e4e0899d946e26724e1ca271385473651b8a40a397169c0e991c5938228dc48f51bd8432173c45551b7938228dc49851a18b2e20b48b486c2926f278c49b4929946e24a28cfc869230327844f18a2aa2d724bc89eca3f130144de0dd914a8f3319e43cc426d808609b27a0c66d093a16e278ac60103ad397e28691569a8702f48cb4a1b80be462c09a8947810e251c51788fa94031c3c38685ea93d71d843dd4993809a03f24baca2b1247278c4914953817a03d24a8c32306830d0449e493f8e161eea07fc0c70ca103ee07d801501fd246e3ad82ca91d31b9c41b48e38eaa0c5225bc06304ae238c14486950d3609ac48d84b691c7095c4a38949145e28c449d895304d61a5c25b477d818a15443abc1210a7b01bc2f544f9941225d21fbc3f7045611a2273c6ff0f7512de05a82bc868708a4234428d923228244a0418d8cd216ea088c0c305990026088847f031a0ea478a83a71e620e540888265000e3c3c004828d1e360d0c169918105e647cc76e4343868624ec5178947000e3c3c12b82b1096d0d0e0038f0f1dde00fc29e428d800e3c3c777803f04ae0b7427c8a2f127614f2004c18d07523c541d38f31072a04440038f0f04ae)))) (q (q (ReplayFast.packedGroup 6 0x1edc3da86c2a7631b8c25953af840a0474117514183ea45029d6c1f504314eae26585eaa5d7168c9758524a75319744db92eb0b4528663b98547143214829d3c5a3274b025c4324997932e28aa9bbd377042d4e8e8cd8972a7431ac441b539f8e8213da9cec43f22954e6e3ff8836a73302e407a5397912e22fa9cac4bf0aad4e4e04981bd03e148de4ea9293246d4d5e3b993570a354e464278808a71f0144258538d8c9a14ea9c5c05127131b9c25a5387897647029c2c11900594bbe97785a6a70712d4371853aa70301c4147537f86b620229bec84d25c94dee3758a02a33f211c8cf5379936a277a9bbc5cd0a8d4dd62b191c0a6e7113410092c2a6e318bc10b536f923e4cee06b933aa6db06d491e536b88ce08c29b4c49d146d4d9e37f87bca6cb49b42d3536388a24a629b0c0510965271e4e388a4a6bf06c408481d126272484989535d8b9e44ea9adc0b901f145fe25d810922fe4c4a965d2cb0b4d45fe94984e289cb139427185a122fd4d6629093578c5a22929aac65f030e207c2d35353809602aa9a8c85d08ce22fa923d24724111ce63a1873909654d3e03480aaa68322144229340a69b02ac9a5c01f03414d2652181b50ba14d1e4da8934a68b2214454534383a6173c43453418f4222a299fc04b008a14e299ec53500a212d299dc665125226a4109862f0a394ce602680f486a321641a88808a66f18b445453358c6222aa999c0bf01f14cc605084a509e14cbe8c991f3249349248a0532d8d864cae28587ad0aad4bf642288850ba2265c5218a3914564bf2994c885108a22a2993c4cf10c94c962008650a647164427b84f30972124c48a87290b454c86984897525114c7e1038236a63b00940d0531b91f2292298cc0450a6d32a636d8ca9262f1ac441a53158186465a989c9331366285297dd30912ea4aea8f2c45325f64792988c5cd09c14c3e42288aaa52b202c94a4553a2d2154c287530d897e1562985c5090a6d4c260da81d6a60f211491a53058976151a981c9cd13e94c063708790a5ff141c32841c9817203f20e1c1c903854bf64548865114a1e6c38987690fed4bee52389370439458e333818522c6495a97cc1b103ea085a97bc88511494bd632d868703ea4bce4ec9193042d4bc605386110e864772977c72913b61a1a976c4950b4a146c975c9ad13894a9e32e8495254e169247bc5450fb623dc50b499d89be267428d52e9838200b2973c84525cb221445552e3845e081c23552e18dce12ca80ec49520394b7e04b85a2a5bb14142ab483f8976152a41cc83f0d5220e296dc5f5102a197c927c5a723961ca42e7924ea5b3211c2fa8591102a197c95d8a211446272c39484d10b450d06899834106554b5e27d8546a5ab18bc2a352d3838205ea8e9d1d309c14b46385828ea59f45a43de43f387e618ca8b7c665030a48f424a916ea50724844ea8601250648f2966c601030a495c965d1c503a14b260a78099141148de91b8864a447275490b92230926202c2df52c791c2245a962c81525754ac602b86eb050148e68c0834aa46f172c26f52238e3e21ba90bd29313aa1c7c26f85cb10d9470627d8544a347015425951a18a0a15628b7d1c50b4945963a184f2a2871b742574a3f91ce241251bc4bf09dd28c6023804b0b7128be03685ea944f129c9024a25901605f42de41c3838600b250fc51b0a8a28664d789a6904f209c8d04a158ce64ac2505c671242d26163388984941319fc8b74a058b2245924ffc67f228527ee2fc923693df19c4911426d8dae09b24f4c6712471246e131891a93c709748e0468b84ae468a10dc67704350a1612c8284869719c4345434984ba0d2215ec25d06950a2612c8288850f0964143425b84b60af215cc25b05710afe12d82be8577096c15d4497890e125a24cc4870931126e243849a8b5316442d4426b84ae09aa138c25704e1151e33985468b4f16442d345a38b22168a344c6710d1122ae33a88aa842f19dc10b421d8cee0872456c675115922a633a88a8916319d4458454d8ce615322a5c6730a95151633985448a9319cc2a4426f84ae09ba4cbc9e3132d268e4f189a291cf287c47349cd946227324f3ca3114312636518898c927b28c449e49d7946227fa4d6ca151359174651385d093ab289c5124999946e26620b7ca3702dd26a651b89a88c6728fc319497f92fe282a4e9c97f13f526564bf899491e7275c47949bd93ae26f2486c9d7121923fe4eb88fe9233282448c46a3945e1a8a25eca2f0979238651788e093a328bc5024977945e25da351c9e70d45273e4f786a2939b27a4351463393a618ca4ccc9d50c6517464e785d0932f27442e84915939a174225ec997097923ce4cc84bc82df24540b7401191e60042475c8eb0021239e4738010a4e32114448820124e10a2e37b825905151a0e3388682a58706dc10cc67704314b062fd86858ce21a1295fc3f505961adc164802506cd16de302866d0b6d4af60dd8230915f19d445752bb908e451a30cc6770c3144de33f9136a3bf01048ef411184c604426a1c2631a85461e1319186a35309948d452b98e1645e28bbc26322ed157e33d855e8f83098c3e0428184be0a02257c48d095d12d624684b49013166c404417b8b3a05ea147c261051d0b2613182c88d2719e434945bf8b2e16fa2dcc5970b7116f62cb85bc8a1f) (ReplayFast.packedGroup 6 0x211c40a93d910d14d9614782b6a5df0f7c1ea8bdca5a7192c29a524f840e08ca8cfc5db0bce13d26f1cdb1036a378c9f28c8c9c0b4aec701d18123c137ce5e08d569b23131c08c855899b3029c2784c39a7b24aea5f1cd030ac634125e3c6cd226627b41444bc198722f1c1ef84d110d633645e0881b0caa061c9274bc1978e336461c83df17c60f248cf8bc09a3f029ca224d0fa51a505ca084cd997c631ba61ccbe307c233745e38be307c20f7c61c8cd89a1b080c0e0823099b30f841ef8bcb0792327c32a85ef19b1338e32a92ee99b306d4a194bc797c613441f08bc719c530de9da84969807080c9694c0188b208ca5ffc1c124412f1e5f184d107be2f1c5f184d1289e0f841ea8cd9030e206c240883920012f8e5f18c03180213441ef83d5079221ac5ff8be5036e060c0e9891f0e5249d46c84bff97fe380c61b81b10306343a5f1cd0d0cb60f7c2688c0310d61a1c4ed872924ea2f8a686cc01180f06c49fd4c0398020f841ef83c9187234346038c030362282a603c3df07c2343461c93e7180d34361f084d11b31300668683df07c2300461c84d1079237cc68f8ce7141537ce6f983e109a230041ef8c391a1a4f9c6cc4df387920f842688c0107be30e46868e05083237d42409221035a282a686cc01180f0f7c1f08be6980313441ef83c910d6120468683c907aa0f7c1f0944f09a211fc5f1886b1036198493a818926ca1ca44238c071446276c5ff88c910de1a1460088390fb2404a686c1831a1a206c330927526ca1ca442389db23c210cc7034d0d830610646c88a0b035a06d468692211be527e6391808711fe27e2a30c2030ca1517e05e945d808a03daa28c563284f13ec2a444d1890213428e5c80b24c145268a4945126e53a2e305939e9c9f06d40d88cfc9a1f19848e54ce7836a343a61ccc3919ba061c5e54c398306062461c44d1a89e0f841ef83d507921344745847f1196234c67394271bc610cc72754279072509c6ae881f1b3d50b64038364a84f061480052e9838a4ba2673c83919ba323464f8ced19d6339c2fa8187109a207c9aa88850cbe404c4df89c323e628e445487cb11493a2e5e58bf708663102268c3df0792509c2688e8b17c6206c33081890be6232c6039364a02b0db480a4c238be617f46114e8b87be2ef4268d427289e0f841ea83c9285a232c41c8c6f1036061c74584d1282b211c4228ca289a318049b294150cba328466781b5256e1344664542da84e50b42198d92a8b7265c436542da84e0f541e492750e52288c330881b0306232c95d84332859516640a926ca8af19840da9284a8ab07d494c54538c02020c984542787aa0f8441c8d5711960f7c1ea83c9284e31ec5f68db31b6a211493754278be6234c465847f07be0f54423945328aa197c40a9427110a21a45108a2323e6476c45488a528ae06145fa87cb20b9515e64587c90f9643d2a2ac3d51abd514e5fd8def24de3242936d26d0b4545260db9148a803061ca005451926e25b280dc81f20354bae32e849525d5513e1ef83d5034945262269148905f06dc41792c2a6bf12ec9af544d908e505244ac895117d512e1649442a89346944825447861a461c18b54458e8213ca704c847108a3822a21d44305ca0b741788f78a887510c7b382e12109510e16b82eb1ec951060b881caa1973e5417090caa87f014c993c6e9050130de701881b1b5921ae2fc8c3689a3164426889bf13921ca44e588f91446075426a886a8b8306c441792988b53015450144d18b2217042d484d103aa247447c89cb145a4c9a268c4d109b6272c510886aa6bf020c9af543d915e50ee8fa8684986f17cc3008c368e071c0c38085eaa0c726a4290502fa05e418aa1cc84d035706ac342502f86e240baa1bc6e506160a02a1ac1b1036a36d422f8cfca83f06d40e95063a83e418aa19c1d3242a1a1aa18c4950b4950be40b92ad910a4ab4455542d8be636cc704881b108a4d92a15c869285346043424c07908a211c6035427902a4d92a12c60113aa248443685cf03a5508e20391770805343e0d88d0ea803197ca005421892a4ea2a0fc36d207540be1bc902ea83b0c0c0ec541b8c42187c8a8541985861b0aa0bc96f149150562f988150cbe4d92a09c1b524c150462279148a81f176c1185219909a4864521540d908e4ab4946540b831e034447753bfa77e1a1a9eed3dd09dd502634f877aa80f114c93d4a3d8306074a0d5ca3d13b106960d580170349501640a8868a807184439e84eea80306d440f91caa7ff120469451ed802a02aa496c1b103ea17d40c286612596169c4df89c9232624b48f68216a7fb234469b52ed8be24bb29fdc18314154fe64ca8010a7ef013c07a53f5818600b29f9c09500594fc60eb93ef93e201f400853ed830a4b6a9f5c7730a414fa6351898aa7cf06d450551f78eb647da9f2c18514154f8e05e82cca7c34cbc4ec53df873e25a448e53dd8096280a9edc4910ca14b1696293d9a30245129ebc45324694f563d98556a7a7175c2ab514fa29e22ba9e8c81525f54f3e2f48236a79b020c38f9320a7971d9406482cca79325b44b589372493290c92453c7809e0a029e2c84510d14f0e398873b0d854f063aa86c2a77f460495d53bd869e4eee44b8406a6e304249b88548a77304240a153b78212085a9b1c20126c54ed64ca8944a767)) (q (ReplayFast.packedGroup 6 0x1b24389880b15762af4684859f0cda12f46818d0b0b7a203424987171a0247746828be3136e03340b344bd8c0a0ca64648d0682531354030833728ca504426883e107be0f541e4845f1a1a04a42ed85e70bd2071428184bd065223f404c89fb056e0a3c44486a52736482402a920493f7014c02b85b8897b176c2f385e90a060714030845f07aa18ec31e88bf0466232408d84bd12022b846d649018d661ae43de44bd8792222419b84bc8a07018422f84d107c2140c31d863d117e08cc46486ff02361ef435386bb0d721d149988dac8a07018422f8d0d28ca504426883e107be0f5419488fd0a061b6c25692048a07134400d845f066e0f841ea850300aa01349028c89106e4e6c08d86b10d6e22fc46487bc8a0748242dc8837094a2324358874486531ab400c86bf034220dc904412980c2117c26a833728ca50442fd84d107c20f7c1ea82310c7a240438982b5025223f458c8a8f1c0621b2094c503025205f419449e78d4e1ef2094c45f0462193c31e85bf0b72176430288bf119204a2480c3c900c2117c118864f046a045c444863d066e5194a0884d107c20f7c1ea8ae1097a23f66868dad034212345498b1b0b7e202c7024889851e216c38588be8b270cdc04c850380a2059a26ac061066e5194a0885fb0e3213441f083d5079236c45898b0f19fa31ec22f91e1141636b44ee817d002602644ea886910da202c3898503046218f432792090b7e176402b84d48a07004c2ed85e90b7a482402b863b09ab0adc96888be80c30f541e48d4d07c20f540308d5c897b026415b804f02cd018619b9465282217ec26883d51baa12f403093091242286a25ec1b50653282c6304061825a167c6308033108e06d42fd86710cb638148f0817f13f627644ed89dd12d247cc4ea8ddf10da1b2419485d109121bd403084d5010e23ec47e8901097a23844f389d303f2140c39189992682223441243299bbe11c43148593115248e4194895d12c6252c444523989023a4a194c7cf065137561ea8d6097f7127468f4ba9836e211c2fc845328362e8e9f0868683ff00cc94c821d0c5607d40ff81fd00ba17440c78489258d286e4ee91e118c11c661e483d51a9a2ea423f847709025194a08946d0bf219c426883d5108e06dc977922f1baa2fec5d1860527ae48e434389d913b627744b489a913aa24848c78ddf25764a24a3581d710161c6438a87d90faa05f4019807b0b7a124c50d85250a36033409d862f091613f410b880d020205745d34a1b836e377c9b98dbb1906496c0fa833d042e286c1d052398cb2195c6ec4ba3908e2fec91781b70bf2374c32c868713ba24840eb807b190207d410b8101026a05945d14dd5836e37528c7c9d512424a526eace93108e48bc2fc86710b3e4efc32c868713b2276c4ee8969139627544908ddf09124aec944946b03ae204c406871502d648e46ea918ea77f211c9178dd324734f5c9df522f8bf2160491c922ea7af18142db8f41101605f4a094dd58cda211c2fc86591baa1a1c82c89dd13aa248495d923128d6202c0be85b70b7e320429882111eb54efe74988470bf219c42cf8d5f0cb21a1c4ec89db13ba25a44e589d51242122495d9289246251ac0eb8813101a1c546ef816b1aa5377e12c825d074137562fc865911464efa5fdc5f91266464c4ea89d910da1f641a54bf5a0c6276a5d4d465282251b426883df07aa0f246a685f9108e2ea45fa88c917f24f5c5fd4ba99ab611fc24088c9175237bca038c8e975306dc2fc86590d0e27644ee919323e6275449092292512075c389807b192207d410b81011baa05945d447178e2e01fa6eac07b010604246ea8ddf0c0a4772a36c3d507c235726f4c6590d0937462be85870b0615c46eb8de91ba2376c9b4c7410c0a4da2a32c48128c9189e3138546a8d718040e954698c024f3294ac601252a4aeaa33c62d0a8951963cc84d0a52b4a540e95463a3e622a2a05c6030cd24fac40091352815504e4239412a89f2004a22c6e1106d50de3018669286748149239208a8230f546ac540b906e1b9c2dc53eba41248140ba924780aa0682100c8470c024dcc1008933105e27540be9246a29f114c8a79140a7d322149ecc869249a22a272dca01051d050e06b85790285278633981b5108e180425d808328a6396c4f052a59a924a9411b8a090c9a131c2ac52a58bce07142ac92858a1a00b28b6c55d0ab6179c32682369bcf18147a04de58c0a13da6f1c6af0e89378602680510b7136b668692a5178132260ae80991783343411a8233038a45b2478c099011e00b2435c04f286d13465e084d107aa23c443583e11bca37841e48dad1bce197c40a81b5250a322261cc0b902492fce2bf93ea91e32f041ea88f107c221ac1e48de2939f347c6e948f1939e2f041ea886b11e20f245f949cf91e221ac5e083d50792205461c92db030a31ea444c2bd23160e820b5c0331352196433887730af64f6427e851b0932262c4c886a312322224108818f0b2a05ac4cc44fd8c4e13ec27e89cb139e018447953d98a42149427e93e9093137ce2fd868697ef228c29048f187aa37ca03fc5750cb217ec338913b03a600cc26a807f09b6272c31385950a3a146c3b789cf11e2502a5f9cdb3036a4f946474bf18e462fb64e9894490d70f541f08bc109a20f7c1e48bf717e62fc45f68bf910d6) (q (ReplayFast.packedGroup 6 0x1d3c12d4bf18d9a1f3c3788bf104d54f863e786f10e454f6609680f6a77f0ebc23753b980c64cc2007c2bd001e27c29b4c3c3051d4d76031828892ab255436891a504d54d064a58288a6631bec14453118f8a3752981c7850d854bbe03186f705114bae33d867d24831d8492052c781861f0294ac86311a9490638587c2a4731c8c4e9894ea46f01a409152238cf619f490bc7c50f7d469e01d895ea037030c038812a874b06dc22993c907490e760c4901a87370e742e7839a83bb0774a20513f806a44ca7cac07700e215627aec75b05fa04427a0d1a70ef5398637886cd17e2393e01d91329c071a5434d877a9bdb183c122921c9bd312ec2b485469bb720041b24dd7808a052425e4dd58eaa1e3a6e8c7b1098a155a6e7c66d0a0a1e1c25385349b7f04748b34db98ace4ee26d9c5f125d536c62fb85690d0936be2fb8de89b5317dc1a54da7866a1fda6d1c071111134260e3845d047e08d2683c5fd0e3e48da682c56f0f42340c45485c50b961a149bc85449a07291452389b522a615142e186849a030b2c16880bd062d13b602586dd09da12ca3c9c75b0dca0c043c94cfd85fe013c07e4c89908a4f62641c2d10619320650989de982b13343a24be38032009c07a4ba5a12a0bc47ca4b6d8dd20e3441d4b5b802e03da58dcb1b05ae0b948444b1ba1220b748624b1996323e3c1728f6e96330bc4175909096272c4c17082f121152c4e7c182dd1ee12c4600a802503452c3e009801f03452c362fc857b28552af63288abb844203040904a918042008c9254a8f96ea2d6c2b58b6c951b244c4f24a1ba85221b247ec76105950cfe6468cab067e327a421c0bf1bc203d238cc70b27011c0638088608b27304c40b8c1489ab13bc15a84f0865317e4343406187aa0f7c0308bdc82d715240a1c61d0d0901f63a091dc80c31354249848d02861204a3294110bf61c64268859f07c20f541e48061188a2a3c5488a8d170a323463d8593108e06d41948c8113b2276c4ee860527ae12944b489d51242463c64192bb25124c240e9863d0ca615f4040807d191e20340b583a1074605b421f818f1a1a08cc118891700de2384056802c89ab050ca3294110bf613441f083d5079213540968c8d18f6164c0da83291902277430289d512424aec51281d289ab050c26a476f8cae1a1227fc45f1b5906be32b857b0d09050e03083d5172e5194a0891e113ba24844ed89a900c2196c24085fb0e3213441f083df07aa0f240a181b51416075c0be81af16362c646848dd1174a18147a08dd701ae13fc24984a5136e11dc6ed8d0d17821a8e08f811d005913fe2de85b90c7618f46f684211b7e11645ff87e7080d06bea3294110bf647844ee8921028606d40eb8083141605f4240871909a20f54702880b0d4613fc2de85db035d1a8e70285fb23c2277449081b503ae020c505817d13b626a4680860527ae340c2be86a31a1513fea329411028606d4505821128ca50440a18e05101613440da8a0b02fa13fc2ed92090c7a16ec0e081c507aa12042fd91e113ba24840eb8083091a2754944871313b225a44238ddf00fa01ec0c0817f13b626a4030867108ee11fc11981290e963d747ad8e610282272c2448843094a1dbc0164843901616ec6e986a31b9d1dbe05680c311ce3d644aa83ed05ae0ae23a5c051097913fe1ea84d128ca504424081430bf647844ee8921036a075c0418e051016282c0be81af241218f423b8230897b02e407b41afa44218146e984211b71050ea32941123c2277449089d513b626a432d84810bf61c64268859f07c20f541e48db1161a2c4467e88fd108636a406b81af02fe06040a18493227e14943a584ff0ede228c6d941438b3e196c8f089db13ba2c3458888431b5206bc0be89e51226275425e863d1b66286c6d38083028644ec08081ad045d286e8f089dd124227542fd86050b7a202c437886908421c4c2e78da303ae488403d919e835f035c49481af2675210e8f089dd12424a4c4ea865b0bf6210a47ec5870afa160c2b88daf1b52369c9b48daa908719b442184bd02fa51ac0e785cf010621a46d3880b0b6d210e2fd8493093a369c0419311227512f62fd85b90b7e18144058da710d2020c9ae41af924251ac1099425039e06bc0d981f90d96020404184bc8edf21bc43486c70b9e1bcc42193f08e2f02f407b46a381ae196c40585bd092649020b5c9a90ce21b2437b816b09fa1c8c28d89f30ede1a8a2c9c5fb0b06020c1a58503a42a4c2226ac3d500c22e1225ed3f909310cde9818722865317ec8f0868706962e1432b858319064f5c640412984c2097c15b40618e320f54030823f19e5018603088a7066e5194a0885fb09a20f841ea83c9025206b42e781b51c9e50d411882351b622c4c5878c7b0c7a193c08b8dad23c2222404c89dd13aa21a4436880b0e260adc2c980530b7d04a61f083d51aba04a403083c907aa0f8438c832908be5194a0885fb09a2211c5898b0f18f636b48f08a0b13ba05f44ea84bd1b4e1354437880b119236bc2c092172446124c31e940f0b791356423871f119236ba25ec0990c0a12942dc85bd0c7a202c118886f0e26467a194cd09108e33f2094c061066e5194a0885fb0e3213441f083d509aa04a46848c450cb638148f08a0b13b2276c4ee817d13522754490886d261201ec1948605231e) (ReplayFast.packedGroup 6 0x4f7ca3548ab908e06c495d91392a211dc60d886010cee2114225888511561dc45218a471442247449b88691e2a074c40a81fe8ee3464c8f98770905f06c441792c306de486a4c0c8470c0226044c1896913aa24841cf92bb06ea074aa9bc6ad0d7e20da9d0c6a5274154d635586bd106d545e3529516aa671acc35e8861298d54c635586b30e8954be05c952ca2730dbc89c552d80d204829bdc05726f54f269e48453073d4cd64348a21232647cc99a9298aa571a9c354889caa5346eca515527900a2182a92d0ff05ca42daa91c603031a4b84a46552181920b42292c25f04c60c3228fc51f0c3a1492a8fc17507020d92a8ec175080d49662f99258aa37010c36b84992322250c136843104dd54663ad878eaa2f1abc3c755158ffe2272a89c4c3012a13d2a88c1b124c1543e35386b7106d54360848546aa1753e4a2254a5910a5292a84c30b0f29541e35386b710695416373950380a2280aa80d4f929dd53fe0d893b6a94b529497354fd86121e522eac5d50ca153ee40086e8a9f31aa435b878ea9e353c49144d039a0622baa7bc4c309ed539e40b94e68edf158c3b754f58dca0a0251aca3510d14e1608a9384a9e70b0420454f18a262902a17c845285d53be3708834a49324cc92454ed82da0af2a75c88525ce1ddca5254e98f061b0a97bc8150eee4bda06cc77701b21482a73c5f90d0e27744ea89212685539625f94bea9c7211c4344513a3b61ca433185f3102a168c2898a968dd31ba441b54e18cfa225c8c484088a27144c45254df9036169aa6ec71309ed536e40a949ca9b3004c00a8120a4ff182c8ee5263a4fe21b24e6c1b1108a498c8c991f31399535622381b125f64aec5108a2d2326261ca6a54d7836225b44b48923126e260478a94d5843a04d423a54b184e606d442389d512d652c495d839f02fa202c19e8392a9a7211c0d88a21144628ac8c9896923b6248c94c839f28d618c419e817d114a202c1c954d1a24e408c2d09112a4c71804510891d24c54fce9e1860b097e13bc27b804b27e527362258771a61e18c494c476d8ee21db44e654cf888a44f444854cd8c0221b251aca351149532e3968735241d532684982dd218d3f5e42388451c0137167eb8817102a37127ebcdcb103638f2506c63314193f467e882dd1fad531e24785990bd5531607380ed00594ad6304819525694b7e2f992dea9870d4c0dc817aa983423417990eaa4ef175c93b54bf89ee13c4553c6dd14052a5e2c8865d1331022e5538aa90059022654c8a970059000604480010115219e43385c510dd527632e85f30e3e125496fd2df10dd2b0e2f9949c95832b04561802ca4db17f432e8495103649b2a5ec85d10ae0d9247bc7730e3e15dc27d84bb11ed52ee331849528b152e611a82330bb618f434954b78bae1a4aa5ac67523e6272c314930ea9671a4c2eb85db0ab2193411754318cba50c2a58c1b5108e180443189d5124225ac47981d507461c4c03d8283056e09cc1f353e98cb62e8a9dec84527d128f60da8a3ca5f7180497d53218c024c822a9c6390aa547960db91e4a54f17c4953530988c64ef2479c60125111656300930882df16540b74489891223ca66cc67d19b152be44291e883bb01ac0ee4dbf8a1a36fa67ec0bd19f9308e3008c22a95b030c164536b838e4daa9aac5f526a909b612b826c938319d44e0423b837608eaa46c603291950fe1c8943e91232244222930ea9570d5490652438cce490aa33c7a128ce22b28dec885089646f2942c55d0ab6131c942423b84764882a54c6510aa703142a94a1f89f6287aa53c207045d37a627d8de899b31664247861510a217aa58ec48d091e181466c4b17a94e2c5c40a8b1ca94f206c40b8b70a94b29048ed88a4a947180c3349204a937124435c848f0d66526a94fc48d09224a7aa50c48d091e182c66c549f891a1af435586090b7248140ce8836a93b20544e354938152524a890d11f21de1f2c890549b8f76155aa4ccaff292f1e845855495908e2c3632b8b0ca9271234247861309e9524613382f316250fee1fd865096c734041874b5796c6158c2ba8b5696c72d8c2b48b54a91f123424780a50c2613c29eac491091e4f52a01c48d091e500a940c6070b7106fe30a8599091e21540df85ea933f15ac940899f0fc1271e32f89c70b4d523633485b8a9171dd43ee4201889a080290fd1e123ea4a328f5c68923fe086a764c61f0c62487a756c939149222b2752cea505ca0bcc7644ea59d4a0bb475651a780a21b8c8f54e9f802600540954b05960a2c243614e71870a101a732d1a71cca0bcc7384e8f9d3e0bcc747541d84ca098c205518b817a50721d2c84d0749096612c918aa91305641285487817a0b22a42c153024d520e3a782baa8ff1fec15e4e6ba8fe39ac1728e64a8ff0bc41758ea4a8f300eca3c51a785e251fa146c18b051a469aa40c08711fe250aa3fc2f71d5951f627d88851a0951ee01d80af28f350d41384d139a2e125468954778f4231b2a3ac37f080d51ce67c8d7702122e623bdc7490ef551c622584531ac950a61ea9428a8df46948d349ed93da4ee2a36c3d9049d0fce95c82b687e327641f883f2a8831b543fd8820a86b512406e542987b619f433c88d8a83735b467c84511b05504e02f9330a82304b4093540f8186501e034812aa7f319ec33e87bea7e3))))) (q (q (q (ReplayFast.packedGroup 6 0x3252aa0c04d034505760f9815d1b0126e64dc8939042d0576a6a81f5036207ccaa09163259a495c21a80cd00f626fc6949193042e04040ae4e0d88423832aa0c1f31af21e64aa0559f84e60cbc18b559b8c02211ca2d554183e655046bd559783e632e2aa0d5412ae55656078953eaa831a04aa0557383e636020aec32f02b9559e2108d6caa8707cc5f05541a9aa17e4ac089dd124227648c981f310c6237c0fa81b1042e04040eb807b02ca0cd4a9fc4351a51480642e8463240153560f98c66a40348049cb54d380f604040af54c38d5e1e429abd357145552c6521940593aa21929e6d24b0bd54e0e423942aa4b34b9c8e69258a6af454cac952998f364ca293ec33902cd486e2548536a3df127429b453d80e614f21a8c82b06a146be034802ca307198c9ab516b8bfa52ea78ac5f31d272054a714ddf836206dc6024d9581ae12545024ca983ea281264ec60f2439325e10494c297d74e0c29b4a95918e1dc6aa18b9e83e71dc40f9841318ed1dc654a95970ee22faa62dc447036e45aa5f5c1f32ae60dac6b48be9229a15044994825904a47bc3914b8d9b1e04245cf4a9598ee07ce2168b8d03e610b454a48a1882a17e4ac089dd13aa27644b4919311412a56ab9836b082a17e4ac089dd13aa27644b4919318c622864238447036e5614ac38619074621b410e880d091307f403186f7057a46bc14441f383e60f14ab941ff885a265a0f9c42d091231c45de81f32ae60dac2fc958113ba27648c9896918c617e40d8892103ae49e433b8847088e4b140ff45418362559a0f9ca952b2a10b44cb8b8d0c0206c4ac089d92326276c32c9573091211c4431867711b2225c231885d117e1ecc3f687e5261207cc94c821708e631b4749905520b215044508998971b12246384b879056202254ac48908e2560a0ffcddf03fd28d63668270930f064c0cc94bf12160b0490d486f89264b7a244c4890ee30f64ab94489891255445238937148625ac22588452ae60dac43781b10ee24a646ef81f507862a52437c489130e1e644374987aaa2290c4ea884512eb17cca02486f885a2f12244c4890f32231c51a8489118e2faa244c489085a4adc3cc8c232ae62ef464e886f0786261c40a81b10cee25d45c39541171525d60d8897529aa325a4c3ccc3171a4f3464d486faae632740d892b70786261c32f881510de325c423844727a2460c03d842b0632563462d486f90c61c7c96f886f1456248c78a84d91951261e0d88cc319361c7c223959f26422884516807b2326261c10e847502020c640b24cc58dae09c264ec1b10cee4adc6628cdb0786550464e4ca9a0ee32a4838448989121e645f58a3598f206c49218d94891312242168c6a8913231c2444997882a3192244d595082a1804331842d2ae61e64acb89970ee6534c266927d18c6211c2448b8d102a28d495d527daae610b4aca87992b2e265ca69860b0362198c33b842b18c6211ca58927d18b952c6ab481b12ae611c4053832f02ca52c4a9f5569888e318aa69c7730c02198cab484470856566cacf827329a5567e42394e3246220546615569aad2326a4cbc6010362198c33b8cdb193a205442394bb198a182c4cb559d80e20482acdcc5d29b6316aacccde101ed54f628d953d1149565e1e19572aaa712945188de113f6016251ad553146956562168bbca70f15849c355938bf2560292cc65f24b156460788538ab1f1274302890b012213c2ac6c0f102cd52de33594b725b9562e3078692ab13129ca515585908e06dc1cf896d22a624dcac25587a9c62884515919322a6561630c86210d0d560e43188dea73720e4325863b2736129c3708534ab031964343557f8cb250ae2fc942aaafb111c6b452db830e4b6aab6c7bd272d3706ab68dc0aaf710b420a8c7c91d316e44749208aaf31094213840f195955ceab9957798c255be216956eaaeb1a0446c5573884e55baab8d50f0f7955be6af842518ed55b62098c8eaad710b42138c86aad3325ca6d8c9caacf211c2239138aacb206c6af52d78ac64b5aab1c7b32abd168e24a85f30cba168aaacd5590ca101f6054807caac3217c959555f90ba118c9cb555d8dc612baaadd3971a861022aa5c071056d4e9e27d81092a95285e2f993a69297252c48249a3942e268c26f5183a30621a2aacc89729c21024aabc7650a1d26de2b389b6aaab45c432855538c6228848c98618aaa3112c9735143892a450aaa7c79b272d553640a94a4aa97159c2a3448991561222aa4c71f11e5550696c93d0a9af205c40a8d56831b180c0c649678c1612fc2784489a9aa06c43008677108e111c89c954129ae24cc1d1839f0c32087403187fb0c5607f40848135057a3c549908967123a1bdc24489ca9217123c4855547914a18b429153599352476c9ac527d902a265e2c8860124fa21a425c8996aa8b124ca4655238c063784a9153dd897e182c9ee927ea4fb18044348a2314561ca449185a324fa075aaa0c1b12a81550e1908d9caa83211c2239139130611d299ac601108a112c99a553f820224cc10e5143a0ce450c838553d8926202ca5149758c02020c38f81d712ea219aa9dc7410fed54e636c8744a7bf260c89cc9d5124225ac47992bb28d63c541cf83a30ff605b489c494784b2017c4a3521b8702102a89cc2bd235e0962455c447108e06c4455837b06e2) (ReplayFast.packedGroup 6 0x45f4465863d18aa05749fe8cf117b24daca2b8d24972734e440a85f303e610545c98cf095ab11c469d8ad51a6e05746788d390f3234c42f98415102a2e4e69391e3249a349256bcd2b1a5a1e648a18d3095ab34b469c88cd1a6a1e543b990730aee159469592f11a5d1db62388d2d172634d43ca833b0ee60c8482c41118eb6044203fd5e51a72348c62a8ba91a76211cac989db0e520f5c5ec92571a6201fc3028d2b119248bc69a407f98aa564c4ed87291a460f5c5ec92571a62277449081b728d605f47028813101a202c2ca89d511e64dcc6938ba91a76116c4d489d912d2196c2fc884715aa2b5c8c785bb0b7a496c6968493067a0e8437b8259119201fc4a48d3509fa1db42bd851aabcb31542198d38a6e74dcc8ff9592ab87232c69d540d8cb61a1a926d4e3249a52ba9fecd2903e633c443187c511ae4a8c20a8d269f8f4ff47e392d58f3234c27e3cd390cbe20542f983cb1a4a3f1c678823b281a349a7e3c84508a648a4a528a430ee627546968865256e1c7c6954a279a6227040c28c5493731e847e345c9889647cc8c985c88b8726bc8c995c282d724d40b589b50b86152a30ec689069618744dc4621a5aa2764310482d905a181c513552189a20f9aa59c2412965154e3268552a6ff21649bf54318be250c2311c7652a4113f631184fca5fb19d497e44e58bfe1392007c25d001d210e2cb8842a68718049a152d9836a4b628dec65923794f462f993d0a2df17d48b752cb8bea4b2a8f3c54123cd209e41385b693df19644f755e38a0e1d9aaedc07b0e8613d2addc67d2b75561e886910b0f8e4422a86c70b13d54d1e0db95868c4304242b895db0696188430e85c304364d1ca86559d818656724dcc5c7137157863108688937304244dc8548a6e304242b895db0d1210fc4ec88bf232626bc3cd9370abbf15c496a45c98436087431885c8abbb160c6d455db8ae21a2496a89d8942b1fbc29c41438ae204242fb89ef097627640a189af142957668ff868880a7014c14055d79e9e04ec7ee55d58b3a166c1b25467915e172ca3355d3910a22b2ae8c87f0bd53b262628558974717ec0d88453109a2e8c764862122a1561e4269150ab0b008c014848f0242156296ac9af2326042410e821b0b9a4b52a6fc1b10439261e2fd95808e6717e4a6f472b8e0e2182269c7330e5512264c384d309111cae39586c2a7b7142406553418f1614ec283952106620c4a70fc59927b526163c5853a925f15c470f48a18e121ef2412c71f0fb5186e3d988de89a717e40db8447130a11d44508847063a134c343834b0c421f64497861889a7211c0db89d913ba464c4b489d526e608741d1886d0876018c37b934112e512262fc9587088e56143fd81b71142211c33b84890d0e45141a586210c36186449989d50ba221b426986c90dea2092244c447108e06dc4ec89dd232625a44ea93730c3208741d1848910d9537e32a94deab9f06c4a3555cd92322642991c443264522864c388a0ab971d0427755c98a0a156aaaac5970cf614146e89554a4cb19ec93255c7895216e2ae0c17d23954dc6ae09370ab8b1c8c24b898d13e94dc62b89370ab8704249b895c18b9a152a8cdd19b12f556fe1f690c2ab7b14149ca55bb8a0a1edc91641478106051a0a1c935232626d44ec81430a8d56e633d8dd1245955566e79554a45b1b0c8b8922ca6ef13ec0849376a4eb085c9b88621135e2764960416b926a464c4da89d902d5206e262855c812f206c93a809710cd4e969d285a6a45717840de922aa66313142f549f7a6621bec4fb55b7883235b2adac7130fb556ce1e28d64ab63107469441938372064c0f855af8f4232d2ad4c1850b4d569e03d81d6952f02fc07e45158a2a2a5aad2c0a7065e5632acbc6e3140556560ba8053035155ce368826aaaa7211c91854f18b020d2a9bac79b26e925fe4bf894ea52f1c7c94b54dd8b724b849045375897636a44ec89af26e94a3e422928e992f064c64b54d5836e111c10e54bb8c26066caa9540584ca09841df5323888e358a93bc2e517e137f6405818c9b870f0c38c4b2183ea060c2e049878bf2111cac383712b0922ae45d90648a83099413184028a27186449988ab0a810576ab9815d0a2637b443188df03e6144ca6a80a3067256540b3486f8f160cd418b451383e635d4ad4959703e6057428995af280a20542f9886f1b8652746fe8847297521be40a860f0cc645f4052863b0c7a4c8c64a8dfd0ee6261c93b94dd10dd261e590817d1586222c6f895a5086a261c694486fa4ee21bc2785323814a17cc2c8860f0cee06dc423932310d21c4cad34dc382ba07cc65883d91b8550160f995a91af137e642e8463272e0efc95c840c8a27565c0ae95a903e6231cad78fd71af217cc28994bb1bf1144e2f988151fae183c3318677014a50140fa886914461ca4289888507b249d46e654058be620547eb8677192a33040db92292646290c38994049bf332c47148df903ea53c2ad7c3cf02b956b666084331b99138625d856109c156ae4228a16a9e319dc44294f0ab531e64acb55a7942e288424989cb097213c2ad2c4331b49568637186e12409565ead0959703e6568e2198d50aa87205ca714dc38866370a0aec15d2a8556860ae81f307b22f82acbc15d03e6565c5e185f92b0227744ea85f907b231fc40b94e3079e)) (q (ReplayFast.packedGroup 6 0x55563369554ac57061c39949ff8c0a481490484a513fd58a690a941eac4f08ac0609625abca049ab11c5590f853ce60288f38ac430ec412c533380a21dfc999561f93a21ea2b0ec3e906d1586e3049204ac330b8cb0c961b205507a602081e8ac370a8c1769042ac331da4ad456178156585600e80f4a8ff05b4a3f55c3a0560b8c81b55a985e60b74827558f85a603eaab2c4cd01554f7e2d08041143b05b43fd8375143926064c093dea987211c4c09138a7df09140ae44e389c648fa4c0c1b51301463e12091e2a22b06740c64939836a463a49acf3f09b644522a4c939149224d44da81090f42152224cc6d7093226469da826c931702049f74821a98650c2350d36b0c9e4d4224bc25504a206ec98f4487a5d217aa06cc4fb01b105be24386d3092e262c4c8834d10421a843fd816f11c1539e2f992ad902a211495645a5830a1692a6bc24f02b9530e4df89af270d52ee333818329cd4dde1038650a64b0ffc9924db98cc256a2487c0d726ee243c6dc5421808a02ac9ffc01d01ed084e330818504254ff62b69304a70319a42cb95892b9249948ae870922e126de33280d7136d4c8e9359208a37b07d48de5301a3264eb296ac1bb0472529a938c4cd092a15e47af938f20cd48ae2fe8815284125d64ea8974a3df03bc326863d1bce47bca5d817325c603a4ac7926aa1a3179427840ef8c9a18f425080ef0a6d3f1e30884f69dd3081c44b8465081137166e28fec9c7721144574dc59dd2136c7f54d37a1a2136c78d4d35806e44c2699c6d90f1d26264c486869a5705f40c64c5b83ea316a071d44901c5349e13282630819348e15781f099ef06ec1174cf5a7020ada062c0c502492f6635b836897274c8c67a844119ed2b5e35294c295ab541c980481f9b8a391471d881f1b912286a6b95651b2511366b68cf9089a35923b6c5eb22d222820dcc1b92455144e69985130eda2f624e6c5850e3e43ba3b6c76d048e349a289cd330a2633c43b682431a4d144e62a8ad51a6e1db40fa8ad71a764ffc0d89271139a144c69183c31a492b5e62a88cb1a5210b469c4ad591a2349a513c5ff283d1db63b6866b144e34dc3068692944f34e496a8fc717b21db495b8d2b144e34d438f85ff102a197c4338a230e5256a462a476d8eda289e46388cd1a762e4c69b476d9a722b5469b8ad71a6a1db469488cb144e34ea56ac8c315aa23446944fc79f8e585469b4fc7a7fa3f1c69a53fd91a6349e6938d289f8f34e49fe8fc72b85585630788cd118634d469d8fc71a52487456acd3915aa1db2b09c11b1a115846102822ea9e700b416c94f2ac1f1eb49ca548584724a8a0f7c229290907860f781e10bd50bd636882f51c9d30061218c00ac1b06ec11e94a6ac1726bc8f991c12c13172c45456078af61a22ae6c04703514c1e2fc9306a5ff4bfc36153cfa79e22faad8c7870d85540e07580f30059477e20995b0a13b22ec3df50478dba12d280cc51709b2125a2c4c7c90a861622806c6dd2a051a2e179868aa00b0fac1f790469ecb1d3415f4e238f1614e24f6c9ed04dd2e6e09c854317352c4e711856d1c6926564ca837706f20db480c4995932a0dbc1bd909c932b40141b8900c84af04cc7ad40d396260bdc1718f6481a31f2c3bd40cf8ffa20141c9401186fa168412b86d3090e034413880cf002223ac4ca891923be036c0c740cf819e034cae6818e81a31684243893b1282250c47089192322063c06891de86931fec1a456058daa0df401f826e92af253c4ab8289000a096ab01c74b1bae13c291fc5ff247d58060348c38abff080c1175377935e464c0fa9376a9770294309866d093a379ca5d84f1032a242c074930aa79321349e455cdab9a126a89ac16d03150e261c4913490e71b6c4398836abfb007c0128124a5e707d49798688943717e450d557f902e211cabf55fb902e55faafcc5f925e947ae0fa91ea97eb13ec2b1877317ea1a22546d337151a05128c0c5f90e3e1a0c8c08864abef10846af55f58b3a165c0d455f381de059aaf8c6c70dee13743e98722931b1b2c12c8497131a2522af7c0c305a15566935818c9ee301a40558f67802a04926d1cf711ecd17362328207112e19f4aac44e38b8e173427148899112368c0e28236944f1f1443188a71a72235c7e38bd90f32289aaf6c211031d01fe6998d251a6e01fc67855eb8ec60b3a448d5eb23ea2242af5c5f9069557a64d791f30a91579e40a93349bfb05f46fe55e58aae156c2638120abc300e410880dc9ee30b9417982f11f213d9e7b882ed05ee3d9a7b8d09305d63dc2a59d03b1fee168481853ab94024eaaa4ec84d07454dce3b182caa66f195c2be8688a5c705cc0d0483d8b2e166c41e4d2f847a06ec9718d2ea5e302a493f41478b06051a926c06107cd491625085350a6e1fbc02284f2a45f217445f45498a9615242e59336a2870d641d4802d04ea0ada698c11b2966090431c863d0ab2179c11748b193b247cc44889dd108a06d422491388c3b15c42e189d92bc2187210ec21d043617342e7862f0c62153492288b09a5f06ec11e82348a3300c4363851909b6125a696c30129e9349e69c842d18a92e4e96a8b9311a634a256bcd351a4e34ec56b86691a6234e45c98c55138234a40c28fc717b12b5e69a8d2d22fa34ac2bb871f15ad349e69c8d3525aa34b440a949d1a56) (q (ReplayFast.packedGroup 6 0x21c4556868513ba24844ed872913b247cc35c86b307a6095446287b908b211c400d802b24f6068c26682150a2259d42468abf121e1e84af48101020e041498f81ad0a022accb3b8b712cba407c0e88db92c5a22a4040863102dd14063d085fb090a006c0158029004622149a288a91a0a212c4248089149a2ca422a85011b7220748cd4abf956e2e0421983db163d2a0622c8125249d21c60a1861110aa500c2b485fb15f215c4340848d003600ac247802900462ab493d868503462774490887115062a040444a838c2217ec246848f030a2ca4540c1b50e86569c27a487195f2592448094991ffd05ae3d08afe828715a41e9868115f2006c01580290046048c556927b049a068c0a18611280605ac5408acd030a2e8c73e88512c8a58c20b5c5fb0ae21a04556868513b2464c246801b005600a4011810902d606c4aef93b71f7e3ebc3cd843f03ea022c55785a10f423f2455b8871272d050e2fd85710d0a27648c9801b0056068c340824d004602ac54181b1276e050c0fa8aa295072b245408acd01062a0a454c7a1109a22a2541c1851dd50f4e1e98569acea2baa1e9cac107a61a045418569158e093a534d40315fd15a600d92c3005649ec0d186810ad22ab457c86b90d662afc3dc8db12d0e276c4ee8929124229a42b78ffb20ea1e84b258a7e94d329ec5348b6e9b63596455b8aaf0f4241d255fd27b0d022ab4545968713b627744948921157e29a457d4abf94fe29f48de88cf14e529a62f781f50362084c0c292f503a20334a69456995064b0c5608af9003600ac5408abf079e29a493d8acd034606145d19403159215a47fd4ba395a62be435c86b30f72593c5674abf95062b0455f8ac7879a2b0255fca810d022b1c12781bf2852109455f4ac1a5861a0457c801b005600a40118aad15822e8cb2c8ab70112114c4268ab3110a06ac2fb969097472b043408aad25862be491a8b81165a4fa49978ba30bee27646d8948f16bd48d656081f525862c2c9088ae695831a0455692c315062be400d802b0052008c5408ad31582213491a8ac715a24a044678acea5031e849a28a4722a647843418a69291e2b2291ac84d08924a04a478ac90bee48d456852c39506525c55c5281950229a493d81b527ca2b3293dc48d003600ac303866d240a5934336928099b307d493d8219258606b466c8a6ca92f23043408aad118a2be4480955f15e62a2c5738aff229a15bcaec4a8395f22a0cb2491e315ce5a3454586b90d7a1acc3559653292e2c12b29cb530476488453f81ad2c96282aa4bc84d110a2bcc11d8a6b23c227648f988a9292e594ab46d68d15155a4655185fb291e299ab46c42d2cf92a0e35c86b315065a3442887bd24155a3e0c2941ead1b2a0c11f968b8d02236a541c48d1c4608fc5418aa12a7e2d3a541c48d1c462a0cb44c42d085234e2b43d1e11b612a0e559842b15055a1653e8db114da29fc4ec91f3295d592e0c1964b163d58be24684910cd614da93ac33d074105ae0d881090ae205ac93a45c38cb607d42b8810902d6170cb1756838052008cb40c12524d159fe309848d091e02a4278502595f21ae435987b917021e84812567d8d721af435986ab160959ee29a85372cf303c43c8567782fa06146f38b70aceb2a2c35c86bd0d661aac2108b0490332aa45ce8b59010620627fcc1851ff159ce08484db14b559c65b98815170159be5b7881516f559b640a8b5e96fb525c5be566ba1860b948435669864211d2b33c273056d59960d79379270d566e0da959aacc3123400d849100525982711c0f11c45598e1208799169e49bc5a3543fa91a50fca5156618cd614d4b308536ab971234247860b2b9559863c580f4acbf049411b565d879a2cb2b2dca7d01062d7a82fd00520bd592e246817d030a592c5b956598ad215bc5519403155d52462b48a5a81a752440695653919e2bfa556d653155a199c5bb56538cb2594ab2bc241243923464688af2acab2d141248a5c9b6336c43448a750ade500c53d56538cb62acab28c1bb19b1593e3d08ffeac9b20c40d0564b8c0e20c42de564990a2482c4608900ac8f18242dc4e1f8cfe081c70f56459202557aa4fc669293d570e40594618c125182ad4d5a92b85215642a867f038e531ab21c6470c8217aab20c09b02cd53a63c494e883d31b2426d81e8ac7f08a4a964f678832357a4bac8a512ea28e24cdcc6918d61254637454780263d9a270c4bb092a13ec270899b0a8d26b64d6851cac7b07ec2ff849501ae28160c28a04a42b06d4a359215065158ee63b841b18c1508ea1182cd0d6e0d92a67c7a12c1549ce0da844924e611d2a61c449036a48fca5a891ca4e7530c4c14981864211244879272924706d44238449299e260423a490b89ee13cc250890a89c7020c38f8585246228a451589a11246138aae7c17d2b9d58e63268534a8cf165c9eb85cca8c306742de4a3f90620632487d1f3135e1e842b9946681bb28fc06e48198ace243a407c9a70a410cde40c880f066d27060c289c0a3a719842ff91d30b49489e2ff9226a62704242b684bb03624c4c91f532793f64c9a8bfc08322fd4eae340851287670ecc9d5440d8b3a5182202c405081958de05c95e4ac6b14342ad438990020e229a6c047269958ce05c912eac63008c01581cb298d58be10b89d90b8e1a12b16c5fb1479) (ReplayFast.packedGroup 6 0x35c5fb48498bf2507c52b47e78ae2158c52e461981b202042fc8af9149e186453c881514f918662b8880b0b6e29f45338a770cb213ec3b780d713b6228c83140d98ad2020443186190c0a1954535860508b2123401580d923c61b06199838f0b721f9c92d4333891a16f4902838124b50366040860508b2081c2fc8af9091a006c0158029004608fcb4186c1071e379c2dc80f70ca6496c343838713b627744d489d5257602245968a57164e15c427d80d701b22fd42908ad91ace1da419983168d8318142cf84cd0bf2123400d802b0052008c2db85bd240a03dc31d86531ce21a1c4ed89dd1352275495d8089165a295c59389b701ae546c7b94655891a006c01581a12a6a16f230cc56901022be45358619047e1714b41861c8b8b02042fc85c5228a2774b4189d525762a6230cc5f923c6187432a85c50c322a6452988470ae250aa30ecb291c0a2aa230cd2210bb6116492791e30bf2123424786550b8a2a64423942b0ade158c27884ef155e2a940a48a148b970204533865b15f208fc52785712d064e0c53645c5830a338a045cab90ad2022c04088632ae9152e5b98b81156e4fb453f4497acda2d62241c497249d022e44b8e1f0ca602042fc848d0d0e27644ee89af13aa2484241854b011618745598a990c42550ca718a672b862a4a045c8971c3e194c04085f90d0e27644d7854b090627744ea801b005600a40118ab315323c54045454b912e387c340867f038e2174a63861d0c3219ba241c8971c3e194c04085f90d0e27644d786810cfe152c0e3926926a2217430c81010f36531c33786050905152e2e285cb08ca081c01480230a9629f22e5c5c508ca081c0148023085a172a2e2c5c5112e387c32980810bf21a1c4ee892113aa27644d7848d15f618745738621a5762894a0f461d912e387c3368465040e17642ed8605241608dc3cd81010905171644b8e1f0ca602042fc868713ba24844ed87290d02167c33786190b8a4db492b8b2c8c330204431848d0d8200a401192692332237c71181248b97152c53945c5912e387c32980810bf21a1c4ee89d50b8629f47498a6c8b87119410380290046152e0dd94852cbd14065ac8aa3164a4db453a448395f22d5ca13854b09762d521e9d29f2cf258ba0fec5670ac2296a0d5d61920b1050e4c08b2c81030204580968d11a22bf2083c143167d0376306965681032c0406e80810ad2592458540818ad22c04040810701ba2bdc57c85630cae13ec1e981fd109a340c42683d30ac6195c33987a10a0217ec0da86850356276431489cb0976120a280c5010bee158c32b868513b226bc6f4810125aa29aa280ca6b291e2bd20fec56303fa2b9a1e9c56303fa10fc2808ae708920f4a280c5630cae493c89b8a6b020217ec34289d9135e57a46f487a1090729a457a43d3847e2bca0fec67f091a006c0158855078e06fc303861115ca06845358a8b15f62bd40c1901c820b158c32b85c50b961a149bc91c081bb020457b967515d62c0408383d315fe041455c812d118a214457c89012abe4e5c21f8b090ee6158c32b84fb090a1a245fa89d913b6464c4d48cd90a362bcc5258ae7007a10aca6a8619021a042c0fe80dc820b2bfc58586bd0d561ae43598af9020a2c121e9cb01119e05beb468af282d710b4545410781022c0457c8a5502d6041c0b788c1161505be2b88ab90c42112c4678af2820f0f4c011802902462be452a85712cea1ae4355878f02de5a2c4288897020e3fbc2418acf16ce195c9b844838ae2120c310861d087e553a241cacb0ee62b421e9c0230052048c57c8a550d721acc46287b907a604245658acf15a6041456843d38ae252647f8416f8d561ae43c78b35167e2b1459d81090ee63fba0b5cb01010259f42b4816b0d0205bc1e9964911b50f4e0148023150105be0b7816b0cb22be452a857100361ae401486b307a623143dc80f70a022d9c53b8b6b25821e844ec95e91f46120c09890f28a032bfc32c810517ea035c55b43d387a605ac57c8b4516960414b248b5287a705bc340847104a905be0b586812ca208ec46d416b919e2bcc57c967514aa233c0b586590ae2230434489d92d06277449091f3091a123c0b796850bf60f4c59781b5247e075c5b0807b0e7e184427a43d38ae2196434489d923e652bc573416f9182081c33f86150376531c42081bb0052008c0928237087e4b94585416b9666050e2168a9c820b195ca3e408196020f4c52a8af916020f4c3408081020a050c0b7850104a205ac55b85c3119e2df20b5c3d302861a04082850104a2233c57c816b0c3914060828ab882df23141284143820a2be40a181ad020e15c43408ab9155a4bcc545414395f20414083802307a600a40918e730c2a21d4a63410782122ae2082c56915f22c24b288b0b0476185442a8571003600ac0148023020a02242168b22820b22143408aad0d1227648f991e9154210cc1ee8b14810329ac580808107a6008c2b4814300525a042fd8af90ae21a04556868513ba248400d802b24f6068c1e98023015604140da8afb020e48fc551410793ba2484b474105803600ac0148023164a02245948083030a3bba040cb01028617ec57c85710d021234247861128062154556927b0d0a27744908081155e359c54181b52bb60742040c5fb15f215c458086810ad2050ca01861110aa)))) (q (q (ReplayFast.packedGroup 6 0x42c1eb808101122a2c06c81f5020e04340458b77165648445bc410d8782042eb3e843315c9041e2b4810711925912083c56908b6225c57c808101122a2c06c810709a212345358601036223245ba8d6713d2042c4ee880b14162754490817d0c4216fc2ec86050cda22fc5ae8b5726ea2d9a085ce0515cd041e26880d9020e042c04088630c0a19541b580608217022410a824d004600a409187c50102218c57c848d003602aca98810b1dfe41c47e0967320cd042e3e28af90ade2a3a083cb1d0ad2041c22d88a701b202043e28089151611c4b3a8af9048e1b0442e8afd0ade196c50d89e913ba24844ec91930cb617e424285cf108e57e49d6845714da293489d9279021a042c4bd803302fe239a123c71f15e9041e06c80810f8a4a5206cc6bd0d56020443180d9106e123441a838f2919036624694a30112085457c86b900521acc01180d911a65284091810716f6298408488cb0c322e043dc82471371041e46583d301022be40448a8b01b2041c40a8023042a00a443188d32942048c30586790d721af435986ab10c21ee4b188247256e3f2483f834b0f1e042483e877314bd0f4e0408af901122a2c06c8107102a008c10a802911a6528409186b90d66232c1e587b907a6298c4968a7e87a720541e98a4f1382297a1e9c109125a3fd43d08a7a820f234ca50848d294607d45b88b6f173a15cc0838b2911960f2c5b98a790a9253fa083c1f507a5036624694a301122a2c0fa808115f203641e5810716e22ca41e9d21111962dca083ca8b15f2020404480d9079619cc2c885f3020e12ec1e98b2d108e06dc2e889332282232c5c043d3810202245458af901b2205412388cb11a62be435c86b30f72526483f410783ea2d7c59288cb24222d8206cc48d2946006c01581a301b229d424b8b59030a24b4800824914b5036624694a30a0203644698c23003600ac0d188632cde54c438f856b020e2d9453c81b103fa45fc5ce41fd8d721aac1e94107902a29f40c281071ffa092453040d980361234a51802b034611c443184910d721aac06c85c50cd6234ca9885cb0b8659ec0fe45cb94fa2dec0c2871f2051171600d848d294600ac0d18a77030a24b4b2a90008b87006c24694a30056068c43195310b8629ec0d88185259a408426d90288b871c7c89140d9891a528c43188d316de54c438f80d88a031234a518c230ac214042e18a791032092483b45c38ac2006c24694a30056068c24a93a920de408406b8249030a293a280c511003600ac0d1848d0b86205424a850114fa09247fc45c38a22218c35c86ab16e229e440c824911a61e3cb37953124a90d2e5b387a116d5041e2b6935e81b315ac891408b95ce2ea45854089811259d4040834b153a29bc59f808b27da2cda045d67501122be4040834b01162ce40838b41153a29bc300848d2946202c21693bd16661e8406c41079196041a044c5c3157200a4011808923c61714934450194fa29845598b7116d22d7cb2d8567097612548e940899572081c01480230112172c2804619803600ac0d18af914fa29845598b7b16e215cc0c290248a9720549de45018112152cb46808115720d2c4318a73169e2c8c5508a591696211c9379469168e2d0c334946711ad02262a5968d15f259d40408ab90696140404485e90bb64874a5089012416526430c8b4f168a2d2c47b8b428c33218c35e86ab0c3220d41ea8b1720fd152eb46808115720d2c2a588c711a629cc5508fd72cc5152e57c808115720d2c10385010bb659d4044968d243a00a401195cb0a96172e0928c008a97006c01180ab005203dc5398b45154229647698b42828752341c794a2811306b412082270b96022444b868f1c3d02260448a7d085a299a044c48d028602242a58b2f291a528c42395c08113006c01580290046187421680888c3b21142138449295e44e452141438036008c5308b2d1702050c2248b7b2b9602ac4f08b5e8b97090c2468a73169e2c8c550884724862d1ca4695c12945140655c8029004614042329233263e171612081248a032ae41a5867f0102218ca9985ed0c16180cb4685012442452c5a78b4716a610fc95645018482090c52c8a73169e2c8c5a38b431542020c0da92cc83fb15ac0fe856d14ba598452f434b957219fc040886303760d2c28085c30c1e4a74a9945c381162bf2280cab90b860d2e55c808b2cea2ce4b3a80810696041e0838b32869706ec33f860f298e218c35e86b311960f2c43040d991a62cea045cab9011659d406c823b15d50366b3a80d915d50cce42381b51395036606c80810bf21a0457c8029004611643f3823f0666172c1a589d913ba24840929269263e171428081ad0bd21874040967111921b0230ec4bb0bf219cc42289cb0b222bea2e5c5712921171619987e7047e02042e585c50c390cce3f3823f0052008cb4087e7047e11640408863091a00a40118125263e176c1994849a40a0e442dc47e7a3c60204431861907aa5482360c08110c61ae4359956d11a9186691085db23c61164246833380561b0432a40d98102218c2b4845901b2202c30c823f2442176c42483330fcd21261ea8b168fcf181432a46198c3203644058569010217e457c848d003600ac01480232d06134430285b70b7a48140be86530fce1a144ed89dd1352275449088490c4202245968b2709f6) (q (ReplayFast.packedGroup 6 0xd42398eb5121e3afca098949127a257c89988ed06d61b1441d8ec0921f1fa445d93ab11b91df69ae877c8b33166c2cc86d9278124363aa87bc91c71c8c416c4dd1d71209602e8135010d1ea62cb8051208e133475c814100011df61a18e768d671acc74847458fda22ec46b46b9808a16642ce80b9235d1ace2cb859d03c6068a355c5ef1d560b8c75045ef85e60b7475e45d58ba61752083c137020d168e98089d8820f145c08345898df64ee44bf87a8821f4ee44a6890d021d15262a482f705c63de22a4cf9105c2431a23cc1e50319096e2168d9283df08a40a98479049607bc1e7846e83df11e40a9822904a21a3c125860f03de22e412d867b0c8a1df212dc1531176589c0f788b5091a22ec0a982290aae191412d45018d4a1a9c3dd44e58be24942246c67b0bba15443284443818604821fdce27092a38f21f1c01f004a048212dc25b0a1a048212dc06f00e61a4412d43cb8f7627ac471425b8cf622e42f5423b899a4ec20fec74f2826471c12d41bf87fa0fea0b7c031027a021a083c6cf09b2263c4dd8588801b2164006402b840e4eea00dc02b15fa006c35c86bd0d661aac083816f1602500c57a8583037e29520b7c6b90d7a1acc355816f1609041e35c86bd0d661aac582801b09fa2c2c0158afd020e2bcc040848f0922155c3cd81fd1602500c57a8daf13b247cca578ae7078e109c57241fd8cb217e4a1d9328820f041c35c86bd0d661aac0dfcb0501021244247855902362ae400d84fd1616155c3cd810100562bf4442816f1602500c57a85f71516503497a89d90b9e518a0b7c02b15fa006c27e8b0b0102124424785570f3617e49948a4722a650345454107803613f45858081091e12442ab879b00562bf40838af528062c042fc8b092b02051e8fa9328820f29540158afd003613f45858081091e12442ab879b2bba276446791f316124ca4580402b80362334040801b118e2c2c5808845091e12442ab879b0d562c2444293291482290c39491db13aa00ac57d88150cbe22943b4929f0be6219457b871300464f7457a402b8102006c4638b0b1602123c24885570f362c249948a431242275424694a3291a527c405817d268629aa011c8150b45006e24684910d721acc3558aff003620b40158af7253e19ac29b8023256e230c57a874511962c0438f81fd0f22260418490568047020400d802b15ee1234248866b0a6e123c2ab915d105a19ec2cc802302962aec4598650805700ac57f8b090ee614444c6801a805720b4461801b80360204248848f020e00ac55c4107828e2bcc00d8aff15fa0204248848f02de2bd42c081bf15ee17bc2ac8a8b15d604042218106837f1aac35c8aff15fa2c2400d816f15ea16046d789df142614443b9878f01021234248848f0ab2155c83991130f36053c3ed84db1e7905be0408491037d051e00d8afd010212440a38ab902de06fe986948f020229ac2fd81b125ea2a2a0b7cafd15ea2bfc2c0814715720204248848f0ab22a2c080890f036206dc53583cb15cd051e00d80810922123c015c11b0ab1006e57f808109221ae424786b30d56006c57b8557104a1eea00dc16f0a921acc35c8aff15fa26dc57a850113ba27544f0810113721eec585801b16022114918401b95fa295457a850113ca244c54589dd12424a4c4ed872913b247cc2c3801b0056008c0a381bf14d602ac93d808315f6068c0c2886f1de21f3c27241bf810219ec0df823b15ce4a345754147828e0f8c53549b982de27040b78a8b15fa2c241ef89b893c3123c04084910ab127064628b00904b2c246ea8773104926de0b78afd15162c244db8b012cfe26e653594bb00c126de040848d0c221d0c51b45ef81021244247855902362ae435986ab0d722bf42ab87bb02021234584967b151618f43368afb0bde10cc97a8ae5036e4c24573498d96022bfc040848f0922155c35986ab1baa2bdc4c694a10e8a463457a498d95ee2a2c00d802914aa03dc2bf80d71f412096040879b14aa2bf42c386ab0d7a19644c689df14261ecc246801b0056123c3ee87db13021c4c4628b01104a2bd4a4984ef0c0a20d457d81a329a126363448afc93032bcc57f832114a911365c9844c802300fc00844ff847e13fa4bdc0392bd924b601b898c921f196c97946158cbe18521e0c04307812406300941e91ef030cb1f46d38da64f7a24cc043093116962fa85a48d9f1b3c80c48e786e65102468c42925210b9e1738e4e892f1b5c24b48a9860247da43ac37528fd21ce03d8d3490e30524a97486f8bea36e2345c3770d152156285960e90971ff4439454989221522416d49b0101154e322855290330324aab47e78cda20b227ed3d50101122e24584fc8f73225caad47b58f6a56ea360c5f32749188644b8df88c3b198c97b4619908a52d230ac5f328b1172e300923a8b8b06dc9e445c3841653822dfc65d25d915a6078886e8a93561404045018bee53c224dc6692a45125e021849a890b07ac15b445b8afa2a321ebc04527310f4e44c937e87831b5c61b826c8697183c30a88de849b01448d385311bca4ec2123d4011acd05ae33695c68247098c00a802901862f0204fc613013e07c2086c4cd0995042e68d8d17102a3462083c65b23d5036691985e92415022e22c811b249d022612094b881031ae435e86b30d562c140b58af31516) (ReplayFast.packedGroup 6 0x69e3e2950882df00fc75881a71d7a0bb40008ea102de021a0d3c0df1d0200e404380011d42192432385970616469c75b837f071a0aa41558eb308163b0472c8ebb03661b4c2d084db23be385a0b7c2731a7100e601c80df8b2e134201cc08700023a8413c85970b3a037c0d180011d420aa42cb80011d423a043248e670422021c1bf8eb30c8e102c1c68ec102de3adc9bd85110ff605b412e8039007e3ac4175836b1cb204ec07289051206258c15e834907d60e5475a81a706863a420d3c03f1d62399c72c813b1cee017405788e102c229420b7c5a10da6329c20a8cb681bf00fc7588e6705d6021c1b580011d42192432385e10ba6073406f8e81007208441bf838d078a3acc2058ec102da44d43fd89171232249448382bd172a0fac73b8eb511a20d0c0f840df80023a841c580878b3a166c3238649010e102c1b283a70811021e01f8eb10b3616741b38eb3010e3ad423983eb034e39640008ea10b2e0aac75d81b3105a13447054087810e0e540b783af1d5e399c01f8eb100023a8415582a91d76396409d803101bd05be0d38e5900023a844358ebd072a00fc75882ab075e3aec75787d50d8e20b402f86f724720a2a043c59b0b3a0d9c75980011d42165c0438e67009e099c1b783711d0205bc7604267810e399c0d380011d420aac72c803f1d620004750886b1d7a0bb475d882d036634fc13b883d1ba6228c76041b38bba174c27b41a780020aa4750408780023a8404382a91cb1021e0008ea1010e0a4c7574087806200fc758813b010d05be0d383e516d9021e03d80011d42165c2ee85d302de134404384f72371021e75d86f700be3adc26d808711f63a441d8877c82df00041558ea081bf017c0008ea10b2e0a2c4a688ff010e133426d91b91d6d00fe00082a31d410006000816f1d01000600081b31cee00fc06f8ebb08fa24ec1d892ef0b1506ce000826f04ce17742e9854d03663a440f5858d061a011426a934e8b1b0abc00041b3800200fc157800108fa06cc2c5c29f1d5d15360a8814906190c4602595968367037c75d86f70002012c4a289d312760ec413782670b2e3ac49ae8e77062212d426681b30fb23ae2188c6ad0dc61ae418841b38d9a1bdc391416f8002011c35940df856a000606f800105623ac206fcebb1d72037c72c803508fa25144e980011d6209bc09e8e6706123af4af8887a81bf396401a80011d6211f44a188ff1d721374043805f10f5000672c803504de0b4c23e893d12b63ae40a080011d7e1f4419340019cb23ae40a0803508fa25144e98943137a23fc72b858f01be3aec36687d909ba15343918727104a021c00085fb0dee1bd43798e7703663abc4e58719144224744ec83a9228e51ac8f09581228a287475940df9cb23ae40a0803508fa250c47f85970dfe037c2cc826100323abc02f8087099a13648238eb681bf396475c8141006a11f449e895b128623fc8c8831901be09bc16982670b2e17742e98ebd06221b3c3eb8eb706561b7402887a908e212d4a5f81cd01e2095474840df82de3964758803508fa25144e98943137a23fc484893b07621a0413782d31cae19142c785970c6e3ae40a0854d1d7621f42c584cd09b23adc36e9047095e0144288853b1cce1fbca9c80df0dde1c1400282891d5d162e0a0803508fa250c47f808700be0a84757454d828200d436687d909ba209439187270b16021c000858d0de21bd4379860109f606cc2e889b30a9905be72c803504de0ac414c847d1d763abc4a1894500be23fc4e98eb909ba57c40b78ebd0612399a23ec26f05a644cc4af86d50d9a0dac760883b1d750dce37f859884df17bc36a86c5121e396401a82b11d76239c1b9826f128a274c47186c505323abc1588ebb121e39642f786d5006a0dcc137894311fe017c23e833b025a20b404348e38f8a238a487c2af0d89239e37b887b85323aba345c4db125911f623e86c48bdf17bc36287f31d8217bc2cb887915a911f623e8e908bdf17bc345483b8b36165c36d887b10751a2e75e8ec10d8a239c1c78e81007e1a2c4a0891927560c6423f8d2906d63b041c783831d66191c324840b121e3a040b6891306d6062c8ef83d917b5244e0e68e9102b20952487ce8102da399c108897b18ae0fac9d58c5f23f24512473c8791d7a1b442cd859710761b6c3738eb700863aec3629133055e0a6449d8e592c423aba468c1eb1d211b163628eb086e7165c1b5837306fa3acc74095d5079e0692362c6490c8e166c2cb859d05ca1b1475d86cd09a234a42398eb5121e09ac4a0834d11a2218c1e8887907b60d947608eb30816239c20a8d3c91a30b942cb84d11a5211cc75a89131d7e22ec4688ec11a72235c45187e51d79234617285970d8a3aec2688d2908e63ad4366890f04d6250448c893b124a395c32486470b3617742e9880b1a7220d441c84150dce0e3c1c18eb709aa3a04759840b008635144688d4a92271b1475d86cd05ca165c2688d2908e63ad4487826b128a274c4a089191276249472b86490c8e1f3c37892770e42244c4a4880b071e0e0c7408eb3081600fc468c16d1a72234420a9135031e278c96c92fa9293165c7608d39085a205462e49138b2e35044898ec1102a34e2489c5971071243e2ce836b06da0de47598ec1074e376a362c2e50b36165c43e82a11d5e0ad42688e591a52))) (q (ReplayFast.packedGroup 6 0x225c1038d2709fa3ba401582c105860d4c1aa88f10913349c24487350cb912b6aaf87e90fca1ecc9348207112e217433e859707a6480413b82b70dda129c25184ad295216ac59d4405a2e2101436147e785b21f9a5abc2450f312afe55f94ae96ab1584982419b833605aa5a9c43319e52a2e2248a8a969f57f46a44b4d8c0e20c499147e78b2e1f9c3368b4ba2e24bfa344c5630d1251425a3c7090bd5209e3368826968b10b421283db1abd2d0e2cb95a123b11a269bc8688968345e47744b3f90fa0ada57ac77315e92cf63c28c829677020433f826125d20eca59cd1d70f212c0607881130a120b048b345f196021a4a270c5f10ac2138254cce23256e2a624c2c66b1309023608b8245037647ec6988081011a00b40cc8a7a966f11c446c407d8c2601f259ac649046d1e9600d802c8f471e8c3d289f0966710b46d04b31909a453a1dcc66b07712cbe216842507b2357a596c7b322b12cae2f88d9496531e349814b27847a4a8a214c42927552c9625d8561254d2c8e33592ae963f10b46cf4b1d90ba225c23188d0962b1fb458a4b178cc248f48e285a4962b0364585815304a92c2e90584650bd24c7a57ec6b115f92c262168d9c960b10b45cf4b018c7a08ba57fc4131ae12bf635b87bc95f710b46b44af98236468257bc7092ba119be33794a895eb15ec3ee49138826244a579c42d19f52bae2168be895cf4ebc08f802c95cb1ecc08d916c8c4f19cc30094530ada12ec48e89af0c4e0cca56cc5d313212b563c587f695a710546b7448388ca120a568c2412466176c90e4acf8d02237a566c0c50bd52b2e10a824b03e52b266c9842d158f13446bc4ac58a161d9a560c68111a91c5e38b830e957f291c8a993369573006c6d64ab789821f0a559c01327fd2ac63ea9070955f1ad435d87bc88b7035c22d4aad85f603ea245c6f909152aa6325864d080d2a9631d864b0a6d2a8e02280aa95431e04ad84a9d9aae109c6c94a99a37215a2549c56f2bd1168e26885a2951f214445f45a38b4631ba546c0e9250d168e6c9842d1af11226a3a82b6811708fc0454447888e06dc24485a313d12a2e89e91e895072a0c17982f71edd2a0e7d382f121612a0618b830d2b42546253fc819037d117622e8dac94fb46ec4244a338f422214331877309f6582c4d38a332a7929ee307823d037607c24c8c66b24c9031603985dd0ca2123406244979322125a53cca7915362cf42168b3094f329e45588413169929e620a8421153d29be37a8a6e94ef19fc1b283612baa201c9bb4a7586ca265240dc7b110351bd6abd8dc0830f1bd40c38bc294e729bc2178431197d29be6db8dcb084231fa536c5751b5129ae4f0833911e205924c4c5fb131129a631e840a94cf211c50d4a6394c60b945d24a63a12a0bac7b94a618b2e378454b4a55acd60b7452a4a5f8ffa21824fcc05f0dee27e252ec2dd1e2d296e2eb85d90e21296631c863d0195295e7c582e121812956b3582d7211d294e52982dd05ca410a529d02d05ae40aa248c48f0922155c0404a5194a2294c16b82ed2115294e84982e32109294617282f32991293e1aa9520949b0d4c56d4a0b817a282a525c557144b4c549e585588cbb1cb436144e58cba13924f6c0430dae27b250ed0cb05d60b5c7c345498a920b5c17682eb1f05282e02280fc86bb1afc42c802d06ba2022500d619209d279608d855a93830b24a5680c7045d26f69939204937705e410644e78eaa1f8c27349b9804a005c07a49b7808e06821b1c36306c21adc01282ce936713ec2df498f8632050409a95d6931b41e483584d720e52606352931692f7211c8c0494d804a2d6a2afc11d0abd252e201942d081123be82f900507da4112475c355101121d6336860724090966349860d11ad05fe4238e0511e605fc2ca805d11d623bc8df894d10ea09641d049498e5221ba4a3c42719e524b62198d70922f1124a1c4913885a35c2124c2490f311f7e38f85850fbd243e3e487d120b1241e16693cb0596082c32849038596170c16648fba4d6379a474d4a323460632015c46500551dee3e3877a91cf030c09248e391c604e40a08ede91c73be409b8fba91c3415477f813b1ebd1fae3f584f691a31fb445f41fd81620b7c0fe40318062251a43dc14d18710d5e1ab8808907b19b4932483b8c0e17aa416c66d255d20962168d5e8f53192c31d93d30d251df641992088e4f004c9a547058f1603c429d46f58312060c60c46d3802a4c72362c6e92a511666362859908421b4a379ca01077d1b4e44b8d4f0b3210cc362c6d30d891bbe2fc88170dab4d5ca7146d398c2106c2cc46cf83ca2652362c89718c9061e0c38cb68b33166463b46b38dba1b6c90245999abe225c2cc45ef8832384a2ccc4191ae1163e30188e88b1b1c24265458b8c1223a22a6c0711cb5135643c883888fb09dc186830f0f1a03da1dcc505267a4aba1a4c59b0b2e20d21a1c13f06810a2e2cd859d07ea09be1d3836884cf11cc21c416f87d2461a06fc94b25dd021e1dc92d0807f1b5413840398452053c125400180023a84043838b0072021c0008ea10c92191c2cb8e8102de00fc215841506fe0e342058ec111463af418591a71a8e168475b403f82de037c7408039010e00fc75880011d421924323859704e634a4176841f1d7a469c75b837f071a102c76085a11c1d) (q (ReplayFast.packedGroup 6 0x34522a2c4fb0f4215942a249139c1e384440a8e128a8b19d44cc89b1148258242a248a183424b8ca8e433b85a60cea421c0452c2d20661698818904b08fc8f146098c124ac4993961a9033368ca2195a12361142e304850b24110dd61ba839e8ee30cd407881628df7114c9a3465d81063cea30ccd7d0f4235da2d6d17116dd162e0468d8089fb1594519442d923e489a212c9391485104e0468d7c876702346a843a397c20236b448b45011a11c446f83a3078610b421283b309fa357c6038cfa876710b47b38d7108260e8c2cc93510f6602043f4842d084a27a44ed872913ba197432d84fd039a023423891e307660954564962b030a4a0c2d289890926136c4e7442587460f0c21243b388c62c7442e81c724d2478c12a81170226053c1d9892b077d12261398331056d0e8e57d858b0b5a27a44ee892113b2464c20984fd0cba07340468b4508e238148a68595101601ec21683a3087e006c4898cfb112e52ac774820711be0b0c4448b1509110e8e27e89e913ba248432e859500f618044ea92890e2606d442389d912d22d741d183190506599a2c5c5ad0b1627a44ee892109fa19743008a3d1049162e2c58d688b67532c39a8af3117d16beafb8d4e8b5b10b40468d9a89fb2cbc575406580ce019430c44e38df60a244bf87a681f703ec3368842884b10940468d58899f16ec8dd44ad8f422a4a23ac43317d110a619a958c882702345a28b36876749a4089889708c6081c69381c72ac6217433e84fd066a165c256841316d616b42d98d1f0765104e2cb8e2317f616bc2548b3a838b120c91980d9038a1ecc47343378dde2f4212dc0a922b5086633086651b0d031611e8c9c811b2cbc5a2808d114e11c446b842d084a10a43e2865d08ea2b242f9842d011a2114212841316062c1c5f48d6908924db4a2b81b51032247447c8619162e290c4b48a2d261e38eca4e886d111e1bec2678336811b244c32e8219011a11c49f78770811b10942168219011a4a741e28d0a811b086421680c5084a11c40468b2719f502365dc8d2116fe37bc0468d2e8433138c32e842d04b611d410c8be924ba0f0c450421983ea10b412d957d1bbe0864499892117d219742f9818524f1138e21680c5084a138c548918f19f52a461e18ba689c72a44271842d018a2e7c5f48d69085a33ec32e884704b64db447c8a2d299a1c4c0da8b17092610b412092330bb6179c2778d9d2a923612548c4e316d91dc60628b0489c710b44638da0811b325c04640c5818a10b40968a951b41031621680c5084a2a44214c3c31abd031612d8b33085a244c67d812d118e1dc44638207112e11946938b27025a109423a867908520f0c0e3885d23c649a48cc8bf9034a37ac348868f018a06142f586451d063a1c77482fd05f615fc29d8dd88853231c103889708ca349c5938ee9005636746b4842905820b0c096865d084a211c6af835506a62fa427181b5162e006c6c2849327e6182c9e1951311ce00b498f80a1233d2dc6550853484b711d412d4b6fa83210225b4c6030cd2481447491bb0dba0ada248c49125092d9e07491ac8deb55e437a477b8d8e1dea083c037020d2d7692f865c91d700d434e4899913223aa1ebc14907ad0d26370834896b30e1ca7d48f7829e23da2d2c6610b490b9e36682e69613134465b419b8c12066a2a9c63f0aa527a64f4865c95e71ebc3d587b301021b0a495c129228520660da91388bc7167c93841b98bc606e2199c60106651bce2fb96648c631584915447588ea1e6230fc6690c060c5c18785c1817a56622c5c4271a99147642f8b0888eb2cbc23a450b9002162a23ac91308ea2bac40c85c115e511d6ab783c3085a35a410382410cba2064575842d0a1619a430184491272260c4958a43135611d48f486310c3e18b44418e1f283a2e7c3798d8b01ae499c0be948d031a124c405851d02824bea379c8450c0211c437993d71b1e361425d94c2903310b440c8da0880b081c33486030cf2165c1a781c708c21504202889906a1170632e860103ea4cd4225880b1a561702584c5e510b24cb257fc60129851bceaaa864f040e2d7412545898a861622202c40510be1bca566c20b0a1248b240cc8c70a172c24285823d048a10b440c8acd06422a4467d4acd97222eac3b88c5a9523316c6b44819879e142e2168aff16da11c45b3812d0496081c33486030cf2165c32e8863112e11943288e1f1a4e2a4440c850b0a1a2b345ac8013033e55643be882b24964ecc9054b598cf219a42cb86510a1a142c30192a525d2047c9358b58959b218c2cb86790cd22dac5b44819840e225c23288189523092c5488acc96db11c48ea865c96cf2d9c5824a9188ca081c44b86690b2e2a449328b4e96d7081c44b92692952557a566c24b159a2da6a05802a959b225c10386690c0619e42cb926910ba071c5664b6784822d9c2168be90cd2180c32e89391266453467d4b67aade0f0c57d48198cd2165c33c8651103210225b2c17d2a8a1472548c6790cd2165c10388970ca2141c28484651a4e387c301816b25d200b498f807322f62a44419958896c30d4c601416b833e05aa5afc991098e0b625aec6690b2e14144c88d9104122a3490d82d8958b1eb41618ac496b719ec42f933096ab13ec5aa4b598b2e03143be93cc963f0f4c2d785ea8cbb2d1458f45ab88ca) (ReplayFast.packedGroup 6 0x27644d79427181e108461a4617981a106c617445d88ba15ec618445d985615bc61440efac2602040e3940508ba342408b864d0c9208fc686867f151a03bc62c85eb2436185a6b1c5fb23c235364ee89211a9908ce11981c51ac60eca6b3c08d1c7252ec71b4d63811a356e2198d808b5f07141d94233838a08fc23a82330b5e4884496c1ad27f516be8f089dd124217ec51e84190b5e358a119c1c5046616bc467924c8b5f20942d78419125916be41285ae97bb07145ee4d4d947a359246ac5dd24c908ce119968a895b160438f8a1a879b47844ee89210bf628f420c8df5297637da119c23f038a11d42fd91e113b2277449083cd040e1164412808b244208cc0d6810111aa28f46ad81011ac212b46aa48d5a3c227646b393fb1b6a12b46d543cd88ea1a0446a83cd038a35348f089dd124217ec51e8d4f243e10846f74d4d838a353420c8d6288eb071423a8bdc9297508c4a54c09811a30242108c1c959f02347218e1090cb023470584211c4d16ae0468e0d1c61071656783d50d02384c7748e0f0b5609540e245ab8d02384c1ea8acf1c1e2c5443288970786081c23288890b5538161ed88de959f0f540468acf1ad937ae1398392959f37ac8f089dd124227544ec896907860f6c43283d51c862b3c72b81b51202211c70288f30b2a05f4405871300f638ea72bc08d084237fa721c4211bd138ee2448273050649d41c94e1387b6384a70fc14f04a9385e2108d809c270f54aba4e0f87b60f545674df9886a162a20ec08d083937ae1ea83a2883b10746b6486587aa02346c083d5011a54fa3d1c01b24d51dee3d188a50ef621923d1c813101a1e8a6d0c0d91b423ba26dcc565299d34763358db88c331f1430c4bb193c24a9225bc08d2ad10ba616a84b6845b01bc11640d185d20342562c89b15892d7e2688bb08dfb14c437e417f82fe2402566c0271599123e2478b5e95ef214c57b4acb811e4b222f1c5110bc51a2632b868895331e6454c46bd88e22b2a1aec6bd06b929ce37a8a728b1f19a42c74c318ac630c2677c78b01e22eaa629cc53011a3472674c52f1e7132e619a80ed2c81322e724808d19dd117611f845c989b098c9fa8a0895cf006c907409f8376300c04f8ae6979332e40f98c4c938b0854a6b423582362be42f38234935b271431789ac848f33a45e4824719152ee62cf808d030a2ee2590c601164137a6675808d1c89379666a808d1c71346e721808d19d1314668d808d18a1378e5648cde95f72bec65d4ddba6a64c626e9c06d22b934f632f8d3c9b8301ac0554db9a55e1f9496e406b80d601b48bd4db7918e104a6d8c8cd1afd36be2fa818503a1345e0468c64989702346374bb19a2e02346254b8b976202345c54dad951a14e26d4c6a71bc5186630c8d829b434c549274d95a7421ef26c9c8472555111604684449b1702346354d8594221f826b7c50901d626126acc8cd1a41355e77c905309b6415a6a5c675109a4d24a574d478af248926a2c1f31a8302346214d3fa0ee41740a08f069a7b198c6c34d35811a31e2697c139027e3b42695c13d1e9534860468c749a27023463b4d0b8896310a682c08d1779340e2bc8cca99c7338c2ae4bb5976a38942bc8e2e99e732d45c485671965338e2ad85d70c721a4a66cc15d19f132de0468c689907136c88b4c8198be3d4409e8ff091d700d426e948111d5317e09b812f1f45317662e8f7f026e3d2262ec12f027a3f4a53ac1b10bf64bd249fc017009a29d21dbc755127d0ed61da83b698b71b9418587969557316c5554bf98292580245ec67d117a2fe262dc08d1691315e0e095fe960b00748f645898e9e16224aec32512ba25648d291b316091ba63fe86e898730bfca434c3780265852166c2d30599138e3a484e298330554a2e4c01817a0bfc9fb4bf98ca206fc06387c097eb2e645f6c08d1705104e2098c72945f01ac51740f585a603d25c9c63d2c7127ae9e587bf13d64c545c94bdb8c0e18448dc4bd18c7646725dcc18717dd2eae31e938c975306ec11b4ba784aa08ca4b2c52912c92ade3088fc723ba2ada5d2cd7b174702346384b9f84a256a25cec75d0f752e4e38485588eaf121c3ab4b918dd6015c1988280970314147ca4b7f8bb2434241dc59710752df63b093669007200c4304b7b979e020c66541ed83da077c2f54b798dfe27aa54aca9518e520b68dd882d23712dde33686b296eb26c465f42cb85a60b2a129c1e504a5121e33f848696e71a941ed93c696df4ba411b4b6d8e0e1f0a116c0c3045a04aa5b5c8032c85042696387610c46588a072c10918850386070800301c92c0e26b8b0281a31b440684b5d899a12ca5a2c3af051d2cee5f693e0966f04b40904b338ec22cca1a2c3452892393a1a2c03b06892cce17d93e2965f0bfc6a149578e9a50244ab4b0783d60952582d3f1000644ca0d7cc81035d07a6b0293b503d10ede1db85ea9607145c1e047238dee1c8c4e989568dfb1b8c9b040678dfa019c1444a3394662f1207cc2d301f12beead78cc08883319c632844118c52bae633844598ca111463c4a9598ce0c845c14a93a8ee31e2548c7632bdd28ce5e58bcf29ce2f32084cb83021231b24f4ccd1092a332a4e7c75b0c4603fc16849b1997a205458449998d521adc3c8489d8ec622724c4c08d0cca199c718497f9c8a057468d47a19a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c241ed1210fa21f5c895482f8f9e1f64892450f8d5e2d6c287477b85c63f2a399c73305e60bc47b047339eae0bdc81b41ab83560b5c5004717829e278447846f38de60b9417990588de740b417690368ddf0b8485f46a19eb60b947ab468981864f2c8bb865088bf368c4a98a50870f0e1c22f46859146447a2d2d2b1137914563948929042614542d2466f967a0c5a2e7c5cf1be5195644983508c6b27ec6f083168c4321144238d6a8c2f1804a1745cfa3fe537a2e5c08118ed171e8dc853506162faa2decaa908b6100a2d6c09529ed00b68b882d9005a101c1af85ac8b5f06d49654593912e0b64204454b9cbe5172256c1f5108a22148a843e1908a2054a5892e6867f195ca15423599d60cfc1f08cec8307060c11a83d509591346013801904be098c29280f70f160c3a256c1830959113e2278d0f0b8e50ba267cca11926106c63d44adac763192253c64d0c7a14dc185853487c717cc2a543e1989e090c64f43df8c1652fa19bcc8f191a539c648432d900a547a124c845110a20544ba4243836e114c90c9228805300a400e8015004a11d210ac6631149060ea32821507c2060c63a4215830601841e48c7118c61bbc63b41ada6de24020c1c21507be01841ea83c909a20f8412488cb08662fa40c18d9f1c1233ec121922117fe06b48e5943684930cdc2678060842b11dc1ef821511920cdc03083c907c2234c21981f50b2508560fa8337065a0f7c03083d5079213441f084ad0866164c3018249281619545548be90306367c33486030cf2377c2a082150b2e3824a359511123a202c8c984a7286e063497c864f003e05c41f18b8d1cb6455c9c0934d16d1164e72a8e531c0e30ec229884d0c0220ba256c33700c213442568669099f10cc6cd44ad866e0f7c03083c907c212b440588cb17ca36640c181b1086649844238e06895b225c1ef806107aa0f2426883e1094e17b43018605095a060c21992791ca639347038e5111f228b4aa444ad886630ea19bc3df00c20f241f0833707be01841e483e1180e2f9c26785f90959133e5f3881717d112b6603940d13ba27545f394e317bd0cde04083370bf6020432d868713ba275419b818327f64f9c2e78ce70b96344219bcbd7066e2f52253d3eb15b650ca23ac54129e5117e1c284cf0b79117641594aa88b714d48c5853688ab179445f4235846a35c4219823507aa353a11ac3d508423d9a0d0c4b909dd02060d0808d01023602119d4e9158a08ca040c081046910662198e30879b2edc2198ba08747022c263928a864b11842a0423583420234ad1408187b202020e2c717062d06861ef808081df1f1c8794081811a03bc0d0847523c202042fd8d4c81031a0404080ef04aa478c11a81a18b5e03be23a80ef0bf647844ee8921147a0c946b4843301df071407781a1064b0c9424091e2864b03bc462847500c20f241e6423384ee1b0a077c0ef08ea08cc8f089dd124217ec51e83c91ad108ce0e28d5e81df10cc07781c51ac103be21980ef04660f841d18475038a3574268924d23c227648f99329260e21145708adf00362b8c3e28885040e0fa44ee89d513b6476c2fd82150cb602341ca926908aa04044bc897d12ee275c4ac8435064a354caaa877b1aa90c96046832508b50e8e1f08ac0846710cc04081c5172d03be07784191ae210cc077c1c51abe07142108d4e8117165c41e4081810203bc045808d1ac6117a040c0ef0116071411985990cfe071c233885d26a2501422e91e324d2046c0a584ad0746164c04081010f361a0404688df1ace1f9434484a71c5e52ec71844a78b2e217429c8bfb094e316458f92008b27022c077808d095a0e8c8f089db0e52060c56487331afd12b622e92690236478c0a581010116081c0e282330b324d4423381c710ba5014077867f118218848cc835b095a164c2cb8af71681164e8f089db0e52060c040879b011a069427f86890b4610cc2d28e311a36124c2b785391d0e2bdc59444ff811a10cc71c44ad811a10cc60e445f81160e8a22ec0ef011608d604695b681df07141d9808b84662314464808b01de08d411f83cd125a48ca11ac1c501de08cc0d0c8c5249903be0e2823308be231411f868110ba4dac31a86a1104a3424b09879b01de04040d084190866386c3448e18834306843448dbb084237620d0cddd084236f2045c68517ba0714119845f118a08fc2cc867f0cb61a040d08593040e0364919808b249e349c3cd85db0bc2179c040845d09fe19bc11a8617095a129404d84f08c2f30f4abf8c3e895b185c37988472bf612b461346f3984a1bcc6164617986a30cc610881712f5164e11988c517ba1a140d08617046a27fc6088c130b2652524ffc41917b908d62198c0483430714119845f118a08fc686867f046a068410380d92466176c2f084d10cda45a46ca9432834308fc119845f046a02040e288c51a1a13444ff85b71bce127430295370342011c27891ef0bce08c24ffc68517ba27fc5fe8c3f083630425fec233118a2f7432d8bfd1826164c4bd8c0a97fb2f7411988c50cb62ff434189dd13aa3034aa98c40981b106c5ee4bfd8836309a4ffcc0508362ff2342cbdd038a08cc22f88c5047e19fc34081c710ba4dac31a86a1104a3424b09864901de117426886170d0a18144ff95612ae11a16080879b0cb631642f585ed0d0a) (ReplayFast.packedGroup 6 0x2fec074811302c1032e694864b0672097c33f80cb0bce17a45fd80e9022605848b382951a4a1f943884d258f161b94327864b0c761e0412f8be70595032e3c586e50c96097c0658b6b0fca2792065cd290c9e192c323863b0cfe1ac469280e90226032c11b81bf116a2272694c64b0c76013c693c0570a6d349612f82811a371e9468ac38b06fe300a5b5caa109962daa656c42b082232b2365c6cb09ae1bc4ae24c7383624b2a56ccad9243901866398413030610bc0304c1390be45ea169c2d318250bbe16982ee8d130b4c344463585a6512a03fc63500fd006e00d807e95ab2b5403f466f8cde01fa2d2c2d30b49117e169845e805b00b403f4d11ab2201fa253c4a700fd171e2e3807e89a3134403f4d0fa88e01fa119c23300fd3036606807e8e0b1c1403f41c5838a01fa014c02900fd11d623a807e8307060c03f4d099bd601fa65cccb900fd33a61698ce899f70b4c9ad4cf1ab3e01fa4a5c2d3129533be1698da099db33bc03f484385a6210a56bc2d315ad33ae16991c299cf35bc03f49eb85a627aa505c2d314152f8e1698be2986f0b4c61b499985a62662029c2d300a518261698608999b0b4c99c4b7385a62dca530c2d314c103ee16980fa8ee31dc403f4489891201fa214c42900fd187e30f807e96032c0403f4b29965201fa59cc2d316712a6654c807e83b30b4c0ec4985930a01fa54bc2d3152d072616981c8944b0b4c5124a4b85a6292a663c2d3287d32ae16993f6920f0b4c48349c185a627021ebc2d307ad26e616989b886c70b4c1b1490385a6240a649c2d3240d31ee169948687970f2c03f447d88fa01fa602cc0500fd2d8e5b1807e82230b4c0884c719c4601fa62ac2d32665313e16992b0989b0b4c9e34c4985a657aa620c2d326e524ae495807e987f0b4c9e545698ad201fa3dcc2d30f7130f69a0807e9877569403f4c3585a653d248dc2d312352f565ea807e91fb0b4c47e4c3385a64c52618c2d3232d30be6d3807e985b0b4c9cc4c2b85a652b2614c2d3257d309e169919893270b4c4c94c2585a6350a5fbc2d322ed1e163c2807e86170c2c03f4307860e01fa13ac27500fd09f613e807e85030b4c14042ff85fe01fa182c30500fd0c26184807e86070c0c03f40f381e601fa180c30100fd0be617c807e85fb0bf403f42fb85f601fa161c2c300fd0b16162807e81d703ac03f427384e601fa164c2d305911e0e3c1807e866b0cd403f4331866201fa3c5c78b00fd1e5616987948f2f0b4c3cb40fd85a603f2167c2d3059d0c5e18b807e8f1b1e3403f427784ee01fa3c4c78900fd09fe13f807e861b0c3403f479185a61e42197c32f00fd039e073807e81db03b403f42c1858201fa540cbf710dd206640c8a8100fd03c6078807e95b731cc56d8d9c984358443d24c139092169220bc061082e10c42178cac98233d6c1768f60981f303c17582d71da9303e76b82e11e2d209617190be8793060c41282070791232e3b086c28037006c465402d803600b2119c01b04650e8e00d83a2981b006ca8146a380361a8a413c01b104d11d600d84749817006c626409f8036027a3abc01b0ead121e00d848696df006c5b745b3803616ca5a5c01b1695147600d851c96e3006c5b847e780361f9a566c01b1599101600d84049653006c5944b4d80362d32546c01b15192a8600d8aa09597006c5654c078036484a47dc01b11f5003600d800c980b006ca744bff80364e125fec01b23dd2fee00d92e88373006c0dc492b803624aa5f4c01b2ab1134e00d84d28f6b006c3da4be7803648b25f2c01b2b712f7e00d955497bb006c9004bd78036532a5eac01b2989070e00d81c285b3006c16c4bc180362f025d0c01b276520a600d8828972f006c9254b8d803645c25b4c01b22e9282600d8a089693006c8b946c380361b0a5a0d2e7282e364a59eccc729ce332258fc65f2a992bde21a8d5e95eb2bd485882dd21b52bd617982e32111036e4c68f61086a036c72545938036164a51eca3d05e60bdc7b64ae995d20b9417990f695d342c4176909095c70b5c7844ae1803636b256fc8bb0a012b6e0c1843500fd2b1685b82ed21292b063f7830e956b179c2ed84f0953f10c42118cbe950f34540468c4894a3214446f4a3da15a0bc47d04a2d85ee3d7a233d0c505d63e02130c85d04c2099423381c7077d23164628a01811a2a1a462c8c515dd27fe0468ab493cf26544f0c87911b11496131825f0a4a510c03f430f861e294403f48c588ee23144ebc26304ca100c57448c5918a2b824dec6a513cd148e066852292fb090423291e692f718ec96949798036098c9fa43b387663182462c183082e01fa36ad329239a008a0d7c1af15e9152628a89308a27221475644ad89ae3cca18ac54906270c4c03f40d3862a034c03f44598bf21b521e4c459129501fe2898c55010233c462a808d1a520f246928c5503ea0234694807f1a7223149088d3a80ff31544bc8c5512f64eac046807f1a51114e0db8453095925ee62a808d079234a230dc61b11b1242e99f890a92f302042894975aaa24cd4521880b1242573c0c64425884a52ba417c319105e20f24a9ca51061e34a2496ce2d011a3332494ce11011a32aa478cb4901022a7a465c263283123265d2808118c1224e0408ba48f9303bc87790f70f9243e2077c0ef0fa61f3487e40ef81de)) (q (ReplayFast.packedGroup 6 0x23463a8c7718f231bcaf38c42813f233404688c71a260f8c307823d037603142f886930f3218f495e843f1a42027c56994e7082a32ba04fc43f047a0234131929d07ea31bc046941529ce328ca26861502fa027c4f443e3811a31d4689808d132e344c46383e31337266c5e7c08d18de31e4631844929cd266e04686690c0631e45de8425884a318a1f1c8c704c649a4061811f07c61014238c471084e0eca202cbe9106610121f1c461011a11c46258bcf108a109c1f1861507661e6c249834f24b62aa42de939513352f3e0468bcf25b60f0c6484b3d967a332a5b9c2e51dc107a65b98137026a43d4807908f21de07a48734b7396e63ec47ed8fe51f9a07a47ef4b7382820b947e7482796e643c2123c247104d300e60182ed05e63c2a601cf2705ca3c4a5b9c2f3211d2dae282878717c91a865b582eb0d412dae35082f120592d666d1845f2b1e014495044cf8eb61b643cb444f9056445211aca6f099e08d46528cbf089e33024f2c9e516112c067d082ed1f1910a6372842895f3439c2988f8c95c302e403887a4806f00dc3654ad585b2102a4c7cad5131e001a56ac98f1a5d232e37f88ca959711946774ab79866058a546cc3f0a7529ce7af82f1206529464af8ddb0155257e0348dd29257360c6b28cf91476360241ecae7117d20ee62c8486905f04e40998ed6848f04dc1234827abae05046954825a86a44ca3e4cb81051d1dc69c886c28ebf0794127475da0aa3d7c0988fc0820f40e48188fb71dea041c8194717811a2f3a23bca51272d10ee25c92d68873060c1d9441d9176543220bcc091785103601a895e860f10ec0468438848f263caeb812f1f19022606e80cb01121a040408247117610341838ee903820a8c20b844106250c1e61988fd060e00aa206c0890d02032c70243138626438c16b90ce86270bb44124247865e037445d82750112020412f824718da046c5d84247848e03c41548160848f0224040827304be09d455c823901960374340853f082e2bf4189867f022e044c11082250f4a167415583e710a221fc2f5858d0e12209c59482470ade442c20690e08627097c044808104ea1a0406584170882081c5808b6f02360c4a123c24719b5105e1e888de881b1f5c3ea9108879302046324365a1fe43d43e990fa860f49a498f8d490bce0d9457c8afc8113037406588bb0112044c1838c3103820f240a5815306290f2608b825f15723434206430781ba097c20b805700920f2468883072be5105e45d8ab9079309045d2431381e2044c08b80dd116e032c12f867f1dd22b44454917911be1c2418987a517f616742f58bdb0a710c4e08b825f002e1032044c0dd117602245d2423f883a30d20e0c6e505dd05360788cf081bb03741ea8477047e060c12f8ab91a1a105c00a83c881bb032c46d80dd11ad03a63e4882f0faa20f2065c25f0cfe032c0a68183066a1e2c6388ced0ee203c436f86eb048205840748717011e029c1568b6f17f6167441691b915aa19b48b488bb0b1a2364603883a829b0ce40e040e984be007401280e916ce2b840b0866d02990706065825f0626090411f81c118ee10ac63341c1886a0702189c16301d20c4a39fc7f70e7e236236fc04f00920582214c6df0fed0c4e62b8a6a84f3319463b841518cd053605391b88197044c0a6878b03b2032c13c823f0c7a18ec11484090cd6345213cc14d019614cc19c82a902cd053608b814d02262d620e0c08d010239020a6c279019618f46278539189a053435386df03821fda13cc0cb0cda19ac089811704be060c19a8c7101e2015c37591b90f4a09cca9d8c3b014e1d0411c81a5180609e446c8ab70ec20c4a13cc25f15e61eac1af95ef0629032e089811704be032c13c87a5081b015c570427984be032c19c840d0fee1cb436f8279055a044c08b8017050203c421482290ebd09e608b8113019609cc13c825f0f4a080c33f859d0d120ce41398315029606aa382d5e306ae1b0a206c113022e097c546840d0eba032c19c8113022e097c382864d0382060c13a80f117f61e94539872d0e161ebc3838b6b1a1a2b2c11c83e7077e24ac61e4b6b83061d741148a9911b129ce065840d0e0a19340e0827704ea097c206811b0f86044c08b80f111761d7e0168c3c8383046c08b825f189e14e45708c4d02960704352823111761f0a3aec0cb0672046c089873f0fee2304539840d0f861a9438488530e0a19143ae8c4f189a14e23aec25f18e209d45ed84868e0b1c146278534881b044c08b875f0eba1032539c11b0226045c12f867f04e609e461987a5062a1674101916916e61f0a065c33901962dac5ed83db14e534564498c35995a329420f8cbe94e7044c3c581d910d630d429b80491a5219340b3823f045210245394b6b819617643c5833916d621ac61a80491a52059c120823f045223643f288be96d7044c08b8b5984be2a3613c8d1a93cb32f465f8b1f19811f8e046842b18ed0e461c88b591805032e154811704be032c089878b0f020b3419c89e5081a193429587e293cb097c06581130f161e0416683390c7a14cc3f1c167047e08a420487e30f4a09e453947e38f161b9400b8d150501103633f840d04be1e945468d2681970ce43c586e504be34a414080cb014e347c29881610226346a065cd290c960ce412f80cb0fc60ab439689e516d6) (q (ReplayFast.packedGroup 6 0x14ec1878be30dd646e44308608913b21042828dd10cd61e2c673877d22aa0c3caf286eb23721eb4430c44f0d851df62828ce70fda5792380c66b11a61c043be92ae8e03234c380915d0bae092c90e47018172234c42085050cd65894a6c87ed0fca025c1258c2d0e020c3a420c60b22be12fc5c184f710e234723bec7e5049652da380c7990b8d1af6b1b95c88c3f14143358a508abf02a4745421d99920234713421b843a086c1e6c8d31b010876689821b918e157c69a88cd118e04b42af808d186a039463a83cd18864b9c2158a47126e29144da8885011a109c8f2821b190a0f1464c421b843618bc3c5821d27fa1e6c63483312a75157e46983cd19f2319c46988c71b0628ec1e78d64879b04b446988c7119a092c3cc92b70c3e157c1e686bd1a81187e3c5812d0496049c1988257073a03cc0558b0f05520ad418787f70ec21f0c3528981096a187c563947329663f0c7e28fc116063efa30fcd4103e634822afc43518e9116e21a842f1b95114eafe8ae08803100444e444388863a8c1768eaa88870b941798ec6883302f43358c3f08b6014407a440591a610ac1e6c43518cd014e46680528757106465941879b0e15e4710413f9c6215e47134053812e234c02985d70bb6183c348932b275e0b448f183e680a7231c04f88d3079a036c40f8839012e014c11e8ac7034a090c22983ab080a110c0c390271eaa04fc80944439b9221142af4405918e234c41c8243158e207c53183170ed21e2c3c487ef27ba12bc2028c7f1b9637245dc8885158510160d281870b8a409c81484d720410eae06d8839013e234c40f88c7079a014c2298097047a06941218ac7088619e48c58c0116b210140c389951d12409c80983e7075605042f592a91de6131c55144059b92211420244538d1e19e43f68331187e292c2ad85dd098e2aec3444053813e234c1e680db103e20e404b921d0d2618e431e84530fe61fb467185570186179c1188aad0c3e270416684610d4e0f9c69180530e65187e90e809f01b620e4469881f079a0cc4229c5c1017a517469f4443813e234c1e680db103e20e404b86790bd2177c2f2932b08a618e431e866b0d1e15642ab93af046257bc3f487ed08c215342e0945d088517067b19077027e4172229c8410bbe231c04f88d3079a036c40f8839012e19e41318693047a2b1c0d2824308a630042af8187204e3d54099813f1f6a404c08f8abb0d120be22afcc7f1b9610d4180840488a7231c229851d07cd114e42086a50d5221842298c7f1b9610d43c4840488a70eb44ca440598fe372c6e48bef1772198436092570e2626fc19891f325321fda06dc0970cf2098c2cb86690c061e64466823d01b6114c99584050abe071c2f5851d10b256842c786d3059a1704198861e8b831ba437594a28abf025c46988cd080a1e6411e83e6879b0f345c444cf8aae15741148aa8880b114c99586030cd2025c06d85c10f3223342cb88c70cf2098c26780c3023e2aecaf78689044a1e8c5f484050bd62d84a46882b1cb61a8c380804b0911133e463855d0f62042493488cd118e098c2af8a2504e6133a2afc7990c06165c33c855d0abe08942f58a5f0eef047c5f444cf944a1fb43f2831688a7180c33480970f3208f446982630bce179426384c508a6192c3b285510a1a188c98f926907ea133c3d18b870efa1b0a267c8cd07cd114e26284c70bce180c33480970f32165c33c826308a6133c10381bf0ca208dc5c68bf70aaa5684359875d86621fda2e2ccb10866389a267c2d10f821d8c55e855a88a712fc26385e7012e036c3cc823d0cd2233446986030b2e19e41318015004a030ca6e8c0b09221b4c3a281bf0fca23f453e81c481b71e6433482630a0a116c6e78dd10952036c1d18763171a0b2c67382d081b714146e8826322ba4cac52580c3023e57bc114802c812f025c28288d308a61e6412580db003a257c2638b812bca34743f487ed0887300415b40db8a0a036c335845b0952373c6e882630886156c3b087e50d862c8c05e87a50f8206541048c3c88a7027c6c080970cd6141422d8493119a027c4638d791afe360c4228614812f025c469809f1b61025e469809f1b02025c469809f118e360c67c8c670866114cad983b281b7179c0de84430ab1025e06d809f11a6092c4668799012e2e6419884cf01865674a9684891072207c69f44cf873a517c12bc75d04ae3d1c09f8fba84af04e412b439d91c641547e081351dfd036e469824b0f32025c04f8c3f2b1e0e74525801d002a030c25f84b10156338c3f687e50d4220bc5d98bb717121ddc06d439d987e30c4af2409791a61fd415584cf012e53643f781c4812f025c3f4855c812f1fa404b4243ab5a392204bc4c50bca0aac26787ef038a0c5c026861f013e231c131855b19c6192c3b2824b119a1cd438986c307b20f3c41c846f10120cf41ce8097048617146ff4097988e34645af809719fd0e767238cc11c7e025c6e64243848651c464a8da5073a37ea267c4cf16b120be1238007131e20ba625c829113130f61af817a967b2cf46614c3b87760ada5c1c7e92b790f8e04683e318d62e0c6f68bbc905f20bc7724c35811a342c63c4bbf8fda156a4bac275062d027e463809f119a25d2569cbbf048a2e124bac08d18ee109c63083e307b22ef21f1c08d188631e463b8c7512ea) (ReplayFast.packedGroup 6 0x1bd42e2845b0ada13fa020c5970cd619e400f872704361dfca464037832a234c062800d002e08fc103812d0cd603543c08037048e14945b58041080a07646f2821d160a15b478782f11db90106006803706b20aa4a21403781aa1e043c388cd032a234c46380c5001a005c11f9269040e0064096866b0a221f1433c8be32316210c07a86fd16d62b34396803714aa0adc1f38143230a2c444c081e9011604e40204037832a234c062800d002e08fc06a87810cd619e43c3812d003203d4566872d0dfa210c8c580cd0a221f146638b110fca00dc00380fb00833bb47908f291e4a010436540378a2204d401b8293028100de7f18fdf1fba00dc7ed41418a2204dc57c90ef0d1642e209ac13502820b5c7e940fb85ae04e477140d5832a234c4638017047e081c00c812d0cd619e428e845f0a7614d412f91b9180230dc3758c4f0b2e180c07d838717be2e3444d84030e5a089c3fb858d0d790066096866b002a035400c851d08f2106429d4019825a23340ca88d3018a005c06a8353001a08fc1038019002a19ac33c87870f0207641ac804d009e0144295948d14aa2f9c396898103d2022c09c839194ba3c2a1acc247181d0d4e00a8843267e01240ec944281ab1e2c304408b96e63b9200bc7410c1603543f9808b002a005a045c195001a022c06a88d3025a1d0430585ad0cd60d4c1c8835917c61fcc33c80f50a12081429a849f089e1aac62a846b07672a7c1d9446b91a6231c15783c31d16179c2608a09171a11aa227c19511a6022c096800d01aa1d0430585ad0cd60d4c1c880f50fe6142429a849f040a2f8c33c82a51d1606cc2608c55171a08fa1c8c7ed0fe623345d5853917a2034c9ed849f0942097c1528b910f4a3a2c1c885e509821c121acc08b11a637e21a9c7f3187e14ec92284ea81ab1d04045860b001a065446688c711a6031433587c50c4e1e1c3f2844f047e49a406a8c3f080a14dc249849d1bc631dc0468dff183a0a560da8b1681ab08fc93482070a4a091c8af812d2886303c9ed829500920a042d688fb0f4a0d4c1c88ad5143a220c32585370926162406a82eb16ea10ac1ac45898eae0b5c57c8f931e9616247ba47579f0a3de47a48b9b1efd113e31387810f0e1d04045860b001a065446388d3018a04b43358679186e26e45f185310a5613cc277924519d6179c2ee84c1040a28241348aa1159a5454403846b0b6e068c15483c3089d189e3a0808b001a457c0ca88c7025a19ac33c851d0fee14ec9228c2501ea117c102854722d21f0c26082a91d15151e00082d705c63b1a28ec509187e11e200bc019002e242a229cac9194d022e673878b001a457c3058195118e04b4335867906621d042d684d10c1254ec3d28bfb0b3a080c8b487c316da4aca006c195119a231c096866b044a0884045878b19ce0cc42688609001a182c3a085ad2a761e942ce95fd0f6245549549265093e1474401400d81161e2c1988609032a08a41108225018a04b49a7800d07861a442a387e90e321222006c195044a0884114808b018a04b43c583310c124d3c2688ce70c4e0c5c187805308a60adc39687350d220032313c19511a6233446380c5044a0884114808b07ce1e2c198860904ee0aac3fb869118b21c0460986268e0319ac33c83b90b8e191428386bd96da17aa313c8c7025a0cc4268866b0cf2165c301854722d231643e1851d22f5169637a85a48c1303cc4ba45a5882e020c4328cb08a8f1e2c19887f70e6a1cb409684d119ce0034155830e801b0654096866b119a19e42a38125002601cc2d28535096a165c8bd8b690ca21d8c00645a58c8a141c31184870d862014554454781b60ee208ec11d159106864cb8c76823b02345f08d8127da35fa045c12d032a151c61682210452047404581a10cd61a443f987f50a7214ec2848c3f024a08d42d691b886b302346458a8b19410c6e1a9835907cd06862d283e9032a233446388d3018a0684046831b0856108c6f48c8b179a323c1e19273194106863488195044208a408e808b0202233446388d3018a2b1c2c881a1153e31fc5ba8bc3197e32f466083c30bea197c64a81b527a24bf403d808309723a2c65841a18b2210d40b58de51c8a30741e186730c023f5c6ff81b526da189c58b891d043a124c4e5874103411696469823e8a8f0654110808b0a1704b42a34479862a32ac187445b996a15b4658416b811a116a08ec08b025a151c2cb88d30cd619e408e86510a0e05ac204823e846b510c3f980d282d7165c33c8906823b04b461686030b2e234c33586790c962f4429b87f3093a1a24a2185a5070e100c11f408b919a065446980c5025a19ac08e808b02d630b495787f30a4a2f7c11f416b8c06005c0b5821ba73650da08ec195023a14146e888d3025a19ac10d8019046a32ac666805116e2166c93288070ffe0e4c227c995076508d6282866b255e14dc0ec84a123721fcca21421b8a0a19ac6168beb097e34720cac8d304362104282812d118e19ac46687010c1e487404b844f0f16339c4c280f30efa13448aa830f113a57948dc847922ba131c6068195031a142c9cd8ad5079e1bd453795b7046911e62cb860f0cf215543ab86e908f1113e04b88410a0a374433586bd255e14dc3f9944323721824227852515411af62828841012e1af42828dd10cd61eb43f687e522aa)))) (q (q (ReplayFast.packedGroup 6 0xcee23f833a8d7b1af473782ed1cd11af617582f71d8d1a2e66f842b1611119e17084668c570bac52b45898b121bba313ca5705ae3df230fc61f1f09114e2298f808c3f0b5c7c945d18b123e222e3ce6905ca398a2e2c2f1211d16961728f6a87230e4417285a48b5b0e4c4ca83b88b4b2b8c785458d883e2eb22c4c2eb05ae3dea0cec19d2c8d157e1ea84388a9315642ad84c50fda1eea295ce9d05e63a3228ecfd91faa1f347e9450f9a1a1a8c5e044ffa1420bc47cc4123a296048c5fd44cba0960b74819448fa0660bcc839447d9fa20bcc23e42e3891e0b8c1799086891f435c16e90ac89133c241718f1288fb1dec7e8447b9f560bc485a44799cde0bc4755446b987e06fc07f445b8eb61b943cb445385ae3e3a07fcc3f188203fc164444faaee31fa225c75b03d110e60d5843905d60b9416b902b10d63d6221cd04305c20b747ad886b2059109609680f483b3076400a8d2c820f041c81b441983ea1524a2a44178bf658a44c34405817a0b321dcc3b908711006096958e87c704b41e6c0072b1d0ee657b8c60875b119492743a38cae581a1acd2691c3e478a1a2c6bf189501f60db807c85bf0b7c1a24353912e25f219bc6450a1d039609680e4865b30d46334135809e04d218bcd01061d0b6e23d874485ab15844d942498cbe092213cc261184d09be4038400844f052cb19421d8086331210dc263119507a6166818283ab510c18641d3875a0cb20e7c26510021b0a0cac04f061614c407e414d8cd22d7a0a0c2db12ad04d61b5893e823b0b544ae40fb8bba123a06aca9300c1022eaae937b271e01b203ec07d0c5618a437d407d8cea21342e8924880db368c18b40418e0610f201bc63b14d1005e01b83d9002d00de00b88cd114e02346898d59008200dcab5842718fa0064622844b066d006600c929a806f005c30786690d2619a46ac800d1a26198c00b860f047a10ac036818d291a202c4a3844b084e52943b48037066201fa036c1e5002d00de00b823d1ab200dc0968d13001a02340038c452aa229144da8331038a46ec03e855f190a12e49d34041882a344a01bcd13002e23340468037084e323201bc60f039a02342138ad3170a07cc5ab8c450d26321c31e94e7087e4af200bc08d18ee11c468283c3002e344c3018669119a02342128c74802f0f0c00b88cd011a00dc66e8de3178a326c42292e7110a18040da8b4114864a3c14189d5124225ac389842b228e0e7c405833d1a1205f40ea807b091100de689842b119a005ca73808d193e2f2c42681b526fa29244b7839f067a290c4908a410e5217d42c88d4b0972003445381d303ae05f403d8d0910163a2c2728b3c802f023422483c318c500360468c6b000f001c00b800d11a62e6200bc8d3001a3604469800d18ce234c00684331aa210d43c5814c801b023463b842b000e2fb446388cd15320904003851107c5001e0ca88d3018a00345f0800d000e48742ed8799119a231c0ca88d3158e00dc00b8435047e32f4660914b003310fca734017801a001c90e85d70ba64adc3cc819511a619ac33c878b002e14148ae94b71a3a4cac8aa83b9023e1fb48dc86ad181a254c5b181bf1a19005e469800d18ce00dc0038799119a231c0ca88d3018a003490e85db158e4adc00b8083084200649e880411c02478c70a4019a56e04b45678e37294e15b400c8efe80832b1c0c29259087e452cab34037801a0f3200bc7991c4e38947148e2119620614432939d24b1003646688c7032a001c3cc921d0bb6005c00640198c3e3dc200bc08d229611846898bcf18e9003600b808d000e48742ed92b70f320654469866b195a29e437a878b001a08c4686864d1756303429a80f300d201c48238488801b02340038799119a231c469843f18ee10540064017811a001c90e85db256e1e640ca80c50cd652e462b94a7045e193465686f50f16261407985352a82171c25a938907261aa4137400d811a114c65794e71251001e01b8007001a006400b8195119a231c062808d01aa31da01bc8d3000e36042028330803314145df4007802e00340ca88cd118e234c062812d0cd6006401b878b19ce13445fd8007011601b4103931f07fa03ec02088d522b903ee41783168083001c01b88cd118e065446980c5001a005c3c58ce701161a44036812d09a200645fd82ff00821fdc92082b680834c7c1618207018a19ac33c80fb0c8a14a43818041023a04d2020cb7729461b0c3fe882b22f6010426540fb8a6a06fc2cb904680db1f04ae480fb00da31da07dc06d01f504d663b80fb98ce035620a8c7518da31946348c79177a49a425d884515fe318a045c12d119a231c0ca88d3018a01ec01b84d10032339c5fd800d011649a498f843f01aa02346c08d651afe360c5f0859526364df206acc6718ee266c63a408b91a609e4036c08d1c2e35b2003c0370f160c3c096819519ce006400b800d119a234c062847d04e60354045806d000e169493483e680db00dc1398691025a0654268801919ce2fec3c58017119a231c06280ab055a01b49a687f70e023704374818c81ab04b40ca803709a21e2c00c8017001a233446388d3018a14148ae855b17620ee41d1879b087e088c5ef88832736169437a818d082e05f412188ad148624840e7408b806e1e2c1878273002e00340ca88cd11a603141f3926914de) (q (ReplayFast.packedGroup 6 0x60c46f494b802e235a12ac18304a924be33389a7137e2a02430c18510c1242e334958a91cf060c48548dd830626d2468c8790b59232e0c1889711b1201e40387ff0b591a760c18cb50ae632ea1c8ca55163613741c844ff839e2d221d5c6cd23e227cc4fa91b3127a4fc4001869c8313060c046843307560fec71e80d703123d4a214c1831ac9061e036818706290b260c18cb3010224b20c3c167055a25aa09fc2c9030e08d4151813e801b231c00641878306233433c84fe827f112c4638007119a0c5411a84290f2e21548dd8cc72a0e287409f800d811a003400b8d02827f060c09f8bb5102a061a449c1831b010b260c182c89087056474748418e4e473cae4482783062e923eac18311b91ee60c1824f0ba11dfe0c18c668ef7060c11f4431a2f2034a074c0e9125d10be1dc842f086231da170c2e121910d961b291230faa449a3b1c76305ee2c023b1d0f105d63e823a4c08d010238d2087c0af021d1d161ec82548e4f141476441d984ca07620fdc84328ae07ec6f84445888a506a1b7c727200e0dbc84b472786ee4052264c4c90bd601d438846f58fda4272377c331061d112e22588c70ddd112e3e2844a8ddf2e6404688ca8da72b9c46c4689912611022f4c06917f2239c18a45c5912e2a42229c74908a516ce39a8bd711a912262328b6e88fb0b445cb920a88a71b447a095728873325c377410f80c6043a202c6a705990b3e22d800711510b2e2e282e505d63db2163ca6f0dea106a140c04f05021a9c202843884a702fcac7800718022364774823e817f041cad482532b1e001c0c18107173e09540dd867f0d5626e416380510a5e03d461680bb017e08dc16585ad07f2114a165c2532b1e001c0c189f8858f041c129958f000e060c12a830f12f62e4c16581ef08fa0b8c12a830f160e0ac424482dd09e60b1c57a42cb84a6563c0c18107061e001c5cf89b902d62ea405c8ccd07b216b416588d8820f094cac780bd059a1adc66685ad18f60ffc61289b9059e001c61b8be30306041c3fb873f0b6617a42f294bd12ae0f6411b8135849e1bca083c2532b1e02f45fb82cd0d6e33342d68c7b07fe30944dc82cf01ea01446758007186e060c0b5829911b22c743dc82cb026a17941ec8957162a093c08344538b5a201c4208366820f114c0834253830605ac069806d1cca094c3f6877b09ff231c0038c3f0592036c04f93950ab62e6409f8469185610fc1b14469886a1dfa164c0070e4e0b221b1cc3f012e292c2ad82070bce1774344868f04610b265cc8cf30ec6159c6ba425381a6060c0b5825309fe0d8c47e82c91856310406388d9279e209a1b1c18304a60d8c3a2875703ca44da165d4bd11a1094e0c180d304a60b240b5875708ca2362163c4dd1715094e1b1825307860f3c3694253804a034c4a582c701a60b2c0c1836302d6236401582530e650b1e06980c3018e0d8c0c182c708d21d144fc8cf692970fd45ec82ca86c7060c2d680d3187e05ac3a2875703760f641e78c2906c60ffc98f80c31866252c5a78a4b0bca4e5c46c447988f20bcc17b8e62919f0d6c5274369984a1fda0b5c8cf07b605aa167c3a707ea0da435b82ce93f3079412a49ed8a222d724e0c7072a4d1bee02280b90df526d66cb80811975209601d882481bb093c06e82548bdf2bcc5d092b88837106c2f78cbe93671ab435d878f100526b67f881ef20e90ece80882f3200505ae0b583b292bb322c00b8d8091a70f4c361455f804a30fc07f8bf704121942240c75b0f21060e2408182895b1134189447f91321b0a233c4671e62441426d910888cf119c79784dd220d119e26c84ac88a70bcc83590411f8a27b483d444b91a62b6a1ead0c305c23e320f4c46708a507661c988c4830707642af80bd08fe060c1ea844b03d2257437945d18ba20bac170904283b3060c23f899b0d4207642afc47f0abe060a0ecc3d503b1266e4cd905905d63d824cdc2f718210e161c29594932f4dec95b91b88ba33d6416b8f5a8b1316242e8498f90f20e0ca274985886a31b24bec0bd261525be4b7952492eb225c624496f85e62b124b5cab70fed25763538c4c806700cc4fc489585a21f0444a4957987e292c473437da15a0df489349538296039c0768b6e928f131c16c493f8bf617e45e5493783ca2b72497c7f700c124a61e78adc923b2f0c0408c1a921735ec47dc08118cd238e64a8ca52292311a46acb97117d232e00b8b8e915b4b1c38c91e32b39227644e901706ee426244ec36f06da402244dc87911bd21ae0639188877f070c1df48658ec2006c6038b4690c3035c3328b2b286212544d6484390de4584109484187860da2413c43f245e1132186c30d139e01b2401c25f04c60c3a32fc65f25bd1ff665d8cb30aca32d2315c82705da0b9485645c58b8a3e32313c62b0c4d1dfe65f8b751966330465e8d3d29d51df60278cfa891304dc16e81eb2b510b7624482f305ba3c7a3bdc7f314791d8e21a8e388e4f231c003808d002e335c5c7856719a116363b187270b1a2eda3b1c41108562ebc70d85711c3913fe27f82f705e63da23abc2510e651d1612a87328e4f2c4c2c1892e8e0b1c1474283771d4d1c161b7836d1cfd171e2e382eb05e23a8a381c3170e031d843aa830e8837106c2198ca48df701a43d246ef81261e92365c40906d106ce15582a90365) (ReplayFast.packedGroup 6 0x2ee0b9954080f3049c31e86490c86193c05d80dd0a621e0403c890703a901e662783db030601e400388d881bb060c05d8079000e03d40368c4f11b2060c03683dd01ba266a09ac183026903d605d816b061e309405d807901e905ae0c18c4f017601e400380f5165e06ac1ec80dc81eb060c003873e8177049c0b580bb00a203d20b5c7f31756049a03cc0790fe6049c5d581270176014403c80f5867203d203cc07901ff200c298852480f3049c327864d0c86192431e80790f021eac3b380ff00f21e043d581270c9e19343b388c10d6e1a9c003820707fe05ac15587f682d7060c0b5883707b204d20b5c1830b5a1d7c3794079824e193c32186490c7a01e43c386eb120e0c3a03cc127030e001c460816b0a620c3c62780790fd22bcc45d8313078608fc1aa8402847f060c34484ac80f3060c093818702d614c41878c4f017601445cb864f0fee54ec45f82ad052e1cb48dc86c310562e1c1a88357070e1e942eb85db07ee01e20c3c64f0c86192431e890682d70c540ea87ef0fca313c093863d07160aa4149837f071a48345508a5b047e48248dc41278306001c09381870fe609bc62782e302d6236444b88b505e616241e1868908990bce44b891a84df049c0c387f3000e0b7411a826f1196246a137c007030e049c3f982dd046a0bcc1dc88c107ca171c735852d0abe060c16e826f248e279a179c91b07b6232a171cc4f084650a48e4423f94b610f20c3c18305c6313c0938007047e0ce4065946d030d08fe0c1812705c6313ca1484230dd6097c003816b047e1fd43a0872d0ec646e4416866d0b1a236422e8b4a847f049c5e8816b047e14ac171423f85c6313c375825f000e060c46c823f116e22ec579840710022262171c127000e034c036833912a630fc373853b0cda060c03687570fda08fc0b588d9106a215c90542dd9cd601b42e391c884a70b7417184dd15e9049e12985310672049c37586dd06d20c3a093c253067214bc2988b67024e0bcc5fb830e85e714c41298127000e0bcc627448388da111418942f383060ce41ed8483100613aa129c127000e0bcc12f86eb04a62b9c0b582a783062362129c1830a62049c17982a7189e16d438487072c8626e461b83c307b60f641c68253039516d6179872d0a6214ae15187f6854f0bcc5ed86eb04be049c00382a709d7060c39686d2854f060c15382f317b6049c298800709071fdc45988d887f3060c6bb42a785e62f6c375825f024e001c15382910fda060c52d86d285e714c4028845f0a6202fc093805109d60bcc2da849d01ea060c05f8007004a02e45cf868309062364468883107f246a2179c531024e02fc3ff86e702d620d2093c5310a52014429785d5024e17742ce859708461aac1798263017a02fc3d2938b012a4e7a179c12705e6108e2cb81b323710bce298844302b214aa093c5310a5214bc93286512852313c7528843030650a462783b90cfe049c21194731cf60bcc73a437b934e40ec1bd8ff6934f0de41bb900092a70ce408342818de60a044cd48f186da3cb2410c18311e11afe1ee88fa814b029433b42d585aa20843e38b2487230e44356c4f30ced12b60c187f711b222ec25641d98d5a097c35f883503b124ae0c1892a9297070c237494990ba071c95440a9815219da498cb2d0e8923ee69082c891bf4adc33b48dd91ba1eba230c20708c2480a46ed2b70e8922260c1894a907f141441dd3950ced1ebe0c180070cd609623a4c18302b91d160c1874518ce1ebc3a443eb9e620fac79547af884202223a4c8930e8b344c20a80888d0702242fbc3e90343239c04681a08907060c5d48ba68113120c046808918ed120e04488928827060c3a48cb486a7060c60e41ff830632fa044c183011235b468b808983fe0224413835317da07fc044882706a625240c181ff0112209c1a98931011a2c9c33b8bbd18c651a46db435391860b24463867703062e64593877f17c235f4219946907720f0c6b242c9830635fa0ffc089035e060c5d284650a823ba41208d3115a22b2c06c8ab9118e03b48bc8afd2a2e33c41a941af8306345c6b64089810207fc2098c6503061a040449583126102260c184650d0211dc3cd8659010219dc46e85810d0627644d781af24d2022446f41af8306040408d883f196902260c186770d02119423b88dd01120c6432c868313b61ca40408183290a2f0c1ed8c7f26aa2c24303842f00560f6caea88511dd211941038897058222244d384650a82081c41d84888113060c32c868313be284c2c0879b0bee1a040d7948b0fba0b243b480f101120cbc0364413830607fc04083c918ce060c040868108ca11dc54a879b0cee24c4ac989df14264a5c20941ff83fe060c47d41ff890607fc0c1808d084e113c2158681112e1194774802b0a824e5c06c82c3149a2c2c1aa885b172e301413f89530e89120e20a808d0f5e1ecc63284650a82060c0468427089e10ac774802b06aa006c13f8465112e29341608681180a120c4a9812500261d140914953866a045c5ea806c8907060c23282070906493c19a895300d9269e04c8275167d25261e184709263060c6908d13011a109c1ed844e913f060c5fa4677996e269a289d26515b217747678ec303de4572228d36308a2144a20cc67728aa1064498889f1291269e0c18d7292d7060cab188de92af))) (q (ReplayFast.packedGroup 6 0x131c25f8015018e1a4c32895152a5623a40d48d31047a112c055882e8353003418a809f012e091413980dc834b060c00688c7000e30e40c4958f1a62120a0c4c18304e60b1a0aec7e90ab504ee52684748253013c25e4121809e03f206ec18311f60ee4463895d158e4b6c06e400d8fde0032067c57910c103260c1840b08120d6c237400d800e032493f87f3001a033c3f28769024218e4325864d02521b943cb830102760a4c26286b124fe231c52d87110d26217c0c180072376233433b827307720b1c3629521081610241c28245087e112c0c482348277060c0948007019249fc3f9800d019e1b943cb83010242143432686450a4a233433c8c0504e609d41638b4909fe0f4c402835f11d254840d487a50c1e4e4c26381e082530484286864b0c8a18e400380c924fe1fcc00680cf119a231c33c81d5059a273c3c482b70276014c0b38161048a1a440ae944523a204a4554415d800e23a40d2413b81921fcc15b81210c7219e4322800d03aa192c4e7850d000e49fc06782cd013e233447d87e50cee1da4463815d0e1a09bc0e586032aba2b1c09d8495047d072e262855d118e1a4c1248a4d039509be262855d0c9619144638461069e025c55481670d2209220e5c4c50aba19e42f584c9044a0f640e5424983061314114846f10be2d6c1dd871082bb048431c86790c8a1fcc00681d50c96273c2868007019249fc06782cd0a4a1f946028355155209240ae4129830604a2124c5d704de15720aec1830c72231c33c869302ba04a6114812910b211ba0aec1d502c2157404b84c724d24d92094c1830c8a154411485eb187611ba090c1830fe6003429287e51ba2156c090878902522e3416382731a1d04a66e887f3001a14943f2855b024230142ab84c70bca175c46688c702520c040c1827304ea0b1c0ae82d906b60d7c20486a308dd07ee1aa8ad482bb202456a803713f620e2094c1830fca156c09087890aae131c2ee85e70bae374446688fb0fe6003429280c924fe19dc46380070cf21f140ea809f230e030c15b854d07520ebc1e1802d080e0ee40178207025204ec8d1836f1ab60cb209dc1d5013e49fc33b87c502760572094c12903f623c478841fb89ae3cac78782b706da15340f8c3c3077105768988f371db63c8479a8f0d0e3a0d0a09dc1d5013e49fc33b87c510e604a40ae871d09ba439c7cd90a502760d020aec7c524fe19dc0ea809f10e604a429f8f9d214e43a488c813b06560d044ac86950d2e587a094c4d909b643bc7cf90ab02761b5c1a04121800e032493f87f3001a033c3cb86e50dc604441c840cf8cee1d6c3c181d503d246ec60784db0c4d00363f287f3019249fc00386fd001a462c1c8804f18b61d640e4855a801b1f940f885570c7203243f9830b025207ec05c8303119a001c0678c05001a1a4c0a58227129a566455994ef0b5a0484326864b044a08a419b86ca801b032493f86fd019a1da40c18691119a23ec93f800d089634c40ae8d4119f10036348860f0c06233433b88c7000e00320d2c8cd077206944ca83a92a41033e3f281f10aae193432586450c7203243f9830b025207ec1818789019e1764301860f04921ac4137c3c319e909260c188cd10720b1c4678808819f060c00386790d26052c11380cf0bd608940f0824a819f060c35880cf100a2d2416341f181921fcc185812903f61e243c1927f0dfa1f943b485d7098e131460281f10c7a1a4c0a58aba83e3131426385e7025202e4466927f056e07c40768bff02960a3c3cc87a904920d720f8c5e70bae02e406688cd0cee231c003844b225e5234403848d0d1e07c4006c26f011a005c0068ce113d22dec79a426f91f62b1c2f1823e83f7032493f87e50fe6231c2ae855b19c6131c26286390c9619342868129030630142f285e706061e243c186fd119a19dc00381fb01da2f54122826f11d2050c27f82c684df09241ab835d2a41092641c838f039e05ea0fdc183180a179c2eb830b06061e240668769000e112cacc912f0492092c11b8183087e09bc5a485ad058e202c1e18183119a23ec00381fb13ca28cc00b808325f6328a137c183087e233447d8007119e0e9c0fd89e5282a005c6c68c8b22d633820fdc183011a2b242d58c0903f658f4489424983061fcc3b48a7b07b20ee426a82c70d9e0f4c204833d087e0adc1418235011a10cc1218c51074a37fa11ac1830772233447d800713ca505400b8d8d24da2a72064c007019201143f987e501ea08d46eb894d09a2124211ac3cd01eb05240aa8ce281930aa43f988cd01ea1e24064844b118e001c0ea809f046a1e649ee82c90cee0c443b48ac71a8e08fa11ac1830fe6075404f85250fca233407a87890f0603243b488c7000e1a443478235009628c451b88fb00a619dc1e18ac71fae08fc8b58d80847f060c71982491c6108d611a806911ee2aec8c3897917ca192c5268052846b45642ae855b098e188c055960d012d03d63f987e50a4a0aa407a823481930aa40644187802e34d2064c1830fe614943f288cd1a62075404f80f50f1223ec064814f19b1032646681d5013e149469881631036156c12280c90c4602640c188fb0aba131c463802d087e11bc1e183b9048605ac0938c5082d7060c21986171785049e0c18cbf1642307207ac75b059a044400a8025092103760c184331785) (q (ReplayFast.packedGroup 6 0x34f40948815087e03dc8b687130fee0cc41b18c2a82d70324011809700a6112c06e809f04c6003446380070c7218f42ab855b272a175c2f384c7018619dc34788cd059208c421f814d158e04a40aec1ff06ae033c1a9414d94f6064c0cc87a4825317f4563812707c211a4389875c824f0bcc1a780cf1b19047e51e833081ef285c360849506a20614195402381ee1a3c07b8639272a19dc3298d3101ba032404f800d118e001c46688fb0e9211342a884d1029a0ffc0858023108a270c50b8a390e26187461740f7801a032406380f7187e30bc38988cd11f634c406e809f118e001c08f917d0e92113456384d107fe042c69e95aa823f003406480c701ee30fc19a806d01da30bc3898623119a23ec69880dd013e098c46380070d2209140a594e5158e308c2ae8491097223ec18d8aa9087e047c2af82f3069e363420c84d0823f164433a884529ce516c24181b106a503de2ab855b0bae1a4c0a9814b00d90376063800d000e1e6430180dd12ce47743f487f522b201b40a5874a81bb1e6406480c7001a037403687ed01b60cd40a981a481bb19a446686030f32032404f8263118e001c05e8de1093603f4113912f11f6206c6988b5701ba1fa4359815d0aba124431184c7032e00b41dc8243087e05ac093848281bb19dc33488cd000e23ec2fe80c9017a126c8978b570c06378407e82fb0b2e027c13180c7001a231c33c87f7056e1e6c3e080dd037e36443d183b91142090c4418c89102e224a06ec0bd0f82001c3cc849b225e2d5c69882271036180c3348de101fa231c325854f01ba528c07b882b1066006a07bc6030cd2378450388a102e206f41de917a81bb153c32580bd0f82001c24d912f16ae34c430186691bc2233413188c709664b8435480dd08da228206ec6030b2e19e45f4807522f60ed439540c9818e0034003830f01a603243cc81590fea1fb493f849b044e58d489740c9818e0034069800701924e3c02884bf07bd0326063800d061e259c33b87f504a6031c00686ee818f032406e80c70d1e49f4063868f01ba0034151831500a6266c13940c981ba031c31e8639001a03242ad85590bce1a3c3f6822f062a058c04b40c98092037406386391ba219a412f800d118e01a446682ad054a1fdc06483150f5a09dc13980c3258e1b0c0298839005a34c41e981bc81bb0aa4003804f118e037469880f70392052c46688fb0e9213442418017046609cc5a940f781ba031c31c855b0fda031c347816481bb001c027958f01ee0c1405c80c708961a3c1ce40c7800e031c169812901ba0aac006811f0eb909f611e958a823f0b4c063800d0c2e047c2a38007018e154c3d887ad05a6037433c92c704fa014a30bc00d012e151e3f6831485a7037406382ab119a097c00688c7000e19e408c8c2f066a1e6c3d687b10aa623ec105814b062a4b1c13b827505a509f612f827f04fa0b4e16c8be6841734c43cc917d0e9219dc2a884d109061b545af4121a39a4ca206ec0c7000e037408a812101ba031c155800d0672032206ec00d0556031c003877d054603263fb8c330629031e06480dd079a037422580c90556003415187f7018e097c33c8315105e1af45128c3f037e01242f384c71412025a06ec0c90556003415187f70f621eb406388cd04be001c2a3831502c2058c04f82cd187e028c053869104162f948dd82d304f603722a3cb2f0a8e1b7c12f8679085e2a5c13d8b8c8193031c06482071a620aac00682a30fee1ec43d6825f000e19e413b827304ea2f9c029850d01ee0c520c1c1830d1111a60c18468888b060c22245e3830652222ecc1831bf1171e0c188c88837060c20d45c18306238a2dac18312b916b60c1891c8b17060c2c545ab83061ff22c6c183113516260c189e086b3060c1ac431b83060c6a227c183089d157e0c18c8a8487060c121455183062a1a2a6c18316e911de0c184768a57060c55544ff830624b2275c1830c350cb60c1832c89a3060c62944bd83062f22256c18315f512360c189c48907060c62843fb83060fea237c1830c3111b60c193be88c3060c4d8444d830625fa220c183131110f60c184408847060c57543ff83061e82085c18302150fde0c18a78858f060c1634259830609621f3c183089900e60c180388697060c1a543bb8306207a1d7c18328e109460c18250874f060c57843a583062bb21c3c18315dd093e0c1824e8497060c1254385830629c21b7c18307cd0da60c18e2a86bb060c71a4357830638c21a8c183182d0d3e0c18c1e8687060c652433783063252195c18319650c4e0c18bc285e7060c66042e38306371a168c18311ad0a5e0c188da8507060c5a8426f830611b212dc1831aa109260c18d74847f060c6bd423583062f82119c183188d07860c18cf88397060c5e941bd830611ba0d4c1831b050326155800d05461fdc3d680c704be09dc13a80c90ab2251c5f240c9830606a406382ab001a0a8c3fb87b104be08cc2cd8277171a09d413987ad119a231c00386790c9a14342a780c9013e2cbc0e58839103e0f4c2378407005a0d7c40281bd0bd61a4453585c1089506f60c181bd07cd072e0c1825f11d21ba40e7917b12962aa20d4c1830556231c93f80a722fa096c12541a5987e156a063c2a30556233400688c7000e19e43fb87ad0f62069418a810905a2188c47e85d70bba) (ReplayFast.packedGroup 6 0x8ce2c58c768367091444f40ab80d2012405581b30c160bcc11982f10182088491b42f3844a092a178c24b00d20124055866b000e06cc33c82f10dca22a459c8ee903110bc603480490156182c0d98233054a17a2119d2a9116e56f2118c2eb05e242320fdc33104e60c5a0cec6130ced04d63618b8d03f5041e4148c0708fd00b62a0802c81fb415483a907120960eac81940bf811a2eea05dd07320ea1f2c82a4089856a41c2019c06d061e00cc60180bd067633aa020c71f11f500ce221830f00da02f4a14877b0066014422f80fd05e614bc2948061264a0f6c4ab8ded01120e4c16888fb061e01b405e805101fa117c179844312ea010467485b701750226187806d017a00cc02880fd08be0bcc03083db11f6110c401942905a225d4674804117fa0d72020c30f00da02f41a182cc80670f6c020896f066e0c3c03680bd0066528c0448ccd017e08cc1d985a10bb21a2a044c033008201ec19b877b08860c3c401942901121bcc31584d90cee13cc5bf87310e7622645c686c304361d9416888bf0d1e06fa044c351066d00ce020830f12ae041c153830f00da02f420280410ef652ac3e2896f10062f74019813528c2176447d854d0856339424184471941010619b830f00da02f41ab8831046201044c9948d06a619dc68f895680830d5c118882b106620c403d83370ef6110c40194290cda067404485b106a619dc5fe8ab500822d2a044c3e9291a379c09a8089054d08c6187806d017a563c666866d04610d5e03d833706ae4594187806d017a0d76a8382cc86af19dc1a9c4d90c550d4631584d91a3e19da1a1c6771b521c7c574433b82aa1bca19bd4c105da530417290a8866b119c356432b80f22a92189c313086a0d4a18fc09d08710bce03c856885a71f2c27142cfa1ce136c87742c598da02341fc425f825a0cea06ac0d5011a11ba105c6470c82082a12bc4f50ced094e2e383671329090e1ae808d19a508ce44f831f00c108c6a46964704aa1bca117c53d0255082e3278b3883ff22cc14b41d7859e0c020e2c2a301a506962358902833301b4370810a8327058c12b889e82e32a3c14b416b80da461c0ea415d8dee2f1a09fc18518e504a662b8c20807f0de401f41278f32265a090c4db0ced000600083ed1d9d047e8d58676821701b4a8c81d4821349fc33b4095812a19da07bc59d090d03d625f867681bb30ac44a82c52bdd036e03c878a81971c4c38f92f10ced031e21983b8812f182c33b408b8aee20ea019c7450066119403088c7034100ce03080330116231c5d1408b80c2231c473403380c22b94266812d0d0202040458413066e025c460823911f616b442381b503fe1964ac992c5242a27644ee8ac712d227544908605257623cc2ca8939102600cc1d080c7067a496a063c6810b5a020419b8343030606d447d8847127e564c96289d9158e25a49eb839f01ea0caa045c0611182172c0658061011608e4015833d11f6020449f84cd025a318c0638bbc819701840458239010224fc57283c901ba105406d8cd501ea333c06584110ad103d633886570ac613ec3b78ecd07e10376340818281b724fc47d841519aa32845e68847036a0e7c4b69153228a1dbc6f193d7199d031e0da88472b26116420b89d913ba204c4b489d512420e84944803303ad022e040808b013f0994131854111de2a6a04bc68100c22084045cab919722b2c3bd407587421b2401940239b160922006c007118e0034063802300ea112c045809f012e0cd4036814901ea05543cd88cd11f6036c2ac86390415036e47d87991a6212fc33b844d0e9215442688b5f02160484272409780ea112c00680c70046022c0038a0b187e01b40a88bbe81170c3c0ab80d280eb01d433b812d0046031c0068007012e022c06940978c1612fcb01854a811704b406d80750cee182c25f812d0046031c00680070e82028427793dd0dce02fc04b4075825a022c04f80748193233447d408b818e003418780d3079a0cc203ac4cd025a01d40e68023018e0034003808b28420cc40364075825a008c063800d000e01d4045809d012f0cc40e2408b818e00341e68a3d00da1fb409f4075899a04b4a10835100da15e408f405387d20c5a011c1290cee0374064809f018e0034463800700a617b4306860f02d623ec563806d019a008c3898097089634c40458075090607fc1ab835307f607d45024097958e23ec093807502b9008e01180c900a6175c46387b10212183447d816b0bb61e6c0638007056e1a34348820b012e22b4a5340759a7a01d2045c2f3069e36342688185092a32a203ac815108a03da029c0230fda008c02984c70bba179c09486770f360374064809f018e231c33c88cd0fd223ec15b85fd1cb60f0c12183bb277a16d2029c00d018e05ac01180c900a634c404588c70f6204243d680dd04c619e446687e9056e01d41e188390dda234a03ac1bd0e320a3c2ac80750c8a2aa44e085ea80a70034063816b00da008c3d880c9000e014c55987e926d20ada0b5c7ed0045022e011812901ba001c3f6808a8253008c06e80c7001a001c25f860b12ce52fc3f5805100d9008e06e80c904c6008c04b816b119a09f4094867710aa12fc30591dd22b245f426995ef119e133a094c0c902d60374466809f0046025c13e8ac711f6112c00688c7000e19e4093884502ba))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc819815d017a14440e995731282251427c869f01a241d438092c707d20c1c451907703ce1f1409c86ff0db621dc34c81cf12ae305492d84cc83cf4154819851101f2074cab989450d3e034483a89d301e21b440308e03000e1fa4838872110c613ac5fc954b0249074e1b5837906da0ddc83b90611ff624a41c4415d82d202f41318e971d3641541ce815d01f201141b582ff20660de41b6837720ee41847fd817503a61e94ae685b1145d05a619d82fa82bb3f0482a839d01f20bfc181903320e655cc49d83b1053e40fc977808880c73d7c819803b14e604b40b480c303263f0414d82b3207e41c4031815c82d3073453990331ebe098c3d28169051a079c7fd428d80760ddc108828c85db0bac8198f5f01f21b8c02582ed00c21e2c2768b5d1cc241c2176c7cf01110bae470816685cb059c053809916b909ee15381ab87b60ee209cc7d7156103e607c827b03560b942e885330a62133417580a707ae0b5c82581391f710bae35683c90872255a172d18b0222064a0d5c27b133606ac05e8c31050302ec07481958872018207cc27b01f20654178899a832b09ec07c82eb08b615142e884390802029c1ce86ad0172065207cca530d421bcc05e875b0f2a1e5c21c86e30722011407c80a684f70b94175827b14a61bcc3ad87950f2e1cd41a9427b85ca0bac176899b050213cc027827b16b90bb617282eb08b61b942e8804f16ba0b5c82484d709b241341568ef685d70d4417682d720e6116c82542e585ca0bb416b82eb20e6412c8c58f5e85cb0b941cf899b035602f4279807900c230c405d44f385da263483582ad09b23c0a1cfc2e50a8a13cc1cf81928a8b1b94030848103821f4416b905089e714c43f782d709e6462c82444f389ae462c82642e594a61a84379875b0a6213cc17243538dc60b961a984d705c90c5e0d7903320e6103c20a86d12ae6251434f87790e8e0c5a2a0d03320ce1fbc3f2826d0dae41c459d90748a27412c1f79060817702ec487905b0fae41ea281d55f035d13de04683e718f113d605e93d8873b0e740b244f38fde324a278c17503ce0e044db44ef91de100e20181ae89d310cc0304405880a128206dc7f701b61ab2195cbd106561e2a272c4390d59138eae9823289a7141424844cf809611aa266c0970d25130e30089d512424f146fe927888b337840cf8a3113f6116402c44c1800e018225fc4b908d112d60788166896706cc64e44b18f160182094c113025112be466806084ff09fc20986ec894b230403044a386620182250c3e108cd127e07a855c893b072c07a8468893711a4553845e892303d42ac412d825a559207cc12d01f10496096812484a304b41284255825a0952125c12d0495059e0b3889e82bf057c44f416382c6227a0b2c165113d026e04d889e814f029c44f40918122227a052c0a5113d03c6078889e82b3056444f414b8296227a0a9c153113d056e0ad889e82af055c44f40998132227a120c241113d0cbe197889e811f023c44f41498292227a08bc117113d046608c889e8237046c44f41138226227a073c0e7113d03b6076889e82ab055444f42398472227a08ac115113d053e0a7889e82a3054444f43398672227a247c66326b102ae0a780aa891b19ac289447d84c611f20e2c1c5062912266e286ac834b19f40d24483840e1222105c63b04150f9e44482a68307060c1f3447f84c617ba091c26302450d164278344820715042c940818102040a22dc45b0601106eabc841a88f30e0449b446f899a12ba236c4cd096911ae26684b088d313dc33b446789de19da22fc4f10ced11662528676889b127433b444b894219da04dc09b0ced110e274867688731d0433b44338e7a19da053c0a70ced0286050867688631cc433b4417894619da209c49f0ced104639d8676880b1cbc33b43ff8e6e19da048c0910ced0fee302867687e3130c33b43e1898219da0e5c6110ced02fe05f81ca869f1c5c1a743bd874a02345424385870a0234532428393fe0a0a1c3ca01070d0e9e1d3808d15110b8e9fc92ce84b718d433741b7a4b616f20c0c9870bf6140a0bfc2330866023416382e302070ef41ec808d04b624ac0f083a7074a10a41f48235020623ec4608e0e82071a048f089dd124227544ec896914ea06dc32d9215091a060444f810302fd09861ed895684b7023413083c304b50f7e04681e087ab2e84aaf43cd8f8a255a130c4330465071e0e3885d04c21d1430584bf24fe259c4a496430dba166c5d0935087931d0c33b420f8ee6159427d8665110a15146dc820f101d028e051889e827b23ec09e92bb1bfa24021dec0c704650eee4518232827b02349b68ac6826f24342184133826e3b640998ee6826f04dc09e8f4c876b3fa47cb812f1e610ece417816182c2227a06ac0d500c10eae33e885b0bd50dee1bd83b887430f5417582d71efd0e468c58390873f04442e8413585b2475c09a43678fde01821b1cd3709ae137478c4357a1aa434c26c8f1c859f13cc33b835706c60b3c791436389ae1374790435789e60d5c33b4231846216947c5435d9f521f447cf410f9f1e267c85d8fdf021e43e21abd0ef1e4a136487442e585ca40c21a9d03505ca415a1a8d03305ca41521a1c5e116690cee8c582a3091d0cde151847885e715ac16242f199fa06aa122cf9b1dba3e7c090c4f30241) (ReplayFast.packedGroup 6 0x3c265826d127646cc825948300cf10843bf4045810a218c0268067063200bc819800320ce003c265826d127646cc022887d01f90116017800f0632075481981d30006021c9ec804510fa00d2043c02f001e0c640ea90332096007405680b911023f041f6851305d24194043903e810b00bc007831903aa40cc0019067099609b449d91b300260184825808520e200d43e7907503a623ec38f83c1012a14446eb8fc105d20d1c81f83ed0a26021c8324085805e003c18c830f0e26004c03087692066000c83384cb04da24ec8d9904b1d2a3a6404282330cce108415d82b929061d4c3a880b7141a1f6a042c04d0efd019e017800f2066000c83384cb12a209b2026c02f001e0c640ea90330006419c265826d128623fc49d83b1002601840218e951d32023419081d3089e0f6c47d804d0e260ad41508eff207e017c04280672b360a12026c01300c2000c83880350e3e029a009c02f2066000c83386d7001e132c82587c5009a4154187826d1276274400990710fca41d407e874f0de2047443187a7114e0f9a009c02f001e01345604003805e003c009800301130c3c29881d4802700bc0078013061e000e15880028027000c36e802f001e004c3f881d500a22d7421c4013800613b477f80f90dba003c01784cb2066412c00983091ebe02c414e840d207e24ec0fe91b320ea04e437f83cb07da22aa009c003001e00bc0ea8051234e1ce43cc89568007003c01784cb206641c40019055061e0754371853100a22d7407c8bf120ea1f946ea4003805e40cc83886cd001e132c825804d00c2022400180d31ebe1b8c058803b01c603e4138893b128646cc484813907da050450185a90622004c00a8ffb1dfe57840688fc1024a03d4234809703961f5445593f120e90506007802f01a63d7c8388799001e00bc26590330d9a00ec138894513a637544ab907510c61bc43924139857e1d1c3c740e380063d7c017800f01a641c40268061011240cc3668e971d361444296844b099a255c14b81cb10a202ec09088b52392038c1c382d881c700bc819803b001e412c05884cb035e08cc20d842101c609c2090c00f2096419408183ed035d000e838804d00c20224007802f09963a5c74d8051061241cc3e39075000603ac2978529099a255c14b81cb116622ec45b865109de05e413287a501770fc4517846880070134007802f09960c24839806120e21f1c83a80bb00a2280c3cc80f9000622ac14b40038f32003c01784cb2066412c1f681af0006228c4ab829720ee3ba4418817f089d03e6017903306f20ddc83b83971ff5000e183897312e246948d98003146902ee007802f099640cc82586e720ee228c1bc8adf20ca0fb4183897312e246948d9803f0007000c7b24089805e40cc366871f0112003c01784cb061241cc028903303a623ec11988a320ee1b9c236883107710226007802f099640cc82580d31ebe1b8c0588e4f127625044a191b312322424044851105be08cc21082b8811300bc819803b001e412c05884cb16ba11bc02a804b0b3e3fec77f8377042257840418190809b003c01784cb066100be151802e806b41c477f812120cd00be007904b20aa03e413b827505520bac77f830b20e61d34155829320e204e481f86c70e461bdc26d814113da419a007c02f1ebe098c01a804d206629cc00782fd20aa064c1758d0f0186022449d8941076213e415a90710f9e41d414f903f0dee02ec1bc836d20ee263c83040bb8f8a0fa4183829f207e0ee414383db063e255c1688799115611cc1cc8437059208d49378ac681130b9c044400f806a0134819802f1ebe41cc17a8943232200bc7af80bb1dfe03447e080c3006a013481990730da201b43e2823311461dac83b815d20ea1f041f4816920e2146483386e70b1a1d843cc8879127624944a288fb1072260441a871506d6073c3fc800f20c105a601a804d005e0ac4036415d8f8e0ac483840d1820204bc0af40bb806a013401782af00d901363e2802f009a0be4180905505d641cc1568138809b00bc51688a920e500d60178f5f00c200d47e08193067204bc77f82a5005e00d40c9806114e60cc201ac061005e3d7c01a90551eba41cc17b8330806b013401a4063855201b2026c02f06320bac154831900c21f940364035805e0c6417580f900c241d4031903300da0bb4833826d127a256c193831901f200bc1758063018600d483a80690099018e18082ad01d10136017831905d603e4036806305da150201ac31905d601a407c8275008e02648198d0f1ff62cdc09280d906ee003413d402f817a05740b4905501f20bfc181903320e600d4009802f01da1824026804500a225840e98ffb1dfe419c4a08945123213e434f8125166e02ec03083b9001a0f640b690750502034404184950b5a02340c8416da58e1ec43f491e326c902ee07c830301760c84963824907d21dcc183403584ce01840f3816920aa03e4181907305fe40cc368815d017a3a646eb93d903a63bfcab983b9006a24ec4a083db0682249448c84f911f6023418b847307d2419418383f51146418483b838f1ff605b40c589e3031e167c96c950509c9099e0f3816920aa03e4181907305fe40cc368815d0f8a02ec09c92c716f20fa445d88ab024611cc4388eff227e250427c82490ee6074c13341e782d2415407c830320e6)) (q (ReplayFast.packedGroup 6 0x4fb45644129889a117422f853907c22ca208bc2cb03ae0e82083c505255e1e3429b804b08d9035e040801d0366023411a8019011a035c0f08233011a06a451d81068227001c1b44107878610a206bc081118623ec119809b03ea06c406b8ac924ae458c96685d9137e033403d9193065e085c080816081af08cc06b889702d1035e04088c311f608cc06480610cd2180c04d808d058a035c083865508ba10a410081ae820f0e1c04086690c0606c40fa88c311f602340838ba1085224e4499821728aa040421f84550ab9035e04086690c06568406b4107870e0f540b440d7810219a4301808d1066562435994a30492494c20b40c9918e020204dc01907bd007600c8081011a1e6400e821903c2092456382330192041c03085d901ae133404d80a5012218ec11a8419084210fc09d81ae820f01ec040808d119a23ec40a813f014608d2064c08d00320074124823301021e6456383db11f60324066843501ce03b40838061001a0ce416281650c6204ac04b80730935041e04680810f322b1c12494db012e126c07a82c50aca000a06bc577000503260898166803b00640408799000e19ac349860d159223ec2eb8061099a12cc04681e1046a000c2b582c522ba040411992f9236e495a00cc0810192090446e80c9003a041c2ec80810482023406b80ed003201841c38bfb022e08d40c28129294e05da094c08d0492176407680cd020e198404082410f32040408d8149058a159427d82d5012e126c25c8a190465045e120860f0be2045c0a4814c8033041c04088cd11f608cc04680190315035e06b85d9025209cc03641298192044e2ec832e803b17640408241003a0054013811301ce04a42ed869314b208cc160816881af032408380d70465041e04082410f322b2206bc0c901ae02042c8810711f6183446188cd03120b14030808d0492083c0d4418984821a4c31c811b0ab2179c2f841078192035c2ec8081048202340838d0d2972040408d811702260e1c12482c50f4a03b4197816700f6138404d41078ed2023421f8b1f035211940b440d78102033e12088dc8193041c04682490192063c0c48081019e025c08387c50cf208cc21081af040e2b2433484591686066c0cb80d70c9602040468387035213f416280f50d46156206bc0810cd2165c103877301ae15fc33c808d0ca206a427e82c50a1a064a0cdc081147e0b4209ec081011a08d409e8428831f062404080cf012e041c0648ac90cd211640c7823301ae15fc3e2877302d2020433485970cf2081c23285c31686064e9ec8fa0831f041c0114189820e008c06780c9078602340c983a7074a10a40da81790352213411986750bea061406b857f0cc216443b98885138e204440e81890c5e07dc0fc892f17e647cc4e589ab268a1be4490879d131636ba0c4c8850cea17d4330859104261454493891f148224543198daf09164d120bcc081118623ec9f68232819f041c1ec8179011a08d456380cf049105e60bc880b0192161408383d90786020430186692412528c0be8493011a08d42148249036a4cec216417982f205de0bb81ae82f3041c1ec80c90786081c0c4808d0492020433486030b0a1f1433c823316861dcc0bc8831224d062608383d9078608640468235158e0614046823508522b1c04185ae820f0f6c0c4810682f305e447d41078102066c0d6810711f6063c56441078102066c0d683c3011a2b24083849303260a5421441078466066c2ec8169040e020404b84050cd6041c3c2878d068a0e1c361410792f614d4a0e8507020e0ffc13f41ad889a528a0cdc23302d2066c04080c90f8a0f0c0468ac710621134168948d071200aa0cdc80b0102025c1e1808d0b22063c47d88c310ee064c0c2886f0bea26fc4e488f9085206a40da884d0cea07444e5807b097d064e1ec8191811a08d20c7c23307b202340c5d3ed0469062647d80c907b20f0c0bcc08d046a51a421440c980c202040bc823d1216023456380c9003302040468233118e10840d48019035d05e60408061000e00341e1808d02f223ec0bf8189031a528c0be8493046a092421482c50ace06b20c4c081000e11041e1880b010219a43018007001a023411a824908520b140da856701ae13ec423893924c226ac5b2417f91f60f0c0468ac9046a10a40da9243046505e6257808082ef1084119416d8d26000c2c280968103023411f8233010205a621081ae82bb0f1c47d415987b20ee20a0cf450fa63d0a09cc585093e15cc162413387f210546c74121835e3cac72e83ef0ca2188c78d4067882a019a08ec133076903f6384810c81630f6c462404f809e056405883e504a903e62c1824281630564058840081c711b4068c3e108d1013e0ac8401009e0a9c05bc00705a1013e0ac8401009e02c6003825e809f013c2f18ee90ef5013e05e81590162013c21240b1a31602f40ac825f059a254c0ac83e3080210bc212825503360f74a83408587d2343a026c1cb12ad011605381668087160c413403596ba03b4172402f831205aa009c11b02c9000e009905500060ac415780348027004c026802f001e0c640ea90330006419c265826d127625dc8d983b10dae010c82581d3008a03cc119808520ea021c45388ab11760fb422b8121057605dc1ca805b0d363f0438c8289207d021e3d78296810b00bc819800320ce) (q (ReplayFast.packedGroup 6 0xa5404480f10732013417ac5c505e90a6e0df89ce809b0e240788391068e1e2c3c68785008a14941cc89570396235414a80a707920adc14d804d16890e5e1c480f107220d1c3c58361072e0f244ab4399871203c41c883470f160a5a1cbc0f106d2011441f838907220d1c3c5878d0f0a149433c866b11be025c29b824104da142406d812b05e90d8605386ac808b0e240788391068e1e2c022866b012e0e5c1b485370c9a1414171836109410e5e0228097071203c41c883470f160e5c4868361014e03421cbc0f107120e441a3852708960a54022809711be19ac3c593f90f1a1e1429284d301ea04640a78d0f08d20b6437f8be6808b0e240788391068e1e2c3c68525072e134c28280f50232046c08a8045033a02941bd8469052a0224225852d0dfe0dcc2738d0f117a00b2022c24f00890e5e1c8838901e20d8405386ad052a0fcc0444395904e15bc162439187120cba161c2c3035d0d864de8afd0dfe086c486836085c30b8430f431d863a023216bc2cf05ae08fa078c0f1071308cc215808c870f230c12c437b833a029422f43698c6e191429b4363806610ba1b0c29501a50b2e74f804702c108c6165823109ae2c6206dca2f0a7a0582048c2c1035d013604883f101b60134234435788961ab21a9cec31d8a1f347654351898e04642ac4347852a01b21a2c0e128de2412188c02100960c442364341945e04b219dcec31cf204c473643398ca22f9c45a826e848713fc41f824286630944001432dab0e0fb486b90d50f8e4362193c12f1f3d0c7e1dc836113290c5e5cb871105e10c46136806a841f06bc1e783d90772103c10742f9a56a1e9217bc25107390bd6053816085e32e5c41e42ed8dc61b7407440d981b206ba175c6cf07710ba625b818a85cb478c0d7414d97f60532101c0c1003e080c59b42df8d7e0ee210fc3430bd6087c32842d587b60dea166c3fd04dd0ace40582b2859301b4187805109e906ae21381aa8577030c15cc06902490ace38f8d071b090a8e5ae805102150a760418190853710c4068412982520ee214ac273027500de01b81ae852711940d7428d805606ba144cb97116e1d9a143c4f7011907e619c806083cf10540f0c8fb04662b1c0fc865e8353105411a81e103ce11440d4428580ce08ca13fd593104d09de87b88a321f509d618a80c3076509c603381ae84db301c5cb82d084cf161c2b9824284cb118c0d7423f847e1ab212fc7e900c108fe1b183568433009c092400d801a51e210bc00d28f5027e006809e8427003434e4211801a2092107c00d0b81080600685aa83fb003416f41f9801a1532072c00d01c907de006832c83eb003425e41e7801a12b20ebc00d08c1074e006843c83a3003421141b1801a2e520d6c00d086d038600680e0833700346314193801a326a0c8c00d1779063e0068c788317003462141898f2a28f20c2c6e30f2105fe1f5811d07da31720b8c17112ad05e64728f2a82ef10cc24e4169866209dc036414d80de2cda094c00d025103de07b87a4827f025c301846c82770034119844f0253109c3bf411389e240ba07cc56d01f102060068080803b188c31f86450a7a04ac0158bfb0039035e7f88fed0f8e3fba064c585018f0954001409b801a113cafa8704811b00343bf408186421dfa03ec3e10862095a00ec64d0c7e19141fa876d272d0066805902906ee42ca006c233018e0f640c8801d00fa00640e6824b010200341628567000501fe49c89aa801b0034030857f000501f600e8019039a092c040808d00fa0074040808d01364c4c03f8061001a044a03fc01d003207341258585000501f646f8248803b023409482490102007403088c7027e020403f80c90102007403088cd11f608cc0bb932900fa04ec06b84fb0cca00640468169126626ac28d8543029905a6040807f003a018446688fb02d204ea0bbc08100fe007403088cd11f605dc09d407d8ed201f400e8061067205e43cd84390fed05e6040801d00c201fc11988cd11f604ec9948177948605a6261809a829b4be40f0401d810201fc06b801d027e13f4119413d8aca13ec28d8a1f135212e450795b508d10076040807d012e08cc3b980d70aca1f1427d866500fe19a42ec8129003a146c2908493019a528c424832f0331007604088c3003a06cc4d589d5124204f209fc08d035104ee040801d0366064203fc081003a06cc0bf8129010200740d98019011a230c11981e1046a092456381a908320f1c1d7407d8bb20cbc06b84bb0252020400e81b3011a08d412485ff0cca13ec2b0813b158e180c334807d027e01fc0a688330d66448c1dd911e829b02045ae8142827f1da44ce80c98926050a03ec081003a06cc04682350bfe00640f080d709760f0c21483db00fa23ec0d4871f0192018209dc08d02520924040801d036608d400c81e1036245ba094c081003a06cc046813b02522b240bc82348253176419780810b3e04ec119800700c2230c47d81290e3e17f406b84bb0ad6176407885110ce600740d9808d0a4a10840d7845d046a09cc0368b29027e125c26f89a5134223e4514813d878604f209fc081118623ec0468ea92156566c37f955f085104a6094813b8102001c06b853f003202340f080d503522cc421483c705a104a60538081012e1764078801d0366023446188fb046605dc1c382350252) (ReplayFast.packedGroup 6 0x9be1f4862284c3170c0d7425b8f8a53e2129c7c52a1509063e2950084631f14a7e422f97ae018210cd4ab035d083616c81ae84171f143c94209a4d206ba103c279035d081692d81ae83d3482c0d741df971a06ba0eec7c52571070e10481ae83830fa410641bf912e06ba0dbc8c700c106a63f2806083431ecc03041858f5601820b1c207035d04d63e287bc82471f143dd41118f120182087c409035d03c620381ae81bb102c0d740db86aa06ba067c3f5035d028e1ad81ae80f31f14168406f8f8a0a5a035c3e904dd01661ec8128809b48cc1d6806f024901060108218805f00841368a2e80570f6c43c83d1063d007638d81fc800f0e440788007003a00bc015866b04b2043c37180410f7e0bbc1db84e710820a540a782b6808300bc078802b0cd6043c29386e3000e007412c86790a4a0b4402095c906a24b7408a814f0bba131402c81d504b601343ad9325171a21dc3b840598dc60a544548057189e04d43bd404d856e01161e8828e808300bc078802b0cd6043c37180cf0cf200740038525008a035402081611d3e11b42cb80590f0a0a5413681d50186013202cc061063a0444170404181e208cc003801d005612cc067866b035206bc06a82d1005e043c37181f70cf21494022804b08da010456b8999011e1f9a020c6e3009611b42cb85270cd619e42928785052a0c440ea82c1264a06fc5a6910121460db41dc402f800e007414b802f000e03c400e8061008a19ac067853703ee14143df80d505e64432017c0070056033c0de801d07a20b42015c007052e00760788045022e01e429c801d03be0aa4118401d81e2045c03c8a14800f03c4292801d0656045c03c85390f0e1e0400387e511a9001e00e80f1022e001c232877a803b001c067801d08ca068200ec0f1000e033c00e867d008a00ac017877b068e1e3414a852d08da075412d859710d609842cc402f8cfa225c23b82071dd200bc0888c3105ba010413a402f868e1e348e4859708d900ae0788007019e007402280150096015c255825b02c201b40ea848100d5007607885250a72011400e81d502221e343ad802f172e00ac00a889500b20264035405981320582015c0f10a4a14e4022801d03aa04443c6875b005e2e5c003805901ba096c1028ba90055016601780f1008a14e400e81d502222a940038525024600a4241814f00d500ae0788aa50a4a14e400e81d50eb60114088878d172e00bc4ab88d506d2001c33e887f01b60164015802908ea0d7c5fd886480b303c455285250a7200740ea875b008a04443c68b97005e255c2c6887511aa001c06e825b176235245888afd07b6094a017c0f1008a14e400e81d502220da455280070cfa1194186866b034100760788539115200741c480f1000e3ba4017401d800e3ba4078816304820682003c0f104660114003801d071201640b0827100d714941a3878d0f0a2e5c44b939700d606dc05184a706021022051c1d501361bfc43e8c1481370adc95c8b8107524b42035c897005214941a3878d0f0a2e5c9cb867d0a5a149c14a81d500d60adc95c870b170211fc9688dc3005a0f4c25484d480d71bfc1b9821b182a4c9443b939080b303c41c4809b071208cc02c82c104e101660788007003a0e241a3878d0a4a1e145cb88a9014606140b18691118612cc335867d112a225c9cb81c1121a1c2403581c3009601620e1c0f10a4a01142368369036e036c18d87a480d719ac2cb917b00d628c40e181dd05b24724a4641c1808a03c4282872706a2041c29b84a900590616335804501e2053c0618799020e501a051c0a302c6037403480c3272e501c3db80990059028e051824e8083010429c806d021e4cfc375866d08d90106030811103aa1b940e082ad04162a3c02081e882231d6c4548c93030a08c2003c0f1000e045c03c8539142a077c051824f0f7204440b141df82c2044416b41178f160d1a00ec38901e222ec00e88c3117219f4119811703be0754046822d884e09cc1dc41df90fa03c40ef834711521494022822d165208bc38782b70516503c0b1428b83d6093a117c0f10e22406c14f8160845b166c11795d083bf08b40b0816303be093a117c59b0d62175c06d810c822f03c41a388bb003a230c45a85252b924b742628b29022e461c1fa858d2721045e07881d5055203c40b383e5049d007645a804511f6018438f867d01e2255c335810f003a141496e85370bba1314371829b182a07540f48294821f0c545468346803b255c1198061008a03c400e81170ad6261200ec0f1003a026e14a81d4809b03c425a81610d2208ba00ec78d0ed2255c259866b117222d433e80f10a4a011428888a9009a0da429b897d139e016404d84b502c21a4400e409baabe23ec030871f0bfa01eca03829f056a0dbc087835d06d60b141a2856b21550166165809900b1013602280f10a4e0a6c2cb846d00963a7c0b0404581e20e241c88525068e1e143c6878b008a20fc1cb8295089a0224225852d0a4e013433c84b311be090416682f51186235414d859d0692068c145839301350bd606a82d103ee0bd4137829b037a0fd41e3809a85eb0e6403042cd809a237c12080f107120e441a38397052a0224022883f0f16018417a80d505a207dc1668399a1ca44343ec83c922210bd61c480f107220e5c14a82f5011101361c88389072e)))) (q (q (ReplayFast.packedGroup 6 0xf4c0408353059e02ec166801f016200bc03788b504d20324ae4822b166d0326000805901d20e24258800701020d4c1e980bb0162007c03788b504d208cc0758267066202341118415009902ee000805901d214c41c484b1000e0204167835307a61e14185878d01e602d401088dd0d2200bc096883f17f204e41e040b5800e0324063883f04cd02c6000805901d20e24258801f079a01bc0b883dd0b31007e000805901d214c41c484b1000e0204167853304fa21c4ae4813901ca3f72000c01f042619ac000827d09820e2418480eb00e601ac96e407380b2001ca0880e50272035a035c0072b92131c59b401f842619ac0008c9d04fa13041c480f3003e1bd40f788bb0a0a45743938549076e01ac35d80fa803f084c335800104fa1304003801f2822485c07288c311f601cc03c83f1023d01e602c80070b0a1c7c7f64073871203cc109866b0002130400f835f0c1e485c45981b9116e230c64e827d0cf20bec184830501d63034081859d0bd60e5c3848b93073e043409a844d2a0e0f64175401f84260004260838906120c6411980cd000e4a84249801f0202155408f8585028a0f641f28911077223ec40b8d06803f0e2410984c105f603ac079915d0e4e131c00f810305ae00b200fc2130982001c269858522ba1774393866b000209f41c4830501d60a2c93281c1073e05cc44e81588003084c2608679071203cc00380010042237400f915d2b92134c39385d70bce17942ee8585068201cc5d8829707d6020c1c240738982088c45d83b71321007e1c482130042000426082fb06120c14119801f00e6019c1198389000e0b2c09c80d5135a42bc86c9125011a02d43b5842712aa0afa039c01f0712084c010800109820bec18480eb01e602c414b89d717f5007e10980210dea007a010c4c10cd605b4003401f80020d0c3cd8213098219e41c482fb06120c6407580f300b2001c1af921707222fec5048b6f118619343278b9311f6124c09f8289090e02ec25c85850e3e1f7c2fe89a28003084c260866b07120bec18480eb00b2001c01082b9282221ec03c88dd003e01cc11081ef034602c417185d30002079e2c28468834719ac1658403021e02dc32583db07a229da058c0590466001c0f4832c80f30e2409d86b50d5e1a9401082990426130417d830501d603cc02c8007282221ec0a688dd003e01cc1e183db03de02c418b807881631ac4383921722f60b2c0d189812c3a0e4a010c2130cd60e2418480eb01e6001c95080210d4a1ad4262813f03ce4b74349859d0e0e121c125402184260e2407980210b3a165c0f381a3016100861c4821301d6001c10181e700422cdc46e81ef05c2275a0f3c4c10cd60e240798059000e1bec351824b11be0e1c2c288fb0e3e19740f342038426001c1c48309254219e407580f3003e080c59b896511ba07bc145883f025a090a145c4c111660eda121c3890426130417d830900b2001c41f8585065a0f5420142138712128c043c3cd000e021c0ecc3e50191021e003851103b215cc2c382670a56090c07a811f04aa134c1c480f300b2021c1e688bb093a143c438411f80b202a408f41d980060764003411780b20f2c23381cb079901661198059060213043358007022e05b6125816c83cf08d40f980be822f0c0426082b50562001c08b81e70b0a020411980071e461054041823483cf0ad4180887d09820aac15882330e26001c04b80810426124c22681e684270d74119800708be0f0407a81e9882a084a08bc30110fa130433582b502c60f5c218841100f20b2c13181e90516045a1ebc4c100f213040038585051a0f5614e80088603001c1ea825510fa0f3418043d584661c4c00383d907ca0ee447d881710ce28ac8a983cd032a27bc41343d38cf219f40374301832a13040038043000507a60b1867f03d2177c42b83008783144484783c121cd0f2e04b846687930f6c09d41d9835e0952058c0b103b106be1f283cc809b01340d7402f8f8a00ba015c3e900550eb61d681ae822f1f145be409b8f8a026a030c11700c104de3e28136870f1f141c341ff8f8a07fa107c3e9041d0a8e3e282a284db1f14136412187d204820c4c7c5031105de0bb806082e31f140b840d58f8a0352043c7c5010d0f1e3e28c1482d305a403041998f8a06620fdc3e903f601821ddc3e90889061e0c3806082d70fa40b5410b8f8a042a1dbc7c51739084e3e28212876b25ac0d743af926201821d2c7c51081060e1f48182874316cc030439f87d226ea1cec7c513650c361f4830c87330fa438142018f8a08021cbc7c50ed90e463e289bc86e71f142c6435f8f8a2aba1acc359035d005e00b806086bb0fa43bd435b8f8a24321aac7c508390d463e2879486971f1456f43498f8a2bf2081c103035d0c9619281ae85c71f14171401b803606ba016c02d035d0d1652681ae805300a40d7432b959606ba18fc7c5076d0c763e289ea86371f14a8641d387d2074a18ac8a1035d07461f481d086232bcc0304301969606ba17acacd035d03ee07d81ae85e72aa40d742ef961606ba170c3e907ed0b1e1f482c685bb1f1440c42d994fe06ba12cc7c504b10b5e3e2850085a30fa496342cd8f8a0d2a165cee9035d0b063e28d32855b1f1484e429b8b9a06ba14bd31f035d0a2e3da81ae84f32f9c0d742758f8a545a138d41d035d) (q (ReplayFast.packedGroup 6 0xfaa021c9d703bd00e60038585001202d401c871f11f6230c06a829d1e7d00e6003858500b20a7479d402d805a007c1578007010208cc0048001071201641a3852506a607543c6878507a602d4136866b004223743488a2f00720aec09c90f3011a035420a82ee807300041c480070a0a20fc0838537095204b2016c1af03d6327200cc00900022c8c039400980320abc000852507120d1c004806f116e0f340ff80192446001c02182670b0a134c07a80950142072c08b80390059010e003808100021494004806f116e00bc00c92230662031c76190e101260b340dd809d016228242f58555057500660048007079a076400f800100b2006200fc389052900660e5849d01a204da004d22300020e24003866b0032485c1af8391003e010c00480790b0a012414a813f010604dc34987070e120ab4459808522f6012c0ed80208097006490b866b00120e44911801f0086001c03c8585009204fc45982ad00020e2414a81370e16020c46183490b76163c04383190096034c5d5853b070609bc078408780b20ada03cc00900860164356844d01050026021805906ae010c00f8019242e230c1c883490cd6488c00385850092015425488350712007c02182950032485c46180088097001c2c28043003e000402582471e45002600385850002016409d839311f6002438f832700f1012e1c482fd000e1614021801f0032485c461800111f61bd403c817f05960392024c001071201640038539154a14dc24482450c9a04c40978121059e002417e80dc8087006490b88c30002016400380430092012c09b8709010223ec1e582af1399010e00c92172446000402c80070086165c3cc8603116e28bc043844d0a7212841ad408781fa0222021c01907220d7c90b922300020e2402c8007010e14e41b4878506b62e5c38483cb0086022446e4043810e0064000853906b61c2490b835f07220e243c28b9706d2488c021866b2b160082044c1ed0d220d02043c01f00320e441af92170cd6488c0008389052a04fc23681370d26110c38382ad1166021404380430b3a02543d240878032007c335922300020e240038509005214ec021864927b60bf419d8573026502161a1821f0a12121a00fc019242e007c00380190a160004a08808111ba08a41128391242e0e240428295027e020c09b85970e120eaa042c0010712016429c82cf066a0bf4042408380320e440008389052a020c09b408580b20b2c1f6823e8107016409f80e2803f0004003941111ba19ac13e82bb01560abc0ea40198032007c33580010a0a14dc1c48b230f1a012c09f869312be124c3b4800709a60e942c28107025a230c0f188fb01020acc8fe401f803e00041c48019052a0abc042403987121e3401380c11742166c8e4401f8cd60004591801912be141429b804b07121e3409f801f0aaa1a4c14a922300b2020c45d803903de0c7c24240838cd60004282853707122c8c3c6804b027e1a4c4af8785000e275c136802d012200a46df8647008707b4010402d81ee2cda00fc3890f0a1e349118727074a0bd445d802c80330e24335829500b2006438587b70e4e096415b81ef0712000459180590cd60a5400c870b0086001c2c28087056e0bf43db82590806007c00481f7010608f40c840878cd600643db82590712000414a8727164602140b781ef03a2007a021c0590211007e1c48001052a0164003811d003a155404b8468803b000402c80070a2216148848f97219a007484f40198712000459192230f0a048c00f82fd0632230c003828b0032008446e81c70596074c02182db0239010e282866b00b2001c2aa82210baa079c24640198712000459187850246230c47d9223003e0bf4335829504fa327406588bb041e0e243c2878d00b2275c2018b29039e036c1dc81e50031007e1c480010cd60a54591878d00b214945948ae70b3649941868163056e00841e787c880030e2402c80070002007c02184c10102021c16782950a6202241cc82b70136077418d870b0f920a341e78020810f0e2402184c1000e020400f800101e6016404389cd11f6230c90b895f07ca04b2043c389052a010c04b84c1003e00041c480eb01e601640038701010e2fe42aa83cb01fe104c13680fa810f000400f87010086237c04b84c10cd619e402c84d3055a485c09a88b3116e1c2c38484a1090a14a410f80208087010c05d80010712021c2588803003e03ac079800701920ae407c8103054e23ec45d80a904aa2f0407281f51f763ef42b8847307f1040e1c480bb000e032407c804301d60ae400080870962200c25280a904aa02546068c5701ca07dc7de83d1037903ee33d814d0d7223d2064c087003e13ac0d08043000e1624154827b07ca095408982d4808701640008389003e0a5415b80c900020e240218295010e12c400f808900b20adc1cc870b25d61c04294852f0176200c07580f3000e1f0c07c88bb082600b413c807102c60bda064c70b09d60f443e440438176016400380430d5902ee00f8007018e02ec45d80c88177001c1988087018e02ec064c3e5054d02ee1c480eb01e60004258880317f6007c0d088b3017600041c480eb00b2001c14b8163021e0ae409282ff2a9502ee00f8185071212c40fd82c6816356fc165402f917601ba00fc001071203ac02c800701d21e3425887850a62) (ReplayFast.packedGroup 6 0xa6a051c007000209d2050c0012a09027e000825b000d0276003800104a5026e0008241000d02560038001034d024e0008231000d02269318006810f2c340034085800e00049884083800e00041054081a306001a03cd18d000d01d63cf800680e71f3c00340718642001a037c775000d01ae3b9800680cf00044fe800680cb1f5c00340638aca001a030c577000d017e3ec800680b31f4c003404d8f9a001a025c57b000d01262bf8006808b161c0034043826a001a020c7dd000d00e638f8006806b1604003402d879a001a015c001049100a63f08006804f00046c440238012031a00ec0010fc6092200cc123000d0026003857f0041001e04680090002007411980070032008c55f818e803b066c119847102ba001c00e8a2b22a64cdc010401d8bf20064013862110d221b4364802d0ff609740038021006a15f432b933713b247cc3f1801d0052066c1d38449122e52bca1e888f060e1bc49d140278056009a01ac007004215f400c8891031d00b60138007003200ac010857d0cae00743108a1b0d92001c010933713b247cc4b486570afa17e40cd83a7077a112448b839b00ca22bc447888d13ed00ae0f88029902e08ca013c5f900324f140c7401d831e0066046823308e20f640db8019000e095400e800701b206841958293037e00a4026401d836e17dc00cc08d094a23ec00381b704a2351200bc07725a1004e000805108d62d74373818c800f00040468017000e006400e81b7094a23ec0fa81f30026154200ec01d000e06dc2fb401d8032001c00b81f9075a03640a481a900c5006600c8195011a1f8c00c81f904660a5415b80170d5a07e40b2807102ce023421383b90786370c147828107c2093200cc08d0fc6001c45381f9003a009c015829500320ada015c007114e02343f1801d002e009c77e906909ba000a013c1f9002e00ac77e905306ce097c150906b20da009c81e402b80021b740b380ed16b90066000801703f20a5401a801902ca059c088871903420e6405c807105ca04aa00ec493011a1f8c003801703f2007421f809f00560aac11781b706ce097c18783a1245e060c161402b88e6355a00ec017003a000a013c05f05a5007600b808d0fc6001c26c84d71df63c0445d836704663c141558f03084e3bd428b8452803300041768034800f001c00c8826800f0004011801703f2001c0b28013800615d40534007804e004c32b808d002e07e40808c35000e0a0c26880030aea00742e7834e803b000408c811501ea02940ce837b02ce11a402882f92019001e0468013004e30d408c81010cae005c0fc80030aea001c07a80a7032a23ec0b38469065200ac0ce89d90b9202fa009c017004e00740538012804f009c162402b8002375c340801703f217ec34389d9032a47cc35684e300a21e6c0e48281052a093415b82a707c20112013c563002e000a012c001047500762ba80028027005c0fc8012802f023400e88fb002e00ac0128239004e07dc98382328057063c013c001004a08e400b801d11f617e434082850316008c223865703361a1c1e283b50a0627741dc8233058a1e6c4ea8105247500960008023004e005c340824f004a0a1453689d9135e00ac5aa938702021e6c177818e8057005c3408027049e063c162811b075d009e00b801d11f6009c0128845004215d419f8a6d13ba24844ec8969108a06440cd8a27036a11241ba88b0804f00040128285002e1a0412782090202046c0118a6d13b226bc5aa82c4804b0a1400b8681049e007401282090296009c15340258002008c00b801d11f600ac01285f90cae158c3b789d913ba25a44ea8921002e1a0412782850322063c0cd828d108e06d490a8a672576165419e80748057005c00e88a70d020a9a013c325051a140c10380a3035205a41884025858a005c340824f003a23ec08d83af093e1e6c0c78233028e564a00ec01d032208cc431842705bd00860008022803b00040118017094a00740108285002e1a040e6824f0412046c16240218466261c4ec91f30041007600b86810466261c4ec91f3135e0a140e6824f094a00745aa8101041200860cd94af031d007600b86810466261c4ec89af050a073412781f9039613a400e8021085611a4068829507e24d92010c07b0302066a00ec68104120d64080843b08d100660c3808c802f0234004c827002e063c0db8826800f029c0bb40018712001c00084a300c1001e0108007035e002496e84c50bba20fcae485050cf600041c4866b164609f43c6878500d60a5401380c101860bd44c88339003a2b9c1dd40078042001c00c9411018a06bc01040198466002400380670272006419882ef00dd0066003800902720204000838900b21444335827d0032039414a8f4f1fba3fb47e782fd0d9a07f428e4021805a00240008059000e007c05a86790cd6008446e8691007220fc3568469082617741f8802501a62f4429d886b0a0e049423e813901ae035462f8f3e804b00b400480b50042237400f8039107e00ac02c869108d20fc42ee85e70d5a113420980d10cd619e400080070a4e194401288b50452035409c8c811e7d00ae119806702c500961c487850042001c3278043046e0494020802516220bc401580b68073002405a802111ba00041c480070b0a00e459195c925ba1e3411082290bba13144c88043053a))) (q (ReplayFast.packedGroup 6 0x27c2002c013000a005636c82ab056203aa002c00b011a031c1978013014608cc0088005084e0ee413983db07860f6407588fb005a066c0c886e3264200bc89184d922350016063832f0466001411681d4802700544ed80130042035c41340138042024c06680a30ed200640308db3006221f40094035a946168a018c233002243d48918073007244a447d808507b61b8c1dc94a3084e2b1a00cc019012a024c0518233011a00be04b8029084e029c1dc8469056e0f0c1f8828e80330054511871310ce21f447d40158126025406691db13521da411980190042123c031802f00c2124c05386ad01521c043ac808b0589004e36c80f48023202c43c80110e261b6c11988fb10ce288c4d491db00260aac07780cd003200543b480c7013a026c0518303071e0e0c07a800f07f600dc2dc8493004200be331954680330084024806b091d0056009801105560d8c07788790db603b400a80f501fe26049d08143005900560098011055603bc18780bd0542037443c86db01da005441c884b2a1e4744016879903660a1c1b783bf00a6099200ac01300220aac07780ed08620c3c05e82b501ba202c389823310f223ec4338a2b22a6288c8ed838f070609fc36d880b012e005441580f3001e179c1f887a5041a05ea00ac00f0035004e1588011846604a4008823310f223ec005838d0786005419780e70026026c05180d90f32050c069824d056e01dc147401390f200b41c6800b046621e447d80110786005419780e90e02037407680e707060e3c4058017002600e40a188671302288c8ed800f0032010c0df802f011e1e9445d8344805f03a415b92d111760bcc7ca4017814e025c15b801708d1005640580c70fc600cc037804f005610a40ab884700f2021c35688270f320282008c00b02760e34077832f018e2a0c0e2801501f9003e4458415005601ac10a400d865e002e014808c800b009c06382fd01060c0c0068031000a03bc00586cd008a3e94476893b127a0ec44ad92ef001e0042005c0c70d9a01140398fad06f2002a008cf7701923e5a007c4730645002e06386cd042e01cc7d140058eb61c4c0028035001a00c403980c706060bf40b0800b05ce250427c80830eb6009c389800f126a03bc1688067018a0cd423981ad02f20de4641400f8eb600ba005c0c706061d6c0138713005e0912002c00d0062031c18180830eb60bf40138263005e023c0538099001e00e436680c70ed23d3c7f582e7042203bc4a08943015a001400580b31fe60d3448487a500220de40708fb30b7e05d441187fb1fcd00c63ad803b005e003406383030106009c7b690a5053e420c01e80311f9d00f6013803b001f053c007403b8076020c3ad80271e1e136c01790a480771d6c3898035805e1ab2018c03d01be06c2006c0c701060bf4013908f018e0c0c00682fd004e3e32006c0c70eb60bf43898031018e0c0c04182fd01de1b340638045004e031c17e875b005e439c3668fdd0076031c181808305fa098c06190f506f200fc006893b000a002c49280690022403c02387a502ea437c3fd816b0579009e02f8041004e031c17e875b01060c0c01a802f1f16423400486cd009a085c7ed814f20a501361bc836d21da263c86e4035804e031c3ad82fd00be1c4c018c02f059d009e004805f00b200c40138f27008243ac00a829500da014405e909301821c4c13188eb056e016c02e80b925a21e947f083990b8a22ec1d481c301e1009e02f804100b200c48758015052a01b40048155009a00d407d80610f32009a026c009014d00c60048030808b02bc1084031865e005602c804d008a0054599804f20f500560048059009a010402280150e2600c40a88c3302a603dc61f847b223a049c26e883b01c9005600a8c3108f6015c88e4031808a010402680590e2601c423d911d1f560a94375829101ee03fc01890bc80e3011419b87130ec230fc05d81a500e2057c347802d00f612440e580d1008501ee030801c80e30a940ad8732808b010402f8059018243ac6198c2500da1bac02b83b3001203fc05340418012135c389849306c100be3718066805308cc014842702b100a60c8802f046611c41198045078608cc20a8233000600a447d8039012e1c4c00480710336248c04085970cd224e44c18a110162010421f879b13ae0084174818f0cc601ec052826105de202c3bb4081800600a401c80970e26002405f807b102a168a03dd2bb25f62884511807b1352476c45286250c520ccc25c802104ae124c04040298012000c0388191046600bc47d860108e2011401480891422211c4ea942510ce05f44058815078606340c9404580d60082017c1ab0465000e001825507ca00b2001c827008a000a003c02f000d04160ff8006800300041644103800e00041514101827a001a07fc00116b903f60038001031103ee00084ce81f3000423740f78282001a07ac3c7000d03ce000849a81df001c00081988117022c00340eb800e000408540e5872a001a071c365000d037600380010739036e0038001040103661b9800681af0e8c00340d58002089a069c0011831032e0008a6081930d5400340c780020d4400340c58696001a060c0ef000d02fe0008d3c81770c7400340b98636001a05bc00700020b7205ac00105b102c6b3480068157536c00340a980020b0400340a58002) (q (ReplayFast.packedGroup 5 0x4433c8003000e165ca51818d0c0619a436e829500aa1a4c05b80ff061e035423c8287241a086c24f8415058602d40df88d4800f000c47d801f050e08cc0028415084e0ee40088219061e000400380090435001e1198001000e002601085a301561042003c233000a105428181bf084e0ee40088389061e0b0c06e88d5019e0e4c0be819b289a168a001c8fb07120004389800504660044015806b0cc6000c1dc881710ce288c4d4872923b622943168007158e17cc2d38377055642da003d4a30c0619a424982950a4602da001c8fb000e000c143400786d60014119802b00d6198c47d838900021c4c0088ac703ae07842f9886714461ca48ed85a7001e22940d6888712e646944b1821d29da42dc1bf9102800708cc015806b0712000438980050022528c0c686030cd21e6488a84930dba0a540be8381016e035411a8103061e509490680cd043626ac24f80db0a3d000600282330022002c24980030cf2001c000842f0fc6107c1ed81e1050e06343018669037e0e2c0658a828003001c00282330022004c004801104660014003800b00260a54001800101d209dc03290b1225a0de41dc83db078623ec1438017117601e488784730055001e001800b000a08cc0088007052a0034187800101d2009c07188a3215a0de41dc83db078623ec01c8016800f000c0058493000a08cc008842f0fc601bc00e83db07860f6433188fb08520c4c01c8847012e1854563818d0cd20e2c01982af0212036c1fc84fb00fe146a001c003000d004e3429122800f00b40058005046600441f283db077210bc14a832f01d201b41638427020a0144003802b104e0c54035804b06fa408a005c08d0466002c00981ab004208cc47d80ab005a00a4053842b065e00bc04b807c8027004c00885a3294646d401640138022001400586ed046610ac213841507720e042d194290b2e528c0cb819f005a181c902863b0c7a00dc102939104e2006c04888530f4a001c264400b846610ac1164005818e0a5401886e3018e00540058005013e08cc008801911f6004c40b8025020603e41dc805507b20cbc0c680228063002c002809f002a0064119800511f620540088035005900661ed83d10772402c1bc83712a3e426a00ac00b079223ec01c80138146031c119808d00520cbc017802c80130024197400b81521d5400a8095018e002c119876901461b643ad875910fa03d400288fb102e204c15a82a11076203440a8747005a025c00980190932008416286630201006685782c500c60082009d081003209ac01085a3058a004c3cc806300ea253c0a59083210e46547e74019928a004e1d382c500ea) (ReplayFast.packedGroup 0 0xc15880008007000443e802d01ba0e2400080050466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37825 : (runProg 6 (evenMask 217) (s37825,get4 s37825 0) p37825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2928 113),(R Z7186 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z3813,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,Z4998,Z1510,Z1510⟩,⟨(R u43 Z2252 43),Z5671,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z152,(R u92 Z3098 92),Z7398,Z152⟩,⟨Z934,(R Z4124 u78 78),Z934,Z934⟩,⟨(R u128 (R u92 Z1670 92) 128),(R Z5118 u78 78),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨Z2435,Z6182,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3359,Z7709,Z300⟩,⟨Z1128,(R (R Z4412 u23 23) u87 87),Z1128,Z1128⟩,⟨(R u45 Z1904 45),Z5238,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),(R Z6774 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z470,Z3614,Z470,Z470⟩,⟨(R u92 Z1336 92),(R Z4732 u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2066,(R (R (R Z5549 u23 23) u87 87) u126 126),Z2066,Z2066⟩,⟨Z2763,Z6966,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2968,Z7276,(R u65 Z26 65)⟩,⟨Z752,Z3858,Z752,Z752⟩,⟨(R u30 Z1529 30),Z5022,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u45 Z2301 45),Z5755,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u84 Z183 84),(R u30 Z3167 30),Z7464,(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R Z4152 u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1770,(R (R Z5136 u78 78) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2503 49),Z6298,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3434,(R Z7834 u104 104),(R Z347 u87 87)⟩,⟨Z1221,Z4474,Z1221,Z1221⟩,⟨Z1967,(R Z5312 u126 126),Z1967,Z1967⟩,⟨(R Z2650 u20 20),Z6822,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z506 u78 78),Z3656,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1384 u28 28),Z4828,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2175,(R (R (R Z5586 u23 23) u87 87) u126 126),Z2175,Z2175⟩,⟨Z2795,(R Z7023 u104 104),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2999,(R Z7316 u16 16),(R u1 Z44 1)⟩,⟨Z812,Z3882,Z812,Z812⟩,⟨Z1573,(R Z5054 u126 126),Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z5781 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u128 Z3295 128),Z7571,(R u65 Z231 65)⟩,⟨Z1076,Z4206,Z1076,Z1076⟩,⟨(R u107 Z1818 107),(R Z5156 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),Z6442,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z372,Z3493,Z372,Z372⟩,⟨Z1258,Z4552,Z1258,Z1258⟩,⟨Z2000,Z5437,Z2000,Z2000⟩,⟨(R u84 Z2673 84),(R Z6872 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u107 Z551 107),Z3708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1440 92),(R Z4909 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2211 43),(R Z5606 u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2838 u87 87),(R (R Z7062 u16 16) u104 104),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3047,(R (R Z7347 u16 16) u104 104),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4044 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1610,Z1610⟩,⟨(R u45 Z2336 45),(R Z6037 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z271,Z3317,(R Z7661 u104 104),Z271⟩,⟨(R u30 Z1103 30),(R (R Z4370 u23 23) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1859,(R Z5182 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6733,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3555,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1301,Z4620,Z1301,Z1301⟩,⟨Z2050,(R (R Z5520 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u113 Z2720 113),(R Z6928 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u92 Z597 92),Z3762,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u84 Z1457 84) 92),(R (R Z4969 u23 23) u87 87),(R u92 (R u84 Z1457 84) 92),(R u92 (R u84 Z1457 84) 92)⟩,⟨(R u107 Z2234 107),Z5638,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2866 u64 64),Z7114,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2942,(R Z7196 u104 104),(R u1 Z11 1)⟩,⟨(R u109 Z663 109),Z3823,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1516 u94 94),Z5002,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),(R Z5707 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z166 u20 20),(R u45 Z3113 45),Z7418,(R Z166 u20 20)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5122 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6226,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z309,Z3378,(R Z7803 u104 104),Z309⟩,⟨Z1137,(R (R (R Z4416 u23 23) u87 87) u126 126),Z1137,Z1137⟩,⟨(R u109 Z1925 109),Z5244,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z6780,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨Z1343,(R Z4758 u78 78),Z1343,Z1343⟩,⟨Z2072,(R (R Z5561 u23 23) u87 87),Z2072,Z2072⟩,⟨Z2773,Z6974,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2976,Z7285,(R u65 Z30 65)⟩,⟨Z758,Z3862,Z758,Z758⟩,⟨(R u30 Z1533 30),Z5029,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2307 45),Z5760,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3232 u64 64),Z7470,(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z4168 u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1775,(R Z5143 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z6325 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3452,(R Z7840 u104 104),(R Z351 u87 87)⟩,⟨(R (R Z1226 u20 20) u23 23),Z4492,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z1976,(R (R Z5421 u23 23) u87 87),Z1976,Z1976⟩,⟨(R Z2654 u20 20),Z6826,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z510 u78 78),Z3672,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1388 92),Z4837,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2179,Z5590,Z2179,Z2179⟩,⟨(R Z2810 u23 23),Z7028,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u43 Z3011 43),(R Z7325 u16 16),(R u65 Z64 65)⟩,⟨Z823,Z3886,Z823,Z823⟩,⟨Z1579,(R Z5065 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R Z5788 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u128 Z3299 128),Z7575,(R u65 Z239 65)⟩,⟨(R Z1089 u87 87),Z4220,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1830 107),(R (R Z5163 u78 78) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6480,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z380,Z3500,Z380,Z380⟩,⟨Z1278,Z4570,Z1278,Z1278⟩,⟨Z2020,Z5459,Z2020,Z2020⟩,⟨(R u49 Z2682 49),Z6888,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3715,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R Z4917 u78 78),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u43 Z2221 43),Z5614,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2843,(R Z7066 u16 16),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3075 u28 28) u64 64),(R Z7378 u16 16),(R u65 Z115 65)⟩,⟨(R Z904 u20 20),Z4056,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1619 u87 87),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2356 109),Z6054,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z277,Z3322,Z7668,Z277⟩,⟨Z1108,(R (R Z4378 u23 23) u87 87),Z1108,Z1108⟩,⟨Z1867,(R (R Z5188 u78 78) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z6742 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z3572,Z406,Z406⟩,⟨Z1306,(R Z4644 u126 126),Z1306,Z1306⟩,⟨Z2054,(R (R (R Z5530 u23 23) u87 87) u126 126),Z2054,Z2054⟩,⟨Z2734,Z6938,Z2734,Z2734⟩⟩,⟨⟨(R u92 Z607 92),Z3767,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1466,(R (R (R Z4977 u23 23) u87 87) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2240 107),Z5647,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z2871 128),(R Z7146 u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2952,Z7234,(R u1 Z18 1)⟩,⟨(R u30 Z688 30),Z3828,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1521 30),Z5008,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2276 107),Z5714,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z174,(R u45 Z3121 45),Z7429,Z174⟩,⟨(R u84 Z1016 84),(R Z4139 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2480 128),(R Z6242 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R Z326 u23 23),Z3394,Z7809,(R Z326 u23 23)⟩,⟨Z1144,Z4423,Z1144,Z1144⟩,⟨Z1943,(R Z5256 u126 126),Z1943,Z1943⟩,⟨Z2626,Z6788,Z2626,Z2626⟩⟩,⟨⟨Z485,Z3637,Z485,Z485⟩,⟨Z1353,(R Z4782 u126 126),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5572 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2782 u126 126),Z6978,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2988,(R Z7300 u16 16),(R u1 Z36 1)⟩,⟨Z773,Z3868,Z773,Z773⟩,⟨(R u30 Z1537 30),Z5038,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2311 45),(R Z5766 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3237,Z7479,(R u1 Z200 1)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R Z4182 u78 78) u126 126),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1779,(R Z5148 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z6402,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z356,Z3462,Z356,Z356⟩,⟨(R u84 Z1240 84),Z4514,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1988,(R (R Z5425 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u84 Z2664 84),(R Z6857 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3682,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1392 92),Z4859,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2197,Z5595,Z2197,Z2197⟩,⟨Z2819,Z7041,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u107 Z3031 107),(R Z7329 u16 16),(R u65 Z68 65)⟩,⟨(R Z827 u78 78),(R Z3979 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1588,(R (R Z5071 u78 78) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R Z5864 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z256,(R u128 Z3309 128),(R Z7612 u104 104),Z256⟩,⟨(R Z1094 u87 87),(R Z4248 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1841,(R Z5171 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2529 49),Z6713,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z385,Z3517,Z385,Z385⟩,⟨Z1284,Z4586,Z1284,Z1284⟩,⟨Z2035,(R (R Z5511 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u49 Z2699 49),Z6898,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3722,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u84 Z1448 84) 92),Z4925,(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨(R u43 Z2225 43),Z5622,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2850,Z7078,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3079 128),(R (R Z7383 u16 16) u104 104),(R u65 Z126 65)⟩,⟨Z908,Z4082,Z908,Z908⟩,⟨Z1625,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6088,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z289,Z3326,(R Z7674 u104 104),Z289⟩,⟨(R u30 Z1112 30),(R (R Z4383 u23 23) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1885 u104 104),(R (R Z5208 u23 23) u87 87),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u49 Z2576 49),Z6761,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3598,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1314 30),(R Z4688 u126 126),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2058,(R (R (R Z5540 u23 23) u87 87) u126 126),Z2058,Z2058⟩,⟨Z2746,Z6942,Z2746,Z2746⟩⟩,⟨⟨Z613,Z3774,Z613,Z613⟩,⟨(R u30 Z1472 30),Z4985,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2244 43),Z5653,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2879,(R Z7160 u104 104),Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2960,Z7246,(R u65 Z22 65)⟩,⟨(R Z747 u16 16),Z3843,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1525 30),Z5015,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2297 45),(R Z5730 u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u84 Z179 84),(R u109 Z3150 109),(R Z7438 u104 104),(R u84 Z179 84)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z4144 u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1755,(R Z5131 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R (R Z6271 u16 16) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z333,Z3417,Z7824,Z333⟩,⟨Z1201,Z4458,Z1201,Z1201⟩,⟨Z1962,Z5274,Z1962,Z1962⟩,⟨Z2639,Z6811,Z2639,Z2639⟩⟩,⟨⟨Z499,Z3649,Z499,Z499⟩,⟨Z1378,(R (R Z4816 u23 23) u87 87),Z1378,Z1378⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5578 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2786 u126 126),Z7012,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2995 u126 126),(R Z7304 u16 16),(R u1 Z40 1)⟩,⟨Z808,Z3876,Z808,Z808⟩,⟨(R u30 Z1541 30),Z5044,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 Z2315 109),(R Z5772 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u128 Z3244 128),(R Z7506 u104 104),(R u65 Z221 65)⟩,⟨(R Z1063 u23 23),(R (R Z4200 u23 23) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1784,(R Z5152 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6426 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z363,Z3467,Z363,Z363⟩,⟨(R u84 Z1246 84),Z4536,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R Z1992 u104 104),(R (R (R Z5429 u23 23) u87 87) u126 126),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u84 Z2669 84),Z6867,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u107 Z542 107),Z3688,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,(R Z4903 u126 126),Z1397,Z1397⟩,⟨Z2203,Z5599,Z2203,Z2203⟩,⟨Z2834,(R Z7055 u16 16),Z2834,Z2834⟩⟩⟩,⟨⟨⟨Z87,(R u107 Z3041 107),(R Z7339 u16 16),Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4012,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1601,(R Z5092 u78 78),Z1601,Z1601⟩,⟨(R u45 Z2332 45),Z5978,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z263,(R u128 (R Z3313 u126 126) 128),(R Z7620 u104 104),Z263⟩,⟨Z1098,Z4324,Z1098,Z1098⟩,⟨Z1850,(R Z5178 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6723,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z393,Z3545,Z393,Z393⟩,⟨Z1292,Z4600,Z1292,Z1292⟩,⟨(R Z2044 u104 104),(R (R Z5516 u23 23) u87 87),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6919 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3758,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z4952 u23 23) u87 87),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u107 Z2229 107),(R Z5630 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2859,Z7104,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z139,(R u128 (R u92 Z3091 92) 128),(R Z7388 u16 16),Z139⟩,⟨(R u84 Z923 84),Z4100,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1659,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6146 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z296,Z3339,Z7679,Z296⟩,⟨Z1122,(R (R Z4396 u23 23) u87 87),Z1122,Z1122⟩,⟨(R Z1889 u104 104),(R (R Z5225 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2587 49),(R Z6767 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3608,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1325 30),Z4708,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2062,(R (R Z5545 u23 23) u87 87),Z2062,Z2062⟩,⟨Z2756,Z6959,Z2756,Z2756⟩⟩,⟨⟨(R u45 Z627 45),Z3799,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1505,(R Z4989 u126 126),Z1505,Z1505⟩,⟨(R u43 Z2248 43),Z5663,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2893,(R Z7181 u16 16),Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2930 113),Z7190,(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z3817,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1513 u94 94),Z4999,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2269 107),Z5693,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z159,Z3105,(R Z7405 u104 104),Z159⟩,⟨Z936,(R Z4132 u78 78),Z936,Z936⟩,⟨(R u128 Z1671 128),(R Z5119 u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R Z2456 u64 64),Z6186,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z302,Z3372,Z7728,Z302⟩,⟨Z1131,(R (R (R Z4413 u23 23) u87 87) u126 126),Z1131,Z1131⟩,⟨(R u45 Z1905 45),Z5239,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),(R Z6775 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3616,Z471,Z471⟩,⟨(R u92 Z1337 92),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2067,(R (R Z5550 u23 23) u87 87),Z2067,Z2067⟩,⟨Z2764,Z6967,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2970,(R Z7279 u104 104),(R u65 Z27 65)⟩,⟨Z753,Z3859,Z753,Z753⟩,⟨(R u30 Z1530 30),Z5023,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2303 45),Z5756,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u84 Z184 84),(R u30 Z3176 30),Z7465,(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z4156 u78 78),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1771,(R Z5137 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6302,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z348,Z3437,(R Z7835 u104 104),Z348⟩,⟨(R (R Z1222 u20 20) u23 23),Z4476,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1968,(R (R Z5418 u23 23) u87 87),Z1968,Z1968⟩,⟨(R Z2651 u20 20),(R Z6823 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z507 u78 78),Z3658,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1385 u28 28),Z4829,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,Z5587,Z2176,Z2176⟩,⟨Z2801,(R Z7024 u104 104),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u43 Z3002 43),(R Z7320 u16 16),(R u1 Z45 1)⟩,⟨Z813,Z3883,Z813,Z813⟩,⟨Z1575,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R Z5784 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u128 Z3296 128),(R Z7572 u104 104),(R u65 Z232 65)⟩,⟨Z1077,Z4208,Z1077,Z1077⟩,⟨(R u107 Z1819 107),(R Z5159 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z6470 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3495,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1261,Z4556,Z1261,Z1261⟩,⟨Z2006,(R Z5441 u126 126),Z2006,Z2006⟩,⟨(R u84 Z2674 84),Z6875,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u107 Z554 107),Z3710,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R Z4911 u78 78),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u43 Z2212 43),Z5608,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2839 u87 87),(R Z7063 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3052,(R Z7351 u16 16),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4048,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1611,Z1611⟩,⟨(R u45 Z2337 45),Z6042,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z272,Z3318,Z7663,Z272⟩,⟨(R u30 Z1104 30),(R (R Z4371 u23 23) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1862,(R Z5184 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z6735,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z403 u104 104),Z3557,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1302,Z4624,Z1302,Z1302⟩,⟨Z2051,(R (R Z5521 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u113 Z2725 113),(R Z6930 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z602,Z3763,Z602,Z602⟩,⟨(R u92 Z1458 92),(R (R Z4973 u23 23) u87 87),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2237 107),Z5640,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2867,Z7115,Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2946,Z7197,(R u1 Z12 1)⟩,⟨(R u109 Z664 109),Z3825,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1517 u94 94),Z5003,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),Z5708,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z167 u20 20),(R u45 Z3115 45),Z7419,(R Z167 u20 20)⟩,⟨(R Z960 u20 20),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5123 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6227,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z315,Z3382,(R Z7804 u104 104),Z315⟩,⟨Z1140,(R (R Z4420 u23 23) u87 87),Z1140,Z1140⟩,⟨(R u109 Z1930 109),(R Z5245 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z6781,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,⟨(R u92 Z1347 92),(R Z4759 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2074,(R (R (R Z5564 u23 23) u87 87) u126 126),Z2074,Z2074⟩,⟨Z2776,Z6975,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2982,(R Z7294 u16 16),(R u65 Z32 65)⟩,⟨Z764,Z3863,Z764,Z764⟩,⟨(R u30 Z1534 30),Z5032,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2308 45),Z5761,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z189,(R Z3234 u64 64),(R Z7474 u104 104),Z189⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z4170 u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1776,(R Z5145 u78 78),Z1776,Z1776⟩,⟨(R u113 Z2509 113),Z6334,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3454,Z7843,(R Z352 u87 87)⟩,⟨(R Z1227 u20 20),Z4496,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1979,(R (R Z5422 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2660,(R Z6833 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R Z511 u78 78),Z3674,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1389 92),(R Z4847 u126 126),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2192,Z5591,Z2192,Z2192⟩,⟨Z2815,Z7031,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u43 Z3016 43),(R (R Z7326 u16 16) u104 104),(R u65 Z65 65)⟩,⟨(R Z824 u78 78),(R (R Z3918 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1582,(R Z5067 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z5794 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z244,(R u128 Z3300 128),Z7576,Z244⟩,⟨(R Z1090 u87 87),Z4224,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1833,(R Z5164 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z381,Z3501,Z381,Z381⟩,⟨Z1279,Z4576,Z1279,Z1279⟩,⟨Z2021,Z5461,Z2021,Z2021⟩,⟨(R u49 Z2687 49),Z6889,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z559,Z3716,Z559,Z559⟩,⟨(R u92 Z1445 92),(R Z4918 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2222 43),(R Z5615 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2844,Z7069,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3076 u28 28),(R Z7379 u16 16),(R u65 Z116 65)⟩,⟨(R Z905 u20 20),(R (R Z4068 u23 23) u87 87),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1620 u87 87),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2357 109),Z6056,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z283,Z3323,Z7669,Z283⟩,⟨(R u30 Z1109 30),(R (R Z4380 u23 23) u87 87),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1877,(R (R Z5190 u78 78) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R Z6748 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3575,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z4648,Z1307,Z1307⟩,⟨Z2055,(R (R Z5531 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2736,Z6939,Z2736,Z2736⟩⟩,⟨⟨(R u92 Z608 92),Z3769,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u30 Z1467 30),(R (R Z4978 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2241 107),(R Z5648 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2873,(R Z7152 u104 104),Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2957,Z7236,(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z3829,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1522 30),Z5009,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2277 107),(R Z5715 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u84 Z175 84),(R u109 Z3143 109),Z7430,(R u84 Z175 84)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4140 u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1731,(R Z5127 u78 78),Z1731,Z1731⟩,⟨(R Z2483 u104 104),(R Z6245 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z328,Z3399,(R Z7819 u104 104),Z328⟩,⟨(R Z1145 u94 94),Z4424,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1949,Z5268,Z1949,Z1949⟩,⟨Z2628,Z6789,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3639,Z488,Z488⟩,⟨(R Z1358 u94 94),(R (R Z4799 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5575 u23 23) u87 87) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2783,Z6979,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2992,(R (R Z7301 u16 16) u104 104),(R u1 Z37 1)⟩,⟨Z774,Z3873,Z774,Z774⟩,⟨(R u30 Z1538 30),Z5039,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2312 45),Z5767,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z201 1),(R u128 Z3239 128),Z7481,(R u1 Z201 1)⟩,⟨(R u84 Z1034 84),(R (R Z4184 u78 78) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1780,(R Z5149 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z6406,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z357,Z3463,Z357,Z357⟩,⟨Z1242,Z4516,Z1242,Z1242⟩,⟨Z1989,(R (R Z5426 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2666,Z6858,Z2666,Z2666⟩⟩,⟨⟨(R u43 Z521 43),Z3683,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1393 92),Z4860,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2198,(R Z5596 u126 126),Z2198,Z2198⟩,⟨Z2821,(R Z7047 u104 104),Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u107 Z3033 107),(R Z7336 u16 16),(R u65 Z69 65)⟩,⟨Z828,(R Z3980 u78 78),Z828,Z828⟩,⟨Z1591,(R Z5072 u78 78),Z1591,Z1591⟩,⟨Z2329,(R Z5866 u126 126),Z2329,Z2329⟩⟩,⟨⟨Z257,(R u128 Z3310 128),Z7613,Z257⟩,⟨Z1095,Z4252,Z1095,Z1095⟩,⟨Z1843,(R Z5173 u78 78),Z1843,Z1843⟩,⟨(R u49 Z2530 49),(R Z6715 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z387,Z3519,Z387,Z387⟩,⟨Z1286,Z4588,Z1286,Z1286⟩,⟨Z2038,(R (R Z5513 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u49 Z2700 49),Z6910,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3733,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1449 92),Z4927,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2226 107),(R Z5623 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2852,(R Z7101 u104 104),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3080,(R (R Z7384 u16 16) u104 104),(R u65 Z127 65)⟩,⟨(R u84 Z920 84),Z4084,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u30 Z1627 30),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z292,Z3327,(R Z7675 u104 104),Z292⟩,⟨(R u30 Z1113 30),(R (R Z4384 u23 23) u87 87),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z1886 u104 104),(R (R Z5222 u23 23) u87 87),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2577 49),Z6762,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3601,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,Z4692,Z1316,Z1316⟩,⟨Z2059,(R (R Z5542 u23 23) u87 87),Z2059,Z2059⟩,⟨Z2748,Z6944,Z2748,Z2748⟩⟩,⟨⟨Z618,Z3793,Z618,Z618⟩,⟨(R u30 Z1473 30),Z4986,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2245 43),Z5657,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 Z2881 128),(R Z7161 u104 104),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2962,Z7270,(R u65 Z23 65)⟩,⟨(R Z748 u16 16),Z3847,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1526 30),Z5016,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2298 45),(R Z5736 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z180,(R u109 Z3151 109),Z7439,Z180⟩,⟨(R u84 Z1021 84),(R Z4146 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,(R Z5132 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R (R Z6272 u16 16) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z335,Z3418,Z7825,Z335⟩,⟨Z1215,Z4460,Z1215,Z1215⟩,⟨Z1964,(R Z5275 u126 126),Z1964,Z1964⟩,⟨Z2640,(R Z6812 u104 104),Z2640,Z2640⟩⟩,⟨⟨Z500,Z3652,Z500,Z500⟩,⟨(R Z1381 u28 28),(R (R Z4819 u23 23) u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5579 u23 23) u87 87) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2787,(R Z7016 u104 104),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2996,(R Z7305 u16 16),(R u1 Z41 1)⟩,⟨Z809,Z3878,Z809,Z809⟩,⟨(R u30 Z1544 30),(R Z5049 u126 126),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u109 Z2316 109),Z5776,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u128 Z3246 128),Z7507,(R u65 Z225 65)⟩,⟨(R Z1064 u23 23),Z4201,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z1789 43),(R Z5153 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z6430,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z365,Z3488,Z365,Z365⟩,⟨(R Z1251 u87 87),Z4540,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z1993 u104 104),(R (R Z5430 u23 23) u87 87),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u84 Z2670 84),(R Z6869 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u107 Z545 107),Z3691,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,(R Z4904 u78 78),Z1403,Z1403⟩,⟨Z2204,Z5600,Z2204,Z2204⟩,⟨(R Z2835 u87 87),(R Z7056 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R u107 Z3042 107),(R Z7340 u16 16),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z4016,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1602,(R Z5093 u78 78),Z1602,Z1602⟩,⟨(R u45 Z2333 45),Z5997,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,(R u128 (R Z3314 u126 126) 128),Z7623,Z267⟩,⟨Z1099,Z4338,Z1099,Z1099⟩,⟨Z1853,(R Z5179 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6724,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z396,Z3546,Z396,Z396⟩,⟨Z1293,Z4604,Z1293,Z1293⟩,⟨(R Z2046 u104 104),(R (R Z5517 u23 23) u87 87),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6920 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z592,Z3759,Z592,Z592⟩,⟨(R u92 (R u84 Z1454 84) 92),Z4955,(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨(R u107 Z2230 107),Z5635,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2861 u64 64),Z7111,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨Z141,(R u92 Z3093 92),(R Z7392 u16 16),Z141⟩,⟨(R u84 Z924 84),Z4108,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u128 Z1660 128),(R Z5115 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6156,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3351,Z7680,(R Z297 u78 78)⟩,⟨Z1124,(R (R Z4400 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u45 Z1892 45),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),(R Z6771 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3609,Z455,Z455⟩,⟨(R u30 Z1326 30),(R Z4716 u126 126),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2063,(R (R Z5546 u23 23) u87 87),Z2063,Z2063⟩,⟨Z2757,Z6963,Z2757,Z2757⟩⟩,⟨⟨(R u45 Z628 45),Z3800,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1506,Z4990,Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z5666,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),(R (R Z7182 u16 16) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2934 113),Z7191,(R u1 Z8 1)⟩,⟨(R u109 Z659 109),Z3818,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1514 u94 94),(R Z5000 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2270 107),Z5699,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z162 u20 20),(R u45 Z3108 45),Z7411,(R Z162 u20 20)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R (R Z4133 u23 23) u78 78) u87 87),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1678,(R Z5120 u78 78),Z1678,Z1678⟩,⟨(R Z2457 u16 16),Z6190,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z304,Z3375,(R Z7797 u104 104),Z304⟩,⟨Z1133,(R (R (R Z4414 u23 23) u87 87) u126 126),Z1133,Z1133⟩,⟨(R u109 Z1918 109),Z5240,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R Z6776 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3618,Z472,Z472⟩,⟨Z1341,(R Z4755 u78 78),Z1341,Z1341⟩,⟨Z2068,(R (R (R Z5557 u23 23) u87 87) u126 126),Z2068,Z2068⟩,⟨Z2770,Z6968,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2971,(R Z7280 u104 104),(R u65 Z28 65)⟩,⟨Z755,Z3860,Z755,Z755⟩,⟨(R u30 Z1531 30),Z5026,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2304 45),Z5758,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z185,(R Z3179 u64 64),(R Z7468 u104 104),Z185⟩,⟨(R u84 Z1027 84),(R Z4160 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1772,(R Z5138 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6304,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3439,(R Z7837 u104 104),(R Z349 u87 87)⟩,⟨(R (R Z1223 u20 20) u23 23),Z4480,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z1969,(R (R Z5419 u23 23) u87 87),Z1969,Z1969⟩,⟨(R Z2652 u20 20),Z6824,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z508 u78 78),Z3660,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1386,Z4835,Z1386,Z1386⟩,⟨Z2177,Z5588,Z2177,Z2177⟩,⟨Z2804,(R Z7025 u104 104),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u43 Z3005 43),(R Z7321 u16 16),(R u65 Z62 65)⟩,⟨Z821,Z3884,Z821,Z821⟩,⟨Z1576,(R Z5060 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z5786 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u128 Z3297 128),Z7573,(R u65 Z233 65)⟩,⟨Z1078,Z4212,Z1078,Z1078⟩,⟨(R u107 Z1827 107),(R Z5161 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6474,Z2522,Z2522⟩⟩,⟨⟨(R Z377 u16 16),Z3496,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1275,Z4560,Z1275,Z1275⟩,⟨Z2017,Z5455,Z2017,Z2017⟩,⟨Z2675,Z6878,Z2675,Z2675⟩⟩,⟨⟨(R u107 Z556 107),Z3712,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1442 92),(R Z4915 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2213 43),Z5611,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2840,(R Z7064 u16 16),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3073 u64 64),(R (R Z7371 u16 16) u104 104),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4050 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1614,Z1614⟩,⟨(R u45 Z2338 45),Z6044,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z273,Z3320,Z7664,Z273⟩,⟨(R u30 Z1106 30),(R (R Z4372 u23 23) u87 87),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1863,(R (R Z5185 u78 78) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z6736,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z404 u104 104),Z3559,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1304,Z4628,Z1304,Z1304⟩,⟨Z2052,(R (R Z5522 u23 23) u87 87),Z2052,Z2052⟩,⟨(R u113 Z2726 113),Z6933,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u92 Z603 92),Z3764,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 (R u84 Z1459 84) 92),(R (R Z4974 u23 23) u87 87),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨(R u107 Z2238 107),Z5644,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z2868 128),Z7116,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2947,Z7200,(R u1 Z14 1)⟩,⟨(R Z665 u78 78),Z3826,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1518,Z5004,Z1518,Z1518⟩,⟨(R u107 Z2274 107),Z5709,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z172,(R u45 Z3117 45),Z7427,Z172⟩,⟨(R Z962 u23 23),(R Z4137 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2473 128),(R Z6234 u16 16),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z318,Z3388,(R Z7805 u104 104),Z318⟩,⟨(R Z1142 u94 94),Z4421,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1931 109),Z5252,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),Z6786,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,Z3633,Z483,Z483⟩,⟨(R u92 Z1348 92),(R Z4762 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2075,(R (R Z5565 u23 23) u87 87),Z2075,Z2075⟩,⟨Z2779,(R Z6976 u104 104),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2986,(R Z7295 u16 16),(R u65 Z34 65)⟩,⟨Z767,Z3864,Z767,Z767⟩,⟨(R u30 Z1535 30),Z5033,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2309 45),Z5763,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z194,(R Z3235 u64 64),(R Z7475 u104 104),Z194⟩,⟨(R u84 Z1031 84),(R Z4172 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1777,(R (R Z5146 u78 78) u126 126),Z1777,Z1777⟩,⟨(R u113 Z2510 113),Z6336,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z353,Z3458,Z7844,Z353⟩,⟨(R u84 Z1238 84),(R Z4508 u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1986,(R (R Z5423 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u84 Z2661 84),Z6834,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z512,Z3675,Z512,Z512⟩,⟨(R u92 Z1390 92),Z4849,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2193,Z5593,Z2193,Z2193⟩,⟨Z2816,Z7034,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u43 Z3018 43),(R Z7327 u16 16),(R u65 Z66 65)⟩,⟨(R Z825 u78 78),Z3926,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1584,(R Z5068 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2326 109),(R Z5809 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z247,(R u128 Z3307 128),(R Z7606 u104 104),Z247⟩,⟨(R Z1091 u87 87),Z4232,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1837,(R Z5167 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R Z6605 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z382,Z3505,Z382,Z382⟩,⟨Z1280,(R Z4582 u126 126),Z1280,Z1280⟩,⟨Z2022,(R (R Z5509 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u49 Z2688 49),Z6893,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,⟨(R u92 Z1446 92),(R (R Z4919 u78 78) u126 126),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u43 Z2223 43),Z5616,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2846,Z7070,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3077 u28 28) u64 64),(R Z7380 u16 16),(R u65 Z118 65)⟩,⟨(R Z906 u20 20),Z4076,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1622 u87 87),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2360 109),(R Z6078 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z285,Z3324,Z7671,Z285⟩,⟨(R u30 Z1110 30),(R (R Z4381 u23 23) u87 87),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1879,(R Z5191 u78 78),Z1879,Z1879⟩,⟨Z2574,Z6752,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z414 1),Z3578,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1312 30),Z4656,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2056,(R (R Z5532 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2737,(R Z6940 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z609,Z3771,Z609,Z609⟩,⟨(R u30 Z1468 30),Z4979,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2242,(R Z5650 u126 126),Z2242,Z2242⟩,⟨(R u128 Z2875 128),(R Z7158 u104 104),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2958,Z7240,(R u65 Z20 65)⟩,⟨Z724,Z3830,Z724,Z724⟩,⟨(R u30 Z1523 30),(R Z5010 u126 126),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2278 107),Z5716,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u84 Z177 84),(R u109 Z3145 109),Z7432,(R u84 Z177 84)⟩,⟨(R u84 Z1018 84),(R Z4141 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1742,(R Z5128 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R (R Z6269 u16 16) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3403,(R Z7820 u104 104),Z330⟩,⟨(R Z1146 u94 94),Z4432,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1950,Z5269,Z1950,Z1950⟩,⟨Z2633,(R Z6800 u104 104),Z2633,Z2633⟩⟩,⟨⟨Z489,Z3641,Z489,Z489⟩,⟨Z1360,Z4805,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5576 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2784 u126 126),Z6980,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2993 u126 126),(R Z7302 u16 16),(R u1 Z38 1)⟩,⟨Z775,Z3874,Z775,Z775⟩,⟨(R u30 Z1539 30),(R Z5040 u126 126),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2313 109),Z5769,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z206 1),(R u128 Z3241 128),Z7483,(R u1 Z206 1)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z4186 u78 78),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1781,(R Z5150 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6418,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z359,Z3464,Z359,Z359⟩,⟨Z1243,Z4524,Z1243,Z1243⟩,⟨(R Z1990 u104 104),(R (R Z5427 u23 23) u87 87),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u84 Z2667 84),(R Z6863 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u43 Z522 43),Z3684,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1394 92),Z4865,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2201,Z5597,Z2201,Z2201⟩,⟨Z2827,Z7051,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u107 Z3035 107),(R (R Z7337 u16 16) u104 104),(R u65 Z70 65)⟩,⟨(R Z829 u78 78),(R (R Z3996 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1593 u23 23),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2330 45),(R Z5868 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z261,(R u128 (R Z3311 u126 126) 128),(R Z7618 u104 104),Z261⟩,⟨Z1096,(R (R Z4313 u23 23) u87 87),Z1096,Z1096⟩,⟨Z1847,(R (R Z5176 u78 78) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z6718,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z390,Z3521,Z390,Z390⟩,⟨Z1287,Z4592,Z1287,Z1287⟩,⟨Z2041,(R (R Z5514 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z6915,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z589 u28 28),Z3735,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 (R u84 Z1450 84) 92),Z4934,(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u107 Z2227 107),Z5624,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2853,Z7102,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 (R u92 Z3085 92) 128),(R (R Z7385 u16 16) u104 104),(R u65 Z128 65)⟩,⟨(R u84 Z921 84),Z4088,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5112 u23 23) u78 78) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6112,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3328,(R Z7676 u104 104),(R Z294 u78 78)⟩,⟨Z1114,(R (R Z4388 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1887,(R (R Z5223 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2578 49),(R Z6764 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3602,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,Z4696,Z1317,Z1317⟩,⟨Z2060,(R (R Z5543 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2749,Z6947,Z2749,Z2749⟩⟩,⟨⟨(R u45 Z622 45),Z3794,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1503,Z4987,Z1503,Z1503⟩,⟨(R u43 Z2246 43),Z5660,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z2884 128),Z7170,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2963,(R Z7272 u104 104),(R u65 Z24 65)⟩,⟨(R Z749 u16 16),Z3848,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1527 30),(R Z5019 u126 126),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2299 45),(R Z5745 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3153 u126 126),Z7442,(R u84 Z181 84)⟩,⟨(R u84 Z1022 84),(R Z4148 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1768,(R Z5134 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2499 49),(R Z6278 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z341,Z3432,Z7827,Z341⟩,⟨Z1216,(R Z4464 u126 126),Z1216,Z1216⟩,⟨Z1965,Z5276,Z1965,Z1965⟩,⟨Z2642,Z6813,Z2642,Z2642⟩⟩,⟨⟨Z501,Z3653,Z501,Z501⟩,⟨(R Z1382 u28 28),(R (R Z4820 u23 23) u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5582 u23 23) u87 87) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2789,Z7017,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2997 u126 126),(R Z7313 u16 16),(R u1 Z42 1)⟩,⟨Z810,Z3880,Z810,Z810⟩,⟨(R u30 Z1545 30),Z5051,(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u109 Z2317 109),(R Z5777 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3252,Z7561,(R u65 Z226 65)⟩,⟨(R Z1065 u23 23),Z4203,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1807,(R Z5154 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2518 113),Z6434,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z366,Z3489,Z366,Z366⟩,⟨Z1254,(R Z4546 u126 126),Z1254,Z1254⟩,⟨(R Z1995 u104 104),Z5432,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2671,(R Z6870 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u107 Z547 107),Z3694,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1404,Z1404⟩,⟨Z2205,Z5601,Z2205,Z2205⟩,⟨(R Z2836 u87 87),(R Z7060 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u107 Z3044 107),(R Z7341 u16 16),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4020,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,(R Z5096 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z6006 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z268,(R u128 Z3315 128),Z7636,Z268⟩,⟨(R u30 Z1100 30),Z4355,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1856,(R Z5180 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6725 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z400,Z3547,Z400,Z400⟩,⟨Z1296,Z4608,Z1296,Z1296⟩,⟨(R Z2047 u104 104),(R (R Z5518 u23 23) u87 87),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u113 Z2718 113),(R Z6924 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z593,Z3760,Z593,Z593⟩,⟨(R u92 Z1455 92),(R (R Z4966 u23 23) u87 87),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u107 Z2232 107),(R Z5636 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2864 u64 64),(R Z7112 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨Z146,(R u128 (R u92 Z3096 92) 128),(R Z7393 u16 16),Z146⟩,⟨Z926,(R Z4116 u126 126),Z926,Z926⟩,⟨(R u92 Z1668 92),(R Z5116 u78 78),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3352,Z7682,(R Z298 u78 78)⟩,⟨Z1125,(R (R Z4404 u23 23) u87 87),Z1125,Z1125⟩,⟨(R u45 Z1898 45),Z5235,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2591 49),(R Z6772 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3612,Z459,Z459⟩,⟨Z1327,Z4720,Z1327,Z1327⟩,⟨Z2064,(R (R Z5547 u23 23) u87 87),Z2064,Z2064⟩,⟨Z2759,Z6964,Z2759,Z2759⟩⟩,⟨⟨(R u45 Z631 45),Z3810,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1507,Z4991,Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z5668,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2921 113),(R Z7183 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2937 113),Z7194,(R u1 Z9 1)⟩,⟨(R u109 Z660 109),Z3820,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1515 u94 94),Z5001,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2271 107),(R Z5700 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R Z164 u20 20),(R u45 Z3111 45),(R Z7417 u104 104),(R Z164 u20 20)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5121 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6210 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z307,Z3376,Z7798,Z307⟩,⟨Z1134,(R (R (R Z4415 u23 23) u87 87) u126 126),Z1134,Z1134⟩,⟨(R u109 Z1924 109),Z5243,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),(R Z6777 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3619,Z475,Z475⟩,⟨Z1342,(R Z4756 u78 78),Z1342,Z1342⟩,⟨Z2069,(R (R Z5560 u23 23) u87 87),Z2069,Z2069⟩,⟨Z2772,Z6969,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2975,(R Z7281 u104 104),(R u65 Z29 65)⟩,⟨Z756,Z3861,Z756,Z756⟩,⟨(R u30 Z1532 30),(R Z5027 u126 126),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2306 45),(R Z5759 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3211,Z7469,(R u84 Z186 84)⟩,⟨(R u84 Z1028 84),(R Z4166 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1774,(R Z5142 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6306,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3451,(R Z7838 u104 104),(R Z350 u87 87)⟩,⟨(R (R Z1224 u20 20) u23 23),Z4484,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z1975,(R (R Z5420 u23 23) u87 87),Z1975,Z1975⟩,⟨(R Z2653 u20 20),Z6825,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z509,Z3671,Z509,Z509⟩,⟨(R u92 Z1387 92),(R Z4836 u126 126),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2178,Z5589,Z2178,Z2178⟩,⟨(R Z2809 u23 23),Z7027,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u43 Z3009 43),(R Z7324 u16 16),(R u65 Z63 65)⟩,⟨Z822,Z3885,Z822,Z822⟩,⟨Z1578,(R Z5063 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z5787,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z237 65),(R u128 Z3298 128),Z7574,(R u65 Z237 65)⟩,⟨Z1088,Z4216,Z1088,Z1088⟩,⟨(R u107 Z1828 107),(R Z5162 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6478,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3498,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1276,Z4568,Z1276,Z1276⟩,⟨Z2018,Z5458,Z2018,Z2018⟩,⟨Z2681,(R Z6885 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z3713,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1443 92),(R Z4916 u78 78),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u43 Z2214 43),Z5612,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2841,(R Z7065 u16 16),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3074 u28 28) u64 64),(R (R Z7377 u16 16) u104 104),(R u1 Z104 1)⟩,⟨Z883,(R Z4052 u78 78),Z883,Z883⟩,⟨Z1617,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2339 45),Z6050,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z276,Z3321,(R Z7667 u104 104),Z276⟩,⟨Z1107,(R (R Z4376 u23 23) u87 87),Z1107,Z1107⟩,⟨Z1866,(R Z5187 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z6740,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z405 u104 104),Z3560,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1305,Z4636,Z1305,Z1305⟩,⟨Z2053,(R (R Z5528 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2731,Z6934,Z2731,Z2731⟩⟩,⟨⟨(R u92 Z605 92),Z3765,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1462 92),(R (R Z4976 u23 23) u87 87),(R u92 Z1462 92),(R u92 Z1462 92)⟩,⟨(R u107 Z2239 107),(R Z5645 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2870,(R Z7122 u104 104),Z2870,Z2870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2949,(R Z7232 u104 104),(R u1 Z16 1)⟩,⟨(R u30 Z679 30),Z3827,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1520 30),Z5005,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2275 107),Z5711,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u84 Z173 84),(R u45 Z3119 45),(R Z7428 u104 104),(R u84 Z173 84)⟩,⟨(R Z988 u87 87),(R Z4138 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5125 u78 78) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2477 128),(R Z6236 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z323 u23 23),Z3392,Z7808,(R Z323 u23 23)⟩,⟨(R Z1143 u94 94),Z4422,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1939,Z5255,Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R Z6787 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z484,Z3635,Z484,Z484⟩,⟨(R u92 Z1349 92),(R Z4767 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2102,(R (R (R Z5570 u23 23) u87 87) u126 126),Z2102,Z2102⟩,⟨(R Z2781 u126 126),Z6977,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z2987,(R Z7296 u16 16),Z35⟩,⟨Z772,Z3866,Z772,Z772⟩,⟨(R u30 Z1536 30),(R Z5034 u126 126),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2310 45),Z5765,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3236 u64 64),(R Z7476 u104 104),(R u1 Z195 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z4176 u78 78),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1778,(R Z5147 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3460,Z354,Z354⟩,⟨(R u84 Z1239 84),Z4512,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1987,(R (R Z5424 u23 23) u87 87),Z1987,Z1987⟩,⟨Z2662,Z6856,Z2662,Z2662⟩⟩,⟨⟨(R u43 Z516 43),Z3680,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1391 92),(R Z4857 u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2195,Z5594,Z2195,Z2195⟩,⟨Z2818,(R Z7037 u16 16),Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u107 Z3028 107),(R Z7328 u16 16),(R u65 Z67 65)⟩,⟨(R Z826 u78 78),Z3976,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1585,(R Z5070 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2327 109),(R Z5860 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z255,(R u128 Z3308 128),Z7608,Z255⟩,⟨Z1093,Z4240,Z1093,Z1093⟩,⟨Z1840,(R (R Z5170 u78 78) u126 126),Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R Z6606 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z384,Z3506,Z384,Z384⟩,⟨Z1281,(R Z4584 u126 126),Z1281,Z1281⟩,⟨Z2034,(R (R Z5510 u23 23) u87 87),Z2034,Z2034⟩,⟨(R u49 Z2694 49),(R Z6895 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3719,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R Z4920 u78 78),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u43 Z2224 43),Z5617,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2847,(R Z7076 u104 104),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3078 u28 28) u64 64),(R Z7381 u16 16),(R u65 Z125 65)⟩,⟨(R Z907 u20 20),Z4080,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1623 u87 87),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6086,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z286,Z3325,(R Z7673 u104 104),Z286⟩,⟨Z1111,(R (R Z4382 u23 23) u87 87),Z1111,Z1111⟩,⟨(R Z1884 u104 104),(R (R Z5192 u78 78) u126 126),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2575,(R Z6758 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z429,Z3579,Z429,Z429⟩,⟨(R u30 Z1313 30),Z4680,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2057,(R (R Z5536 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2742,Z6941,Z2742,Z2742⟩⟩,⟨⟨(R u92 Z610 92),Z3773,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u30 Z1471 30),Z4981,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2243 43),(R Z5652 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z2877 128),(R Z7159 u104 104),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2959,(R Z7242 u104 104),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),Z3831,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1524 30),Z5013,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2294,Z5719,Z2294,Z2294⟩⟩,⟨⟨Z178,(R u109 Z3147 109),Z7436,Z178⟩,⟨(R u84 Z1019 84),(R Z4142 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1754,(R Z5129 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R (R Z6270 u16 16) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z331,Z3412,(R Z7821 u104 104),Z331⟩,⟨(R Z1147 u94 94),Z4448,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1955,Z5271,Z1955,Z1955⟩,⟨Z2636,Z6806,Z2636,Z2636⟩⟩,⟨⟨Z495,Z3642,Z495,Z495⟩,⟨Z1371,(R (R Z4813 u23 23) u87 87),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5577 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2785 u126 126),(R Z7010 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2994 u126 126),(R Z7303 u16 16),(R u1 Z39 1)⟩,⟨Z776,Z3875,Z776,Z776⟩,⟨(R u30 Z1540 30),Z5042,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2314 109),Z5771,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z211 1),(R u128 Z3242 128),Z7484,(R u1 Z211 1)⟩,⟨(R u84 Z1038 84),(R Z4188 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1782,(R Z5151 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6422,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z360,Z3465,Z360,Z360⟩,⟨(R u84 Z1244 84),Z4532,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z1991 u104 104),(R (R Z5428 u23 23) u87 87),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2668,Z6864,Z2668,Z2668⟩⟩,⟨⟨(R u43 Z531 43),Z3686,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1395 92),(R Z4866 u126 126),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2202,Z5598,Z2202,Z2202⟩,⟨Z2830,(R Z7053 u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u107 Z3037 107),(R Z7338 u16 16),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4004,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1594 u23 23),(R Z5091 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2331 45),Z5903,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z262,(R u128 (R Z3312 u126 126) 128),(R Z7619 u104 104),Z262⟩,⟨(R u30 Z1097 30),(R (R Z4315 u23 23) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1849,(R Z5177 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z6719,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z391,Z3525,Z391,Z391⟩,⟨Z1290,Z4596,Z1290,Z1290⟩,⟨(R Z2043 u104 104),(R (R Z5515 u23 23) u87 87),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2712 113),(R Z6917 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3756,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1451 92),(R Z4935 u126 126),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2228 107),Z5629,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2856,Z7103,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3089 128),(R (R Z7386 u16 16) u104 104),(R u65 Z130 65)⟩,⟨(R u84 Z922 84),Z4092,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6118,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3337,Z7678,(R Z295 u78 78)⟩,⟨(R u30 Z1115 30),(R (R Z4392 u23 23) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z1888 u104 104),(R (R Z5224 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u49 Z2579 49),(R Z6766 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3606,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1324 30),(R Z4704 u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2061,(R (R Z5544 u23 23) u87 87),Z2061,Z2061⟩,⟨Z2754,(R Z6953 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u45 Z625 45),Z3795,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1504,Z4988,Z1504,Z1504⟩,⟨(R u43 Z2247 43),(R Z5661 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2889 u104 104),(R Z7173 u16 16),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2965,Z7275,(R u65 Z25 65)⟩,⟨Z751,Z3854,Z751,Z751⟩,⟨(R u30 Z1528 30),Z5020,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2300 45),Z5754,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z182,(R u30 Z3165 30),(R Z7462 u104 104),Z182⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4150 u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1769,(R Z5135 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2500 49),(R Z6280 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z344,Z3433,(R Z7833 u104 104),Z344⟩,⟨Z1217,Z4468,Z1217,Z1217⟩,⟨Z1966,Z5304,Z1966,Z1966⟩,⟨Z2645,Z6814,Z2645,Z2645⟩⟩,⟨⟨Z505,Z3654,Z505,Z505⟩,⟨(R Z1383 u28 28),(R (R (R Z4824 u23 23) u87 87) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2155,(R (R (R Z5584 u23 23) u87 87) u126 126),Z2155,Z2155⟩,⟨Z2793,(R Z7022 u104 104),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2998 u126 126),(R (R Z7314 u16 16) u104 104),(R u1 Z43 1)⟩,⟨Z811,Z3881,Z811,Z811⟩,⟨Z1572,(R Z5052 u126 126),Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z5778,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3263,Z7570,(R u65 Z227 65)⟩,⟨Z1067,Z4204,Z1067,Z1067⟩,⟨(R u107 Z1815 107),(R (R Z5155 u78 78) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z6438,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z369,Z3491,Z369,Z369⟩,⟨Z1255,(R Z4548 u126 126),Z1255,Z1255⟩,⟨Z1996,Z5434,Z1996,Z1996⟩,⟨(R u84 Z2672 84),(R Z6871 u104 104),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u107 Z548 107),Z3707,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R Z4908 u78 78),Z1412,Z1412⟩,⟨Z2206,Z5605,Z2206,Z2206⟩,⟨(R Z2837 u87 87),(R Z7061 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u107 Z3045 107),(R Z7345 u16 16),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4036,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,(R Z5097 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2335 45),(R Z6008 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z270,(R u128 (R Z3316 u126 126) 128),(R Z7637 u104 104),Z270⟩,⟨Z1101,(R (R Z4369 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1858,(R (R Z5181 u78 78) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6732 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3553,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1299,(R Z4616 u126 126),Z1299,Z1299⟩,⟨Z2048,(R (R (R Z5519 u23 23) u87 87) u126 126),Z2048,Z2048⟩,⟨(R u113 Z2719 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z596,Z3761,Z596,Z596⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (R Z4967 u23 23) u87 87),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨(R u107 Z2233 107),Z5637,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2865 u64 64),Z7113,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨Z150,(R u128 (R u92 Z3097 92) 128),(R Z7395 u16 16),Z150⟩,⟨Z927,Z4120,Z927,Z927⟩,⟨(R u128 (R u92 Z1669 92) 128),(R Z5117 u78 78),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6174,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3357,Z7683,(R Z299 u78 78)⟩,⟨Z1127,(R (R Z4408 u23 23) u87 87),Z1127,Z1127⟩,⟨(R u45 Z1899 45),Z5237,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),(R (R Z6773 u16 16) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,⟨(R u92 Z1335 92),(R Z4730 u126 126),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2065,(R (R Z5548 u23 23) u87 87),Z2065,Z2065⟩,⟨Z2760,(R Z6965 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u45 Z633 45),Z3811,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1509,Z4997,Z1509,Z1509⟩,⟨(R u43 Z2251 43),(R Z5670 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2924 113),(R Z7185 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37825 ok37825)
