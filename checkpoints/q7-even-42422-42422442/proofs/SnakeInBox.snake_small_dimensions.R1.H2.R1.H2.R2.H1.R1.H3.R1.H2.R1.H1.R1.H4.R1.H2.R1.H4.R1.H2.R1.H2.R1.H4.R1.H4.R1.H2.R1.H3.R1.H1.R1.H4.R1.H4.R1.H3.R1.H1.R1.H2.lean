import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s30036 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094042155) (lf 711652306692849688) (lf 4094042155) (lf 4094042155)) (node (lf 936861435992506508) (lf 9372063014101892137072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574827) (lf 15973220462) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1006739467) (lf 1008895936929988632) (lf 1006739467) (lf 1006739467)) (node (lf 16443187365) (lf 819741997224230942) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632900) (lf 1826876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 855775192826740774) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 1008913531800387648) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956087) (lf 927851479636181032) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 8560172030501967134728) (lf 614427) (lf 614427)) (node (lf 3252619) (lf 936853181466918972) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777399830) (lf 819741997224149008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302181895) (lf 9150503900445091135552) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 134149814779916) (lf 15906676933) (lf 15906676933)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 7315365925) (lf 1008889885857480728) (lf 7315365925) (lf 7315365925)) (node (lf 8191291231262545068174) (lf 116010826072120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 8560054952304818077732) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167489029) (lf 927831144039825438) (lf 5167489029) (lf 5167489029)) (node (lf 101717107859607) (lf 7379562407478526738462) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 6272532570977943535624) (lf 974919) (lf 974919)) (node (lf 2039929) (lf 7010591503803715354666) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 1080973874818842696) (lf 10268893319) (lf 10268893319)) (node (lf 1144019871287656606) (lf 1008922871206674472) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 936836692819181580) (lf 778319) (lf 778319)) (node (lf 3162383) (lf 114361960628286) (lf 3162383) (lf 3162383))) (node (node (lf 123705863954585) (lf 123151745089552) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485877768) (lf 9372062987713613070400) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 114358739402766) (lf 15503777959) (lf 15503777959)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 107214597963792) (lf 13221666949) (lf 13221666949)) (node (lf 16040419471) (lf 7822284261949826400280) (lf 16040419471) (lf 16040419471)) (node (lf 62127843418185) (lf 1062972118612672548) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 8707691955289546227748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113810124955783) (lf 113262784528424) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953443865) (lf 9371864810638310735902) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 8707601867903835865096) (lf 1630359) (lf 1630359)) (node (lf 9187586568371679461560) (lf 129753781469226) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88520954929289) (lf 1144027563506122787) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115624272032) (lf 8265042165009354391606) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709958062240) (lf 6567806579146423091212) (lf 123709958062240) (lf 123709958062240)) (lf 3359007)) (node (node (lf 10773348921001831055364) (lf 1008911876090232848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 11007164452) (lf 136904835899593) (lf 136904835899593)) (lf 3375457))) (node (node (node (lf 40133315338245) (lf 139651063988240) (lf 40133315338245) (lf 40133315338245)) (node (lf 62125695639569) (lf 9150503878454858579992) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579145) (lf 14966669354) (lf 132505178579145) (lf 132505178579145)) (node (lf 66528306159701) (lf 129753378816036) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035389090457605734408) (lf 954870335600754742) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228358195) (lf 918834384642424872) (lf 4228358195) (lf 4228358195)) (node (lf 16711885013) (lf 792708305234821128) (lf 16711885013) (lf 16711885013)) (node (lf 16779215084) (lf 129754184122416) (lf 16779215084) (lf 16779215084))) (node (node (lf 1302683) (lf 1144050655733727352) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 9150593966940080570422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8707691942095406694412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 31338833174537) (lf 1144026463994478608) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 9150539936938691559502) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 855785095008075832) (lf 16846282987) (lf 16846282987)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 2885984269) (lf 7526983234382605828120) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 122606285062156) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 6789149506826970382372) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403029131) (lf 1080947480969371672) (lf 10403029131) (lf 10403029131)) (node (lf 134152768077988) (lf 1008893184392364062) (lf 134152768077988) (lf 134152768077988)) (node (lf 1098997070630109380) (lf 15570985064) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800679) (lf 8707908129171172032550) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 1080971125838446656) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 1117002666804314152) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 936856480001851452) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282391) (lf 927828389891653648) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 8855365002464456196160) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 6272631653468280750094) (lf 15369543845) (lf 15369543845)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 107212584542232) (lf 4630618117) (lf 4630618117)) (node (lf 12819243179) (lf 7084369463003828371480) (lf 12819243179) (lf 12819243179)) (node (lf 1712209) (lf 950352990869733412) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 6789194542823244169252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112159649513604) (lf 1008913529518686238) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925158) (lf 8265006123018195828766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 738678308946083848) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 101166478721066) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546503) (lf 927853686511222860) (lf 10671546503) (lf 10671546503)) (node (lf 11806208975238779568176) (lf 1117015860944044072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827023) (lf 6493992581253686394892) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 127556503011396) (lf 3522833) (lf 3522833))) (node (node (lf 15101075617) (lf 864791188308672528) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035269) (lf 8855355999663247949896) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 93468420816916) (lf 66528037642341) (lf 66528037642341)) (lf 3375445))) (node (node (node (lf 4764803079) (lf 112163272884240) (lf 4764803079) (lf 4764803079)) (node (lf 1071953479747289230) (lf 9371810764144247308312) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418129) (lf 14161330214) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856689) (lf 1044925280483246116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44531361898509) (lf 123158389325864) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511308769138242404392) (lf 9150512888952648220702) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288981) (lf 6494001586253917896712) (lf 6510288981) (lf 6510288981)) (node (lf 1040507) (lf 855780690384879664) (lf 1040507) (lf 1040507))) (node (node (lf 119307817394313) (lf 1117009266760155220) (lf 119307817394313) (lf 119307817394313)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 8560054939110678544396) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 88859811120682653817520134) (lf 918844280247222288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181295691) (lf 8855365009061525962828) (lf 7181295691) (lf 7181295691)) (node (lf 1080992019110461640) (lf 801734202898137130) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 107212584583192) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 9150512885654113337368) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 1062972119417978928) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1675405039932047444) (lf 765703200144965670) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10134659219) (lf 1080971125167358006) (lf 10134659219) (lf 10134659219)) (node (lf 8254890035) (lf 1080963973643681832) (lf 8254890035) (lf 8254890035)) (node (lf 15101272217) (lf 828737102253850632) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902398014) (lf 855785088431390776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 83565568262160) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 9372062982216054931510) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1044912086343712780) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 26940786647049) (lf 1117005965339246608) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344237589254090412032012) (lf 9150666037728258162766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 114359947362364) (lf 15772246187) (lf 15772246187)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 7315218445) (lf 9150296712871999160344) (lf 7315218445) (lf 7315218445)) (node (lf 100948774286038799349235726) (lf 14161117196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058063) (lf 8707610890496253411364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11476787339) (lf 1144021517937393688) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 15973736558) (lf 729171) (lf 729171)) (node (lf 16712130791) (lf 792726996932493354) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 1144021520621748288) (lf 1677910035) (lf 1677910035)) (node (lf 140200686117047) (lf 1008918473160097832) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056395) (lf 6051171644292049518604) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 13959299132) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104918) (lf 1116979577059786768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 8855392024062220468288) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 7010510423617259749390) (lf 7449927719) (lf 7449927719)) (lf 3424585))) (node (node (node (lf 9463472261) (lf 107215269134371) (lf 9463472261) (lf 9463472261)) (node (lf 11879637135) (lf 7822239225953552613400) (lf 11879637135) (lf 11879637135)) (node (lf 44535523155985) (lf 950360687451242532) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695761) (lf 8707655926492527198244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789811215) (lf 1144021518340046878) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653868811560468630) (lf 8265042151815214858270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 1071944681372106760) (lf 1777815) (lf 1777815)) (node (lf 13872496543862660726840) (lf 11408998442) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1253401) (lf 1080976073842098252) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669808) (lf 7379562420672666271798) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 7674584201973245181964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 134154378182736) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 954863182198259728) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 9150512912042392404040) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 747687708834709540) (lf 62129453998121) (lf 62129453998121)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 123156241842192) (lf 10134560903) (lf 10134560903)) (node (lf 4362477609) (lf 8265042148516679974936) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192721) (lf 122606955495466) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587504) (lf 8707718976887310499876) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 26939175837705) (lf 136352529055784) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288719513) (lf 8855446048566051340318) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 8781397851398063046664) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 1071953475719888944) (lf 2056435) (lf 2056435))) (node (node (lf 7969822190145161576596) (lf 1080987066810892384) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1614019) (lf 8265069186607118663734) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 8560081960708442816524) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 1035927981061849222) (lf 1080973869248479248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 9150539935839179931724) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 936842191719497770) (lf 7449976939) (lf 7449976939)) (lf 3195235))) (node (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089971177395601554) (lf 9150539907251877609496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898653896) (lf 122608297689148) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007283) (lf 6567833615037838524454) (lf 2007283) (lf 2007283))) (node (node (lf 46730922074131) (lf 900827140743299136) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751533025017882) (lf 918839882200645672) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 761939) (lf 101164197019656) (lf 761939) (lf 761939)) (node (lf 1148555360443678942) (lf 1062950674377441336) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805747853) (lf 918817891967762448) (lf 10805747853) (lf 10805747853)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 7674701295563557027852) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 57727112224777) (lf 1117009263874179088) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 9150593983432754987092) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749317144652) (lf 12751994942) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342703)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 4094042125) (lf 900803493189976088) (lf 4094042125) (lf 4094042125)) (node (lf 131405666967755) (lf 14966439950) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 6567806592340562624548) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 864780749256523806) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 8707493781512778776584) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 8560090984400371990570) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 954873085252239432) (lf 2080563219) (lf 2080563219)) (node (lf 12819292319) (lf 1008919572671741992) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 666609714691473420) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 15972810812) (lf 3326217) (lf 3326217))) (node (node (lf 10805829785) (lf 109955994943504) (lf 10805829785) (lf 10805829785)) (node (lf 57729259970569) (lf 9150593972437638709312) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1062927584633257998) (lf 15638257863) (lf 15638257863)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 107212987154448) (lf 10000375941) (lf 10000375941)) (node (lf 16040468623) (lf 9371765728147973521432) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192783) (lf 1004407181514620964) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 8707664933691781955620) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671480971) (lf 107215269134376) (lf 10671480971) (lf 10671480971)) (node (lf 66524816023607) (lf 7822338308443889827870) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827015) (lf 6493992579054663139336) (lf 1827015) (lf 1827015)) (node (lf 136904835801273) (lf 107763548586026) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330573028832560988180) (lf 954876383787122766) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691323553) (lf 8265006136212335362102) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315920) (lf 6272640659568023879692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424537)) (node (node (lf 1368227) (lf 900825483422728208) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 9371900862525073948744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 90170691387428) (lf 136905372803303) (lf 136905372803303)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 136352529055760) (lf 13356032135) (lf 13356032135)) (node (lf 7583834161) (lf 7600977376260437671960) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573321) (lf 1044957720505810986) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 114360215797796) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035244958226898321416) (lf 900827140072210486) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16711688377) (lf 9372026940224896368670) (lf 16711688377) (lf 16711688377)) (node (lf 5973286937) (lf 8560054936911655288840) (lf 5973286937) (lf 5973286937)) (node (lf 16846332141) (lf 8560145030894435418160) (lf 16846332141) (lf 16846332141))) (node (node (lf 1269787) (lf 1117024662070427760) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 8265096208204882935862) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 97865930522636) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 57727112241189) (lf 954875276826345488) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 9371954907919625748556) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 11812470832) (lf 16040960235) (lf 16040960235)) (lf 3211625))) (node (node (node (lf 109960357789828) (lf 900827138058944536) (lf 109960357789828) (lf 109960357789828)) (node (lf 12013838485) (lf 9371954879332323426328) (lf 12013838485) (lf 12013838485)) (node (lf 1728707) (lf 129757338239036) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 828753594928267302) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243039678253408260) (lf 927848738507571264) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4362592311) (lf 1080969471201902632) (lf 4362592311) (lf 4362592311)) (node (lf 680011) (lf 1098953083654209544) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 107764488110136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10335977612) (lf 1080947480969019408) (lf 10335977612) (lf 10335977612)) (node (lf 5302198343) (lf 7600977398250670227520) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 57728185999369) (lf 1144037459110920208) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 9372062998708729348180) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 13959954512) (lf 16175177933) (lf 16175177933)) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 3288686605) (lf 6715326495137909162008) (lf 3288686605) (lf 3288686605)) (node (lf 1062963875027697804) (lf 1004396184519131144) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574799) (lf 16375873652) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 2885787659) (lf 2885787659)) (node (lf 16443187349) (lf 864777994169024542) (lf 16443187349) (lf 16443187349)) (node (lf 102762089264516544363790356) (lf 1062972120357503038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 1044926379994873894) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253525) (lf 1080969471201902627) (lf 1253525) (lf 1253525)) (node (lf 69823350956063) (lf 954873077803057192) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 107761266884616) (lf 1007643) (lf 1007643)) (node (lf 3260675) (lf 1044939574134423612) (lf 3260675) (lf 3260675))) (node (node (lf 10551960982613777399822) (lf 864777994168942608) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 9371864829330008408128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 828750301896310798) (lf 15906676901) (lf 15906676901)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 7315169293) (lf 1080947480969150488) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125297806) (lf 14966587452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 8707628904894762926116) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797105876965343236) (lf 927848736225869854) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669479) (lf 7527136360068471586846) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 8559928836122088685576) (lf 581655) (lf 581655)) (node (lf 66528440393785) (lf 7674674290458467172394) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282175639) (lf 1117002671837872200) (lf 12282175639) (lf 12282175639)) (node (lf 1581121) (lf 1117009263874179112) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 1044923083876270092) (lf 1040479) (lf 1040479)) (node (lf 3375377) (lf 129755123646526) (lf 3375377) (lf 3375377))) (node (node (lf 123708011454623) (lf 131948911853584) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485861384) (lf 7600977402648716738632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 8781695092272004923406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 105564055535632) (lf 13221798021) (lf 13221798021)) (node (lf 12819161231) (lf 8265006119719660945432) (lf 12819161231) (lf 12819161231)) (node (lf 44535388905489) (lf 14161313828) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192074417) (lf 101166076067876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13892837519) (lf 116559171977256) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023593) (lf 7822347315643144585246) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 8781388844198808289288) (lf 2023575) (lf 2023575)) (node (lf 1121531562716496056) (lf 130853293113386) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101715094462601) (lf 1144027568137027662) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624206496) (lf 8855337975369133785142) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709957996704) (lf 6789167508031340363788) (lf 123709957996704) (lf 123709957996704)) (lf 3408159)) (node (node (lf 125355399856260) (lf 1080969471201902608) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302231115) (lf 9372062992111659581512) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 801732003874881574) (lf 136905372803273) (lf 136905372803273)) (lf 3408225))) (node (node (node (lf 40133852209157) (lf 734173610880778264) (lf 40133852209157) (lf 40133852209157)) (node (lf 62126769446929) (lf 9371864807339775852568) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353741) (lf 116010288382000) (lf 132506252353741) (lf 132506252353741)) (node (lf 66528306045013) (lf 130852890460196) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 4228358187) (lf 927841584031383592) (lf 4228358187) (lf 4228358187)) (node (lf 14564368537) (lf 7010555456314998652936) (lf 14564368537) (lf 14564368537)) (node (lf 1999084) (lf 1044932977064640562) (lf 1999084) (lf 1999084))) (node (node (lf 1269907) (lf 1144050653250650179) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 101164465455116) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 57728185999399) (lf 954876376337989648) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468997) (lf 9371900865823608832078) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 1044936279357980728) (lf 16040943819) (lf 16040943819)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 7315218469) (lf 7822131139562495524888) (lf 7315218469) (lf 7315218469)) (node (lf 61028331806735) (lf 1004392886252634124) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 747687702123823140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476770955) (lf 1080971123154092056) (lf 11476770955) (lf 11476770955)) (node (lf 134152768077972) (lf 1080950779504033822) (lf 134152768077972) (lf 134152768077972)) (node (lf 972894631594852500) (lf 15571083368) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 8781695105466144456742) (lf 8523800631) (lf 8523800631))) (node (node (lf 1745045) (lf 1116998271643877440) (lf 1745045) (lf 1745045)) (node (lf 69823216672799) (lf 1144024264971190312) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 8781695088973470040072) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 1044942872669356092) (lf 3350935) (lf 3350935))) (node (node (lf 105014166282383) (lf 954849988058529808) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 9150512907644345892928) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 738668408241160206) (lf 7449944167) (lf 7449944167)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 107212987195422) (lf 2483200005) (lf 2483200005)) (node (lf 11879669903) (lf 7379517368183718068248) (lf 11879669903) (lf 11879669903)) (node (lf 44535523156041) (lf 1004396186398179364) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 792723698397610020) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 8855301933377975222302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827033) (lf 765699906710355976) (lf 1827033) (lf 1827033)) (node (lf 13872496543863466164280) (lf 936842186350624810) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282224791) (lf 954875282128011340) (lf 12282224791) (lf 12282224791)) (node (lf 11806208975238779568176) (lf 1144037459110920232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2089183) (lf 6567779557548658819084) (lf 2089183) (lf 2089183)) (node (lf 3358995) (lf 127557308317776) (lf 3358995) (lf 3358995))) (node (node (lf 123708011454617) (lf 900819985864507408) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455598217) (lf 9150503904843137646664) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738601) (lf 101165002326036) (lf 66527500738601) (lf 66527500738601)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 113262784528400) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176731369614) (lf 7527172385566955733016) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192777) (lf 14966636582) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 1062939679261163556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 26939175854089) (lf 131952334995496) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526455) (lf 9371873817837565493278) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 747672308961034248) (lf 5973385289) (lf 5973385289)) (node (lf 1007731) (lf 936845484885508144) (lf 1007731) (lf 1007731))) (node (node (lf 119309428007049) (lf 1117009268907638868) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 8855355989767643299894) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8707628891700623392780) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 12282290311) (lf 927851479636181008) (lf 12282290311) (lf 12282290311)) (node (lf 5302214667) (lf 9371873843126332932172) (lf 5302214667) (lf 5302214667)) (node (lf 1117020816129425608) (lf 828755800662409258) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 819744752580083736) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289920813158002606098) (lf 9371873814539030609944) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080978823360118984) (lf 14966718512) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16712114419) (lf 7010528451209908797478) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013707411) (lf 1116999922186387510) (lf 12013707411) (lf 12013707411)) (node (lf 4228276267) (lf 1116992771199516712) (lf 4228276267) (lf 4228276267)) (node (lf 16711885001) (lf 7010591485112017682440) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544365527102) (lf 882806686598266936) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805797013) (lf 819738698689216528) (lf 10805797013) (lf 10805797013)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 1062926485121630220) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 57727649128485) (lf 1144027563506122768) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827885064449117683724) (lf 9372026966613175435342) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 127554087092284) (lf 1941613) (lf 1941613)) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 4094042149) (lf 9371657641756916432920) (lf 4094042149) (lf 4094042149)) (node (lf 100949364644900102929465358) (lf 122606285078542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 8781397866791225835556) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 107212987236382) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 7379517371482252951582) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 6051162634893771505672) (lf 729159) (lf 729159)) (node (lf 16712130743) (lf 8560081977201117233194) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080579607) (lf 918844288233209928) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 1117004865827602472) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 639588116927201292) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 1062977062656868412) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104910) (lf 1144001175226662928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874311) (lf 9150539929242110165056) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 765690006005432334) (lf 6912794663) (lf 6912794663)) (lf 3457353))) (node (node (node (lf 10000343173) (lf 139651063988259) (lf 10000343173) (lf 10000343173)) (node (lf 16040468647) (lf 8264961083723387158552) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412361) (lf 1004403882979688484) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 96768029491236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43432789794827) (lf 100066497314856) (lf 43432789794827) (lf 43432789794827)) (node (lf 1515577) (lf 8855337962174994251806) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 10738532360) (lf 1728711) (lf 1728711)) (node (lf 13872496542763149099064) (lf 8560145027595900534826) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31337759285257) (lf 1117004870861127756) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187618913452080) (lf 7527136373262611120182) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 8560027917512914272268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293461) (lf 130857453863016) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 1008906378532012048) (lf 352291) (lf 352291)) (node (lf 128107668906121) (lf 9371873840927309676616) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 765702107344224292) (lf 66527500509225) (lf 66527500509225)) (lf 3473751))) (node (node (node (lf 11208302727) (lf 123158389325840) (lf 11208302727) (lf 11208302727)) (node (lf 3288670225) (lf 8855337958876459368472) (lf 3288670225) (lf 3288670225)) (node (lf 114912858317001) (lf 1004407181917274154) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085498367919390896) (lf 104464611000356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 44531361882121) (lf 139651063988264) (lf 44531361882121) (lf 44531361882121)) (node (lf 136902151184567) (lf 9150593953745941037086) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 91268592222216) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 11811651632) (lf 2056427) (lf 2056427))) (node (node (lf 7969822186296669536392) (lf 1080987068958376032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 8855364996966898057270) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8707655913298387664908) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 26940786663461) (lf 1117002666804314128) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 9371900864724097204300) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1044928582776586282) (lf 7315742763) (lf 7315742763)) (lf 3309923))) (node (node (node (lf 110511187370117) (lf 864774695835664408) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416606373) (lf 9371900836136794882072) (lf 12416606373) (lf 12416606373)) (node (lf 696403) (lf 116012436029500) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 6789194543922755797030) (lf 16712114405) (lf 16712114405))) (node (node (lf 46730922074117) (lf 918839888039215168) (lf 46730922074117) (lf 46730922074117)) (node (lf 11585104751532353863706) (lf 927847081589604392) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 761931) (lf 882780298319200264) (lf 761931) (lf 761931)) (node (lf 1148555360443547838) (lf 12348522552) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 87971266199692) (lf 927825091356721168) (lf 87971266199692) (lf 87971266199692)) (node (lf 8412670170696942895236) (lf 8855337980866691924032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 104463000387596) (lf 7852564517) (lf 7852564517)) (lf 3440961)) (node (node (lf 31339370061833) (lf 1144030862041055248) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713566560397) (lf 9371954912317672259668) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177963) (lf 936856485370658884) (lf 16175177963) (lf 16175177963)) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 7315365937) (lf 918817891967893528) (lf 7315365937) (lf 7315365937)) (node (lf 131405666967695) (lf 116009483894820) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 6789167521225479897124) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42332338626571) (lf 878307491057238046) (lf 42332338626571) (lf 42332338626571)) (node (lf 93696104703966975552176150) (lf 8855256897381701435422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679959) (lf 76974940848136) (lf 679959) (lf 679959)) (node (lf 17114783927) (lf 8707664936990316838954) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080563207) (lf 1008916274136809507) (lf 2080563207) (lf 2080563207)) (node (lf 17114325175) (lf 1080977167783411752) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 738678309214519308) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 16375513148) (lf 3178765) (lf 3178765))) (node (node (lf 12953329823) (lf 112155286634512) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 9371954901322555981888) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 9529950222) (lf 15638257831) (lf 15638257831)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 10939072528) (lf 11074117765) (lf 11074117765)) (node (lf 11476983951) (lf 7379562404179991855128) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 950373881590972452) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 828752495416639524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113810124955787) (lf 109964249595944) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772715033) (lf 8265060166213724373022) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 6789140484234552836104) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 114360618450986) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84628054252196339615170568) (lf 1008919579315667022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288670369) (lf 8855301946572114755638) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 8707610877302113878028) (lf 123709622460577) (lf 123709622460577)) (lf 3473689)) (node (node (lf 1400995) (lf 918839882200645648) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 8855446071655795523656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 936838893184614436) (lf 132506789404873) (lf 132506789404873)) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 139646432731152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703057) (lf 7822338305145354944536) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595529) (lf 1062965521945559082) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315699) (lf 8707908128071660404772) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389073414974177288) (lf 918841538581725238) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16711622809) (lf 9372062969021915398174) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 8707628889501600137224) (lf 8120901657) (lf 8120901657)) (node (lf 16779215084) (lf 8707718983484380266544) (lf 16779215084) (lf 16779215084))) (node (node (lf 253979) (lf 1144046255204073507) (lf 253979) (lf 253979)) (node (lf 55531042054213) (lf 8855392018564662329398) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 828739301277106188) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 31339370061863) (lf 1008918473160097808) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710789) (lf 9372026965513663807564) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 97867272781874) (lf 16846266603) (lf 16846266603)) (lf 3228009))) (node (node (node (lf 900803497552822404) (lf 918841536568459288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443138213) (lf 9150666008041444212760) (lf 16443138213) (lf 16443138213)) (node (lf 1990867) (lf 679996) (lf 1990867) (lf 1990867)) (node (lf 2007269) (lf 8560118003799113007142) (lf 2007269) (lf 2007269))) (node (node (lf 10268876947) (lf 954868685058244672) (lf 10268876947) (lf 10268876947)) (node (lf 4362592287) (lf 1116998268757737512) (lf 4362592287) (lf 4362592287)) (node (lf 1007699) (lf 9127297032) (lf 1007699) (lf 1007699)) (node (lf 3162371) (lf 114361557975096) (lf 3162371) (lf 3162371))) (node (node (lf 10738630796) (lf 1116976278524854288) (lf 10738630796) (lf 10738630796)) (node (lf 6912811079) (lf 7822338327135587500096) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 352267) (lf 1117024657037197328) (lf 352267) (lf 352267)) (node (lf 130306155323533) (lf 9150666047623862812768) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 1071984265401319528) (lf 15906676941) (lf 15906676941)) (lf 3506545))))) (node (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 7315267627) (lf 7084261376612771282968) (lf 7315267627) (lf 7315267627)) (node (lf 1062962225558880396) (lf 14161084424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438324303) (lf 6272640672762163413028) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2885804043) (lf 1080947480969109528) (lf 2885804043) (lf 2885804043)) (node (lf 16443023509) (lf 900806791724859422) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 14966833214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 11140562982) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 1080969474624847936) (lf 14295441557) (lf 14295441557)) (node (lf 4228309023) (lf 1008916274136809512) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608356753915930) (lf 8560226073697495678984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 1062953972912341052) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777367054) (lf 900806791724777488) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 7822347334334842257472) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 855771899660582926) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 7315365901) (lf 1116976278524985368) (lf 7315365901) (lf 7315365901)) (node (lf 8781650092566125265038) (lf 129757338665068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 93469494558756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13758472331) (lf 954870333990141982) (lf 13758472331) (lf 13758472331)) (node (lf 105015642841255) (lf 7600923336363444011038) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 78074452492296) (lf 974871) (lf 974871)) (node (lf 66528440295481) (lf 8560118005998136262698) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671546515) (lf 1144024267454660680) (lf 10671546515) (lf 10671546515)) (node (lf 35738356260921) (lf 1144030862041055272) (lf 35738356260921) (lf 35738356260921)) (node (lf 778271) (lf 10738565132) (lf 778271) (lf 778271)) (node (lf 3457297) (lf 8560226106682844512324) (lf 3457297) (lf 3457297))) (node (node (lf 12953329817) (lf 136347495235600) (lf 12953329817) (lf 12953329817)) (node (lf 114912455614601) (lf 7822338331533634011208) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 127552879132686) (lf 1908841) (lf 1908841)) (lf 3490127))) (node (node (node (lf 1006706695) (lf 107215269134352) (lf 1006706695) (lf 1006706695)) (node (lf 16040386703) (lf 8855301930079440338968) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192781) (lf 14966620196) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 855774093315112996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927828394254614662) (lf 116561319460904) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023577) (lf 8265069173412979130398) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 90169080578056) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121530463204868280) (lf 8707664940288851722288) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88520954912905) (lf 1008922877850550356) (lf 88520954912905) (lf 88520954912905)) (node (lf 869299194036617376) (lf 9371846809433940754486) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 942183) (lf 765688906493804556) (lf 942183) (lf 942183)) (lf 3440927)) (node (node (lf 1368103) (lf 1116998268757737488) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 7822347340931912024140) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 828753601639153702) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 878288798956634136) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174817457) (lf 8265069170114444247064) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 122607358148656) (lf 132506252353737) (lf 132506252353737)) (node (lf 13724918087124272316500) (lf 134151425392676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 4094058539) (lf 954863182198259752) (lf 4094058539) (lf 4094058539)) (node (lf 15101272265) (lf 8560081958509419560968) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 11945869362) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 1144050657881211000) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 9150666024534118629430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 882782497342455820) (lf 7315726437) (lf 7315726437)) (lf 3506487)) (node (node (lf 57727112241161) (lf 1008919572671741968) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 8855446074954330406990) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 12349341752) (lf 16040943787) (lf 16040943787)) (lf 3195245)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 4093992973) (lf 8264852997332330070040) (lf 4093992973) (lf 4093992973)) (node (lf 61028197556295) (lf 1004399483322499084) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 7674593222366639472676) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 1116999920173121560) (lf 13624254603) (lf 13624254603)) (node (lf 134152365310100) (lf 1116979577059868702) (lf 134152365310100) (lf 134152365310100)) (node (lf 1098997070630109332) (lf 15839518828) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130803) (lf 129753513033766) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408773) (lf 1116999922857476160) (lf 14295408773) (lf 14295408773)) (node (lf 12953575607) (lf 927853678659469352) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 127552476479496) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 13153894460) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 1008893184392282128) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893165191) (lf 9371873836529263165504) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 8707601871202370748430) (lf 7047274567) (lf 7047274567)) (lf 3375433))) (node (node (node (lf 4630683653) (lf 13086556195) (lf 4630683653) (lf 4630683653)) (node (lf 16040468651) (lf 7527091320773662916632) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412365) (lf 950356289404665892) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 7010555471708161441828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17043571204107) (lf 1116982328389730334) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076626847213796245654) (lf 9150449838557864919070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 87970057519112) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466033208) (lf 1044928579018129450) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12282159239) (lf 954875284275494988) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 1144046255204073512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 6789140486433576091660) (lf 1826975) (lf 1826975)) (node (lf 3178773) (lf 129756331606096) (lf 3178773) (lf 3178773))) (node (node (lf 1008911880453079192) (lf 918834384642424848) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107668971721) (lf 9371864833728054919240) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 936830091722719252) (lf 66528037642313) (lf 66528037642313)) (lf 3473749))) (node (node (node (lf 4765048839) (lf 116559171977232) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176328683662) (lf 7600959361861928157208) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750363153) (lf 1004399485335765034) (lf 53331750363153) (lf 53331750363153)) (node (lf 132506789224625) (lf 11006345252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44531361898505) (lf 131954482479144) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 8265096195010743402526) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 8560036922513145774088) (lf 8120901717) (lf 8120901717)) (node (lf 1007723) (lf 1044931877553012784) (lf 1007723) (lf 1007723))) (node (node (lf 6789122479188201341064) (lf 1144030864524427348) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 581699) (lf 9371864823832450269238) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 93467883945996) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 15503646887) (lf 954873077803057168) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 8265096220299510841420) (lf 13893214411) (lf 13893214411)) (node (lf 1117024664621465800) (lf 93469226270762) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539297))) (node (node (node (lf 79791760533807327459983364) (lf 878301993096364056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 8265096191712208519192) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898670284) (lf 14161477688) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712114419) (lf 8560054953404329705510) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 1144021519950659638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8254906419) (lf 1144014369366392872) (lf 8254906419) (lf 8254906419)) (node (lf 14564270233) (lf 8560117987306438590472) (lf 14564270233) (lf 14564270233)) (node (lf 14093884494345342271550) (lf 936849882932019256) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10805797005) (lf 864774695634010128) (lf 10805797005) (lf 10805797005)) (node (lf 8412670172896167502018) (lf 7600959383852160712768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1098955282677465100) (lf 7315693637) (lf 7315693637)) (lf 3506491)) (node (node (lf 31338833158153) (lf 1008922871206674448) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 9372062995410194464846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712141) (lf 129753110380604) (lf 62129722712141) (lf 62129722712141)) (lf 3244399)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 3288637453) (lf 819738698689347608) (lf 3288637453) (lf 3288637453)) (node (lf 100949364644900102929432590) (lf 1004396184921784334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 91270471270436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476885643) (lf 819744752982736926) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930791) (lf 7600878300367170224158) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 6493884492663606050824) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 96768432144426) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910023) (lf 927851487487967304) (lf 1677910023) (lf 1677910023)) (node (lf 17114341567) (lf 1144026463994478632) (lf 17114341567) (lf 17114341567)) (node (lf 2056347) (lf 7674485122781442850828) (lf 2056347) (lf 2056347)) (node (lf 3227913) (lf 15570108476) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843072142) (lf 100059182333968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874309) (lf 9371900858127027437632) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 8707628892800135020558) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 89620398407696) (lf 11074084997) (lf 11074084997)) (node (lf 12819243151) (lf 8855256894083166552088) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434569) (lf 116009483075620) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 801730897652367396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43432789794823) (lf 107214597963816) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737953558569) (lf 9150485867354883948574) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (node (lf 136905775554745) (lf 104465013653546) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428896601853558792) (lf 1144026468625399884) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691389105) (lf 7600923349557583544374) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 8707601870102859120652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326229) (lf 134155988795496) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 1080963973643681808) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 8265096218100487585864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 801730904363253796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 131952334995472) (lf 13355786375) (lf 13355786375)) (node (lf 7583703081) (lf 9150485864056349065240) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573325) (lf 950373881993625642) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 107763145932836) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 44533509398541) (lf 864791194952532022) (lf 44533509398541) (lf 44533509398541)) (node (lf 136901614297241) (lf 9371954882630858309662) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288921) (lf 6789167505832317108232) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 7231979457584931782704) (lf 17114816755) (lf 17114816755))) (node (node (lf 7969822190145161576584) (lf 1117015865977405536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 9150512902146787754038) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 96766418878476) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 31338833174565) (lf 1144024264971190288) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 8855446073854818779212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 1062942981286101034) (lf 7449960491) (lf 7449960491)) (lf 3342691))) (node (node (node (lf 83572078723204) (lf 878307490654584856) (lf 83572078723204) (lf 83572078723204)) (node (lf 12416606357) (lf 8855446045267516456984) (lf 12416606357) (lf 12416606357)) (node (lf 679955) (lf 122609505796156) (lf 679955) (lf 679955)) (node (lf 16712114389) (lf 792724797909237798) (lf 16712114389) (lf 16712114389))) (node (node (lf 1243006692703223812) (lf 918841539252813888) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 532541) (lf 954868679756480552) (lf 532541) (lf 532541)) (node (lf 1007709) (lf 1044909887320457224) (lf 1007709) (lf 1007709)) (node (lf 1148555359906676926) (lf 104465953177656) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10738679956) (lf 954846689523597328) (lf 10738679956) (lf 10738679956)) (node (lf 8412670172895966150788) (lf 9150485886046581620800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549)) (lf 3473729)) (node (node (lf 57728186064937) (lf 1080987063388209168) (lf 57728186064937) (lf 57728186064937)) (node (lf 130305886871693) (lf 9150666041026793046100) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 1071964474192019524) (lf 15906726093) (lf 15906726093)) (lf 3441009)))) (node (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315267597) (lf 927825091356852248) (lf 7315267597) (lf 7315267597)) (node (lf 131405532717199) (lf 122606553661476) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718443) (lf 765702100633337892) (lf 17114718443) (lf 17114718443))) (node (node (lf 42332338626565) (lf 900827138461597726) (lf 42332338626565) (lf 42332338626565)) (node (lf 93696104730989123407757334) (lf 9150404802561591132190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778311) (lf 6051171642093026263048) (lf 778311) (lf 778311)) (node (lf 16577781943) (lf 97867943788586) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691241495) (lf 1008916274136809539) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 1117005965339246632) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 765699906978791436) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 107764890763326) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 113254932480016) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 9150666030031676768320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 104463134605326) (lf 16577847527) (lf 16577847527)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 13086556176) (lf 13221601413) (lf 13221601413)) (node (lf 16040419495) (lf 7527136356769936703512) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434513) (lf 1004417077119418404) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 7674674287159932289060) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706443) (lf 112163272884264) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136297) (lf 8855355976573503766558) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826967) (lf 738665109706276872) (lf 1826967) (lf 1826967)) (node (lf 1121531563521933496) (lf 8707908131370195288106) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330573028832560988168) (lf 1080977173353726030) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 869299194036617376) (lf 9150449851752004452406) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958062288) (lf 91268860657676) (lf 123709958062288) (lf 123709958062288)) (lf 3490073)) (node (node (lf 1466531) (lf 927847081589604368) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 9371954905720602493000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803301) (lf 1044925284241702948) (lf 136905372803301) (lf 136905372803301)) (lf 3539291))) (node (node (node (lf 1122313) (lf 139648916504592) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 8265060162915189489688) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353743) (lf 1071979318270083114) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056519836713138) (lf 8781695104366632828964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750796) (lf 927848737836482614) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 136902151184537) (lf 864791188308672552) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272277) (lf 8781415865796572561416) (lf 15101272277) (lf 15101272277)) (node (lf 2048244) (lf 104465416306736) (lf 2048244) (lf 2048244))) (node (node (lf 221203) (lf 1144046259834699888) (lf 221203) (lf 221203)) (node (lf 55531042086981) (lf 9371900852629469298742) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 7010591487311040937996) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 26940786663433) (lf 1080976068271767568) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 9372062994310682837068) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 855781796473192498) (lf 15906726091) (lf 15906726091)) (lf 3309929))) (node (node (node (lf 109961364447366) (lf 927848735823216664) (lf 109961364447366) (lf 109961364447366)) (node (lf 16443138197) (lf 9372026936926361485336) (lf 16443138197) (lf 16443138197)) (node (lf 1728659) (lf 1728572) (lf 1728659) (lf 1728659)) (node (lf 2007253) (lf 8707691956389057855526) (lf 2007253) (lf 2007253))) (node (node (lf 1220755) (lf 954870336271843392) (lf 1220755) (lf 1220755)) (node (lf 8523358271) (lf 1144019866924613672) (lf 8523358271) (lf 8523358271)) (node (lf 679963) (lf 104462731952136) (lf 679963) (lf 679963)) (node (lf 3195139) (lf 129754720993336) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1143997876691730448) (lf 1302559) (lf 1302559)) (node (lf 4899528711) (lf 8265060184905422045248) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 129751768203276) (lf 15638241445) (lf 15638241445)) (lf 3178821)) (node (node (lf 128654337392778) (lf 1144046255204073488) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886822541) (lf 9372026976508780085344) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 15570567272) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539313))))) (node (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 4093992997) (lf 7379409281792660979736) (lf 4093992997) (lf 4093992997)) (node (lf 1062963875027648652) (lf 14966390792) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438291535) (lf 6494001601647080685604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9597722763) (lf 1080953530968047640) (lf 9597722763) (lf 9597722763)) (node (lf 101167016476820) (lf 927828389891735582) (lf 101167016476820) (lf 101167016476820)) (node (lf 134704470204565) (lf 1062965524495695952) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800691) (lf 8560226090190170095654) (lf 8523800691) (lf 8523800691))) (node (node (lf 1220741) (lf 1080969471201927232) (lf 1220741) (lf 1220741)) (node (lf 8523341879) (lf 1080973869248479272) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 114358336749576) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 12751192124) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572064459407374) (lf 918821190502694928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 8265069192104676802624) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1044923084010487822) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 11879669927) (lf 1143997876691861528) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092016033906830) (lf 1826976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 6567833613938326896676) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 1008895937332641822) (lf 13758472325) (lf 13758472325)) (node (lf 7010591510958326464662) (lf 7822284265248361283614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 666607515668217864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306077753) (lf 8707691958588081111082) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 1144024269602144328) (lf 12282159251) (lf 12282159251)) (node (lf 35738222010417) (lf 1080987063388209192) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843423) (lf 6272631652368769122316) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 114362363281476) (lf 3490065) (lf 3490065))) (node (node (lf 15100813465) (lf 139646432772112) (lf 15100813465) (lf 15100813465)) (node (lf 128106595147913) (lf 8265060189303468556360) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755017) (lf 765699907515662356) (lf 66527500755017) (lf 66527500755017)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 109964249595920) (lf 2617319431) (lf 2617319431)) (node (lf 16040583311) (lf 9150449835259330035736) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395921) (lf 1004396186532397094) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856721) (lf 936838887815741476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9346855575561) (lf 123156241842216) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279021593) (lf 8855364983772758523934) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777753) (lf 6272640657369000624136) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8560118009296671146032) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349897) (lf 1080980471888609364) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115221553312) (lf 7822338321638029361206) (lf 106115221553312) (lf 106115221553312)) (node (lf 106994141370981130044981282) (lf 7674611223571009454092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 10847144904496058220550) (lf 1144019866924613648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 8265069198701746569292) (lf 5167996939) (lf 5167996939)) (node (lf 1117024664621465828) (lf 1044926383753330726) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 89620398538776) (lf 40133852274697) (lf 40133852274697)) (node (lf 16107700401) (lf 8855364980474223640600) (lf 16107700401) (lf 16107700401)) (node (lf 8855446076609906966728) (lf 950373882396278832) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1675403390463279188) (lf 6494019617145101828134) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 82814444134824463330082835) (lf 1080963977066709046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094058523) (lf 1008906378532012072) (lf 4094058523) (lf 4094058523)) (node (lf 16711950553) (lf 96766150443016) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 114361155321906) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579283) (lf 711652306021711888) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 9372026953419035902006) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 936825693676208140) (lf 7852597349) (lf 7852597349)) (lf 3211577)) (node (node (lf 31339370061861) (lf 1080977167783411728) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947140) (lf 9371954909019137376334) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 104464342564924) (lf 16846250155) (lf 16846250155)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 7315365931) (lf 8855148807692109463576) (lf 7315365931) (lf 7315365931)) (node (lf 100949364644900102929465414) (lf 122604942229516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 8560036937906308562980) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403045515) (lf 1144003925751349272) (lf 10403045515) (lf 10403045515)) (node (lf 134152767963284) (lf 1144001175226744862) (lf 134152767963284) (lf 134152767963284)) (node (lf 1098995421161226388) (lf 15973638254) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114800375) (lf 6567833617236861780010) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 954875276826345512) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728667) (lf 129751499767816) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 1098992666072973372) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 1080950779503951888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535)) (lf 3408201))) (node (node (node (lf 4630814725) (lf 107214597963811) (lf 4630814725) (lf 4630814725)) (node (lf 12819243175) (lf 7600878297068635340824) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434573) (lf 1004399484933111844) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 8560081973902582349860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 17043571204103) (lf 1116999920575774750) (lf 17043571204103) (lf 17043571204103)) (node (lf 9076653869361651826838) (lf 9371810767442782191646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 936836692550746120) (lf 2023641) (lf 2023641)) (node (lf 113643491687329514818043960) (lf 1062942977796046890) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6715326495144419672198) (lf 1008918479804039244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047702576) (lf 1144050653250650152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 738667308729532428) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 130855843250256) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 927841584031383568) (lf 303139) (lf 303139)) (node (lf 119311039013001) (lf 7822347338732888768584) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642281) (lf 9932603412) (lf 66528037642281) (lf 66528037642281)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 116561319460880) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 7822320290746845429784) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 1004403883382341674) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367919587536) (lf 8560145024297365651492) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44533509398543) (lf 136350381572136) (lf 44533509398543) (lf 44533509398543)) (node (lf 16711622839) (lf 8855392005370522796062) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 8707610875103090622472) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 1062946276330930224) (lf 2089211) (lf 2089211))) (node (node (lf 7969714099905612644488) (lf 1144030866671910996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 614467) (lf 7822347328837284118582) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 792710504258076684) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 127005875298439) (lf 1008916274136809488) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758980235) (lf 8855392030659290234956) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621449416) (lf 855777398426681386) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162467))) (node (node (node (lf 79791760605864921497911300) (lf 864774695634100248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 8855392002071987912728) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898670280) (lf 14966784056) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662549) (lf 8707628905994274553894) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 900825489529700416) (lf 1220629) (lf 1220629)) (node (lf 3422904347) (lf 900825483422728232) (lf 3422904347) (lf 3422904347)) (node (lf 16711884953) (lf 8707691939896383438856) (lf 16711884953) (lf 16711884953)) (node (lf 115457101795695841518534718) (lf 1044936275599523896) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403094669) (lf 900803493189845008) (lf 10403094669) (lf 10403094669)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 9395732492) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 57728185999397) (lf 1080980466318344208) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114897932) (lf 8855446078252865290324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 1310780) (lf 7584194637) (lf 7584194637)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 7315267621) (lf 864774695634141208) (lf 7315267621) (lf 7315267621)) (node (lf 100949364644899552838074382) (lf 14161133582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 6494019616045590200356) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624500363) (lf 878301993499017246) (lf 13624500363) (lf 13624500363)) (node (lf 34638307680295) (lf 7822239229252087496734) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 7674476113383164837896) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 801734196187250730) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 954873083104755784) (lf 3691192343) (lf 3691192343)) (node (lf 140200686117023) (lf 954876376337989672) (lf 140200686117023) (lf 140200686117023)) (node (lf 1126021966727823514) (lf 8707502790911056789516) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3293449) (lf 15838576700) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140077751713934) (lf 105557411561488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 8855446067257749012544) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 7010591488410552565774) (lf 16577798375) (lf 16577798375)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 107212584452112) (lf 13221568645) (lf 13221568645)) (node (lf 16040583345) (lf 9150404799263056248856) (lf 16040583345) (lf 16040583345)) (node (lf 44535523123217) (lf 122606552842276) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488242360368) (lf 8560090981101837107236) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961593089371192508422) (lf 105564055535656) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737953558553) (lf 9371846796239801221150) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 6272631650169745866760) (lf 1728663) (lf 1728663)) (node (lf 136905775456441) (lf 7674728333653995716650) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330573011789929414664) (lf 954876381639639118) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691389089) (lf 7822284278442500816950) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348688) (lf 90169349013516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375385)) (node (node (lf 1351843) (lf 1144014369366392848) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 8855392028460266979400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 828752502127525924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 131954482479120) (lf 11208417415) (lf 11208417415)) (node (lf 4362477585) (lf 9371846792941266337816) (lf 4362477585) (lf 4362477585)) (node (lf 132505178595533) (lf 1004417077522071594) (lf 132505178595533) (lf 132505178595533)) (node (lf 7852679219) (lf 8560226089090658467876) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398537) (lf 878307492667850806) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526425) (lf 9150666011339979096094) (lf 12953526425) (lf 12953526425)) (node (lf 8120901705) (lf 765686707470549000) (lf 8120901705) (lf 8120901705)) (node (lf 17114816747) (lf 7674701315354766327856) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969822190145161560200) (lf 1144037463741677664) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 9371873831031705026614) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 801717703512834060) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 22542605918217) (lf 927853678659469328) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 11409817642) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178857))) (node (node (node (lf 900803497552822404) (lf 900809545872900120) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443187379) (lf 9150593950447406153752) (lf 16443187379) (lf 16443187379)) (node (lf 1745107) (lf 129756532932668) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 8560081975002093977638) (lf 2040053) (lf 2040053))) (node (node (lf 1243039678052057092) (lf 927847087293972544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564735) (lf 1008911876090232872) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1062924286098374664) (lf 761883) (lf 761883)) (node (lf 1148553160883421374) (lf 7674728341350577111096) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10738679948) (lf 1008889885857349648) (lf 10738679948) (lf 10738679948)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 114358605185036) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 57727649128457) (lf 1117015860944044048) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 9372026969911710318676) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 13154648132) (lf 16175177957) (lf 16175177957)) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 4093943821) (lf 954846689523728408) (lf 4093943821) (lf 4093943821)) (node (lf 8781650092566125297862) (lf 122606956314666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 7674611236765148987428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5167521805) (lf 918841536971112478) (lf 5167521805) (lf 5167521805)) (node (lf 105015777091735) (lf 9371765731446508404766) (lf 105015777091735) (lf 105015777091735)) (node (lf 778263) (lf 6124958618387998687240) (lf 778263) (lf 778263)) (node (lf 9372063017957968363702) (lf 828755793951522858) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 1008916280780783688) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 1144027563506122792) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 87970325954572) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 8707800055974254477374) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910169) (lf 116553870016528) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135164195684672269221896) (lf 9372026958916594040896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 8560226076996030562318) (lf 16577781927) (lf 16577781927)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 100066497314832) (lf 11074183301) (lf 11074183301)) (node (lf 12819193999) (lf 7600923333064909127704) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 1062965521542905892) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 8560118002699601379364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671480967) (lf 113260637044776) (lf 10671480967) (lf 10671480967)) (node (lf 66524279136281) (lf 9150503881753393463326) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023623) (lf 8560027915313891016712) (lf 2023623) (lf 2023623)) (node (lf 1121531563521802424) (lf 127554758180906) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573028832560971784) (lf 1117005970372755534) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624272048) (lf 9371810780636921724982) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976446263456) (lf 6494019602851450667020) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522841)) (node (node (lf 1351717) (lf 954868679756480528) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 9150666034429723279432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 1062939682751217700) (lf 132506789388489) (lf 132506789388489)) (lf 3318163))) (node (node (node (lf 40133315338247) (lf 139646432993296) (lf 40133315338247) (lf 40133315338247)) (node (lf 62126769446953) (lf 8855355973274968883224) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 14161362986) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750792) (lf 954863187500105782) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1116998273120780440) (lf 900819985864507432) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564368585) (lf 93467615510536) (lf 14564368585) (lf 14564368585)) (node (lf 2048236) (lf 114361021104176) (lf 2048236) (lf 2048236))) (node (node (lf 221195) (lf 1144050653250650147) (lf 221195) (lf 221195)) (node (lf 46734412128261) (lf 8855446061760190873654) (lf 46734412128261) (lf 46734412128261)) (node (lf 1597603) (lf 8560117989505461846028) (lf 1597603) (lf 1597603)) (lf 3162419)) (node (node (lf 57727649128487) (lf 1117004865827602448) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 8855392031758801862734) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1044932980823097394) (lf 15906726059) (lf 15906726059)) (lf 3342697))) (node (node (node (lf 109961364447364) (lf 954870333587488792) (lf 109961364447364) (lf 109961364447364)) (node (lf 12416491669) (lf 9372062965723380514840) (lf 12416491669) (lf 12416491669)) (node (lf 64327135043605) (lf 778300) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 101166210285606) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 918844280247222312) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 7674728314962298044424) (lf 1007691) (lf 1007691)) (node (lf 3227907) (lf 134152767569976) (lf 3227907) (lf 3227907))) (node (node (lf 10551960965571011592206) (lf 86864103194640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912860231) (lf 8855355995265201438784) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 130851279847436) (lf 16443613413) (lf 16443613413)) (lf 3195205)) (node (node (lf 3288686629) (lf 1144050653250650128) (lf 3288686629) (lf 3288686629)) (node (lf 1062963875027697860) (lf 9372063005305799114848) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 15839002732) (lf 1957999) (lf 1957999)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p30036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116c2f14fbb8a4a3eea7dac2cd1f69423617d8113065a3ee43d5508b8c463d82844c30902af148c0ab42a989b60aa2843d06d0d593f362918fcc821b197c36e40ff821a03fa842c265067d420e1e68516a1031d0440d81810a061ba283fc2cb06810aa609c8fad0d590a9e15384c3055140de81b86a882af055c0c0507d8d3641462959050a0f719f4246507989d240d609182cd206941de34182fd1f9941d60c090739f720cc2838c5230d060bf436482630dd241be7db832ea0db1e944044f9388ee3e4a3b5c8190ed541ae2398359090141a601880a88ec320743b050678a5a13a42a050658c3a417a831c28302e941867f088068f5f20743d784a6a0bf1a5434c8560a037066c80d505d8dba1b7c2ec905b8afe17f280dc52b20360c5c26186f29fa7140c7e9505988ee0414271848ca0af149c23284e50a7941563a0865f103a201c35647798ef61de27edc7371fb604e2829c8230f471fe43d150518d9e1bca827c0670279413633e86dca0970b5c0a650498a3e1a1436483070dd23f8c29a504789ae41162d686b0a07f149c0ce903e9fdf05847f7453189a2112c29850438b361722820c089003940fe09583191e8140f61868340a07716e42de90398da21b7281bc4a1074140d60818150a0671a4c35f503188c614f22dec5bd205a1582817c067026d40b62f986d30db540063b88777103a1f2c3a087c920020602815cfcf02261f340c0874b8ef61d2a814c5150db91d8e4068762a04f04e4812c7c52047203439c50218d221a342b04fc9903a3f2207fc0ff00393eee7dd81809fbb1dc43bb881d0f961d043e4818109ee14d2080c30102023f727dbcfb71035407e30a841ea03b14ac18b81910a2a1bca80cc117060a406280dc52b062e3d027f8cff10e81406626a851f02b640240c050178dae1b542b050158e923f9c197501388ee1232244c3670911404623b8488a01f1f2c3e4500d820a1232805c2cf0d7d40267a98138a00f044c3d5407f8a560c7c30b86f680fb01f4001807ea00b14ac18f86f29f8b16f47e246c58b2a15dc36250038bfe18da800c4970a693ffe2d28ffd85661b0a7fdc61d0c4215827fcc6170de13fde347852b0cd619cc36786f11feb182c30785609fe713bc0a84fed8a463fb27f8c81d0f813f262918fc89fdf14b4187812b03213fb629a87c1103a3f263a0881b1f913f0e2778fc29fd73d0c1968fe98f923f9e3e587769ee7149c0d38f729fcb13ac2e186c29fa3149c2738fd09fc71f047f0c81d10353f7e2fc86de9fbb148c34583010dd13f6e07781749fb31f047a14fd7820605d27eac10502e93f4e291868b06161ba27e8c1a90a813f3e26a85349f9b1ba4080c81b103a1dc419640fb820203ec00e4fcb8a4e15023d5c52505f6056c0c0478f8f5620643c74fc9830212943744fc78b2a1bc27e2c68f0a5616e42b086d70c161bc27e1c12302a13f0633586730ac13efe3e587489f7b1f243e588109f770cb47dcc7411f6f20743b84fb582461a6c1554fb389be122a7d8c36709151d5616284db027916860378755102a1c422cfc5a10b3e13127d7c69b0de501660dc85a100b13eb6408873d8f961cf27d5c5770b8d3ea62bb85fc838306ec7d441af835e07027d4c08b03f93e9e04a85169f4b13ac2624fa38986054a7d0c6490aee166c2e34f79895a12bc7bc47858f7e1e123a6c7590e993e7e1fa851687e70fcc28b4f9b81163e6a1c4c38900390d8e1a5847f06c51b1631d85c880b301640e846bd8d7a12bc36247db900a1f6a38ec8170e391bee37d80008dfb1bf4000480386aa145a3ffc5e70a2d1d7e3ff88170fb10dd61a883fd06e90d961a5857108fe0d921f8c3f10a2d1cfe40a875e8e1f04f4383c70f0e7d03de33380f70e0e200a400c35106e91f563c187ef10011d6640a87548e031c043ac470b8a8e1c2c3ea4f9d8bb6177428b41cf8ac200740e78561003a1a7409682ae8e670d44021858906e11c1e38387329f37177c0fe4f998bbe17f27cbc4b1055d0f3e1e784029f2b3da40bc4f9389be12327c8c71f0f0320143c04f8f836e010c2c481c29f1b17a404b81fc9f1706cc02581c69f131c8c7c3c81d0e813e162538745101a1ec250ac2c305720b1450a4f83857a0b1c5144f81808e163c0e34f7f8ac218442fe4f7d86623dee405880d0ee53de6293853b0de2144420f45cf8b9e2a1455a85af15651e4e3fc87928b9f173c54685ad1515173e2d885b315ad17362e785490b993dde0ef81d3197d3dd62938f7389ce15027b8c52708aa0f342104f6f82c2063a2f1c5291ebd0efe2f0862482d305a400e43b9877e12b41dc45e18bc6178428b4f6d87a2145c2f084269ed713b40a94f6982c6059400e4f6789da05527b2c7c30f4b20643d543d387a6109a386c70d0f49127e252849f0dd13d8e2948385079a114c2104f618a4e11647afc38508493d761c2852708b210827adc52708be14f27acc3cd07fd3d5e29284db02260b140c28f55827a3d4e3a0881d0e6d3d46292815b0d92060c0abc6e90e921f2c412414d82ae12c40a64f4f8b1617543044167824a059c0cb4f4d8af217127a5c5f51e9317ec2b04f4789b60afc3564f4585fe3cfa7a1c51f0992146429a4f4182c2064279fc11d03013cf628d844707d13cee28f845109aa14e279cc51b0a3e111c79bc4d50a610226044808d0a2d) (ReplayFast.packedGroup 6 0x419e36786f4a0031c143db4fdda0021aa27bbc7bd1eee3f741ab865f091d412605986fb0e593e0e09e90231f05407e7de8538a00312841ce4fdd8b5a1aca7c1c7c50a713e067c38f7f8f8214e27bbc7910f7a16b41ce84a10d613db636786f09ea30f0c207481d804203c403786fd0e2520661c283b4902f00cc01b848a902b04b4406c055098916f6093801c8b7316e42de480b8a424462402c5d91efd1f2627787c88ff3147c7ee47f18a3e40023f7c15b21a11fa626590ca8fcb134c82447e1834a419a3efc5291ed91f4e1848f508fa3116c80f47cf85863e0a0eec1dd1eed1f2e0f28f80830714940c145398a3e14e2135c1b504d5071e0d881c686c30d2c1b044118a421042242c4730909120623984808a6f147c29b46e98a461ba20c3c525030d05fe292817e830b14940c246eb8a461baa373c5230dcd1bbe29186ee882f148420b44158a421052207c521081d104e29084128f671f2c3d9472b8f961caa393c7cb0e4d1bfe40286fe8e2b201438a47b5902e1ed237ec8170df91dfe40b877e8e5f205c397474f902e1d3a3dfc8170fc91e5e3fc87968e4b1fe43924789901a1e223dec80d1015175e40c85d68f1720643c5479590321e523d8c81d0f61039e40e80e68ed320743b4476f8ede1fc23ddc76f0fbd1e1e3b7878687071efc1c147178f7e1c5a398c7ef0e61151e40a85468df7205437d47b9902a1fa2390c8150e41175e3f085d68a8f1f3c2a347b78fa6151a3dac7d10a8d14163de85048f671eec28247b18f6e14123c5c7b90a09129e3d984a68f131ec4253472b8f6a129a1c1c78b07051c263c4838281cf1cac07340018e120002381c70300011bfe37f8000a2531a0c844c6c902b642220e4c1b1039114c628f8530a24f04740c0c525030114ce28f85328913137c244512582c2066408f81908ddb148c3764f478d0a3d1a7a2c5251e893f1e2958fc6a1ab13bc86a4f5f88b63d7a850c6cf214141e60d390789f870b547e14fb388ee3eca2a0c52b0a810d9601683649edf14b47b743d38a520f4a1b6c35106d90dce1a883728cbb11ec32e40ed88fa03b20e1c1b7038507460dc81d08a87149c2a1453f8a4e14fa29ec5270a79123e23b848e891711dc24543d586aa0f521b7c35106dd0dc61a88370884314a421041fd837607f2211c5290845107e294841e884b14a421244278a52109a37cc52b0df11bc629586f08deb14ac37a4271837a09c20cac52d03293d062968f40831f14b40c741918a5a06420c9c52d03251bce29586f28def14ac37b510389ca440a891c19b1fdd425e3679096a0fb0c4483e4f9b83763e6a7c6c1bb1f193d6e2728f5a82cf14b40b350cb8886432a890c09901c1447e0958319032f14b40cb503b8cee40ec35e511d8cea1afa246c4e10919170627586770d7e1af436e86910b8243a2246c4770216123288dc387098944660bf850108213cde26a851f027a409479b470f89aa3d0c38787cca22f13ac2e186baa13719dc84d86dd221243a288ac1cd0b45444e01880748aab15542e35111822e0a727e3c6991f8d3ebe3678faea21f442488586dea21b19c47fa507b88ee042c83d510b8be6417a884c5f70cf61b8a883c529070a1312882c1e51c15440e293845f0a7d439613086368f331f2c3cc50318a4e40c27e7c57d0b911f2634782db0d7e1b0c3368fc48e73147c7e787c90f8a1f2c40688110e72136c163806b0b66439229ac51f0a69440626083bca1ff0af434286aca1fb136c163806b0b6643ee09e8fad0d6143e622a83fea1ef14940898180a1eb10cc85e50f39ef60caa878c6770d7d43be7db83308e83125c3a050ed9f6e0caa875c771065d43a636986d10ac1439e28a86e08f2320343c850e38bee438a7f3c4d902791d263a48fe706514396862813ca1c717cc2b04f5f8c323d7a83bc52320ed3fe63678ff8a1c31b3c18f90a0a0ef1b2483b50df8d62201c40dc81d0a46206c3744ff98a563fe286ecfbd0d61436e367852b0d1e3fe2805c6930cee402a86cc6c90a460c1c34586e89fdb3fb486bc497092a055a86ac69305aa1b0a869c67705b61af2868c4d30d920c247f650cf857a433634286b08d5f169435750cb8b6601a41ac83a2a163138c8584faf8a5a0c747d750c981320fb2863c79d0f193d7e29680c31ebd120e2398482834314b427481a10a8141d629290748e83149419887710ee62074406874110160604862c4a50d61430e2ec905ea1830b0c19850bf86b23ca285ec379074142ee31c880b101a1fd2853c4e1214d42e615a825f066142de0db8288a16b1b0c2cc84c4a1671a3c35f50ab86b20e72848c28921560a2a840c3030d060b0c292811309b64244840470580021efc382502b8a4a40aa858c67d201942be0898138a15b019409e4f3f8a4a0c2c79f50ab807e070a80fc385203d42a61d08cd18f261cea3bdc5cd1bf91ca63bd87289987342c66181d919a11e7640e879c827f19dc36e4135827e125c09a50a18a564282853c4770919122623b84889f6311dc7d850a58b66135c0348379086e0e82851c7cd0ef20cca850c6170de91fde3fc87f6a13f12c426186bea13b17e436d509b8d2216e435d50998cf61b8284bc52b0d1e1bca849c6e321261afa246c675091942563b88330a01b11dc80650938bee17cc8105091903a1dc4403873706621ac40fb813ca11f)) (q (ReplayFast.packedGroup 6 0x137c7d852bd89be0ef295dc039007a122a95cc16102ed1ffe0fe8f8d0ffd05a60928195032604a40b45065a0be1bda3dbc6f320ca1bd21c1c4f907860f143d787b700920e0a95bc4d50a6948c691885b6a56b1b2493252b3896213041dd521da43a449a958c19b255d468628c84c9234104960928f40a55f05840ba4f498bb23d22956c5b700de4aae38b87dca553106c23651a1888e4682953c3c308254a968f58744a547144437a5133825244ca950c4cd09ae293a94fcfcb095e12c480e51f7a3ee1ac294ec5ff0de145fe018917e894f14841bc84a6a5371ef4358529989b6019c8a452978186064a2acc5590bf94a5692681869a7f4a5494c92971d22087c69f529983fe08541098d44a52f081c1048d4ea52b4a547158d29041a385a94ad2951a4e086470e5295840608046975293860a2b52946c4d325194026089900921ed4a460338f36a51f13d429a528d899a136c536528b8a3a1212944c5990b2e1312942d28508414a1e5f88a7109a6136c26b8a5097e3132426784cb14a129c653884d517e14a16123841ea4b31e541f645798af24962941c20704263a52940c5f9015149fe3459265a4ca14ca93ec6830d0a26da813d0271e7149ee08b8138a4f30d6424152778d061a1451c52758d061a145b1527389b61ef481186b1094a04e2938c45d0a8549be27b84f502ad0aa608b82a8a4db118c2a14fb389ca3f2a1b4c4510a6d04261b481091f6549ae21284ad0a7949a62fc8f58900b1b7437185110da217e4402526785a61a4c7f2526590361f02931cff1244149862fc83fe900b201420f525f81863d8a92ec4eb0b860ed282ec6cf066e417482886dd0dbe17d42bf905ea4b7001403b503385a640ca906c4e7241949662bb86e2a4af16941278638a4ab0c5c84b52538186109a928c5470ef9195622e86190ca9493e34d9232a49b45ec20a524b8cee0cfc924d2390dc5491e17b924585964212921c2cb245142b616390aca483197c3de8f46a47f3d0c91ecfd30f8148ee0299112a473192435e510da21a1bc291bd10b1fea1bc291ac05d077148ce30b86f6a4631eec000522f80d2037a916c357080148ae169922984ca1d4a913c6790d79489628a922387f605e2910c5190a65487e30a841ea43b3fc47a1505d8d9e0cdc82e86f4a41b1b3c34790970de20cdc85986c30dbe19cc33585952419486e18a9096a4330c5431186f6a42f130c0cb52159e86484e182815b0f823e1c8934f3f90423cfa908c15b06121b247f650c3a41e1b3c36f857f20a2430c37a520f8d9e1b72906c5d90ac1482e03282c71e6d48263db878506c148160029204a40f019490182c710221cf409e5205814a3e52901c2c70b5e1aca900c09902f146ae05891ab082547fe06d817f013205640bc51fd816205fa8cfc15b233d1d4e186833e8c3f1e1c3a9461b8c3e186c2b051fb8b020dc2896c11d2259451e0589146a3cf1ef43c887890d620e8408782b323cd47e63d3874b030547de3958810a3eb1a2c3c48820a36746cc0bf51f38b0a0db28f8c74b102547be40891eda01e14d28f5c7bd0d5947a68cd8178a3cf01740aa51e5870a107a8f1cf4b21d21b6a8f0d0130916197c1ab8fdca3bf1ef43c88fdca3bb403c29b510b8bee442a8edc3c30f61476601e836ea3af130c0a851d58162060a8e9c3791ea1474628c84c9087e0d6489b51cf832e473605c80bf0039472e05591c988ae0f3489e51c79ed205d28e2c37910153d6622b8f58a06f01a42d99036a3871a3c36151c18d9e46fe34786f0a37b10540658636a37712b42608152a37302ac0659003084d16262c48800879f17e423080a5079d46de3d187c6a36b047c0aa51b3894610428d8c42d1ea146be182815b224d46b630184150826128c8d5c50102fd46a6310861d1f81469e2ec85fca34b12fc2134191863a06428d1c0b10fa5421e8438484a343409c299519f861243da8cecf9f02ed466e01e8370a333103c82986e6a32f408c8ae5195810e02a28c9c0ab2323116c8a7518f88ca139429f518d82c2462e0958319032146261bc80b122ba1e441d051878f220e7a8c2c10b02f1460e0558196a00b1b3c802512d82b644b28c0c6770d7945fe0278076901702c4405517d8de61bc417b85ff030a104c8bdc7a30e8d45e68748516a2ef0eec8bac4bf0d8545ce2d283baa2e317e47ef91090a22100c1ff803d06e5197634b826f0cb945be27f86e6a2db140c374516b811202a27e9cf871fc23cfe7e98f3ea2d3137483d44a7894e1e4c1d051678d9e459634d831b0de5458e26e853ca2c31a0c373515fa2923eb4866478f806601da093c3a30f1e1202076c12701d945763a287a11015456e82f86f0a2b31384853867501de404409b835709460e7a8abc0310152003403b51558d92454e34186e8883b178420e83d4a19b0afc86651518cbe1b6a8a7c3850841453626f907aa29743a436e5149822e0afc09e514786f210428a2c5b522871ed43ec45bd8b5a40da096c12d0b794506273853ca27f20042c085850dc144f630c8422a2773d0c7b2cf65090144e67f18534a26f120c3d287c30a6544d63d988248e1b103c319870d0ff544ce092801c84db0c7c84b40ed84da03b2898c58506e141b68368480a25f0f3420f512d8d920c140ab512b8a02104288cc5331eca1212868c48f0e660a3a865c2e90f61) (ReplayFast.packedGroup 6 0x31ac64052e58a5614b448883091135304e0588c12a18714ac29690c325ca0c1c973c305155d4b96861852b0a5a2a441848b3ea5bf166c02981d0a1f7044c87d52218672309a757c4bb097a3aba648c603192144b62058f4ea1bb1a2c896474d8e9a3b8a865c2e72195430e17e852b0a5a0be417d8a9ea0bb142c82e817898d731bc1938c6aa0bb149c296810303593e4628c92109f03011c7674f49864208bc15641c9808e0722781c62f1dd3162c2db4ee380963b3a76dc5290a5614b476d8acb060e2a5276dc5290a560c241828b569d9f16440e34ecd810e0312757c2cb055d3aae21d845116353a8608181529d33142c0bc4e97850a05e2749c30d055d3a3e264922095c702c45714e81838e39ae2db87bb8f761d72734c4e91f951b0e27786c29ca300a41b08f910145393e03787870e31391e0d2817a9c6f02c421d8f81030538ae1bc84330821389e496892b0039388e270867520211846308838b083d387e0d3918e9c3315dc2bf86ba9bf3134421985329bbf134429c46cb8926128c2998ff10301127624c849d0d96056c3d84dc39a9e38ac1118ece9a83177c695c5830bf934762d785ad16090fc61f88e44997f041424548cb8c7e17f21f8c3f11196430c850855b0a9e17f22f2c5e51c7e383c0f08cbe8bcb17940ea81ed1999179667681d71cf50fc636788cb218641442a786f50bca232c861800b0a9e070c3678fdf0a56232c861835520a212d428b86dd00260fc434c84bf095e425c83e8d2b02da0d040e8827705ae34746a08f491bbd34ae46590c320a2006c1f8869520fa09c469548cf8fee1f1a465c3f10d9e06f40db81bb119634ac004801701520ff436f48cb837606dc0de83f120a21a6436786f5212e232c7598d1d0c86389a465c1bb036e002400b81b9037a0fc482886990d2a12fc25a84af0d9e1bd484b852b1b8634ac0548fdf0dbe3e7c1fd816d0a7a0ed43118d41119e37e44654dc3837606f40db8e371dc6081c74c4cc98b0216143714cb9997207ac0ef81f7196932e665c81f103b233226dacdb51b863b4a65cce8f1971370e719821f1aa936d66da8e4d042a35ba6dac213043234da6abc5fb0dbd35066da8dc303b2377a695cd2b1aae3a5c10f8d409aaf081c1048d569a57386471a820d1a55387670e8e251a9a087c7584e1d9ace08341038d369acf43747264d319a62391c1048d669a6308341038d309a8f3aac6a3821f1c3d354614780eb04e134966f78d25043e37026a2cd511c3a35141058d2e9c3b084470e4d519ad6392c1048eae9a97352c106821f1c45352e6a582071a6915462c186e287e31b3c37a8e450bb20fc4828869920fa154472885e503a235422a8c54f0aa2430a6a8ce811cd60b8473443f18d9e1b7c82886990d9e1bd484b8eb30d9e1bd41f88d511c9e0cfa6a8c6cf0dea0fc46a88e4f845a4b9270bcebf040e397a6a8cd5120fa414436786f507e2176476d82971c2e0b8472788b32185393e0ec81df1c55385e14b854f116a17940ec81df05d6385a6a8c6cf20a21bd42ec8edb1c9e38bc766821f040e35447cd8e929c9f1b3c1a190510dea176476d83f1052e393c1708e489c9f41f40e988b3116a41721f8d0510d321b3c37a909707e239142ec8ea11db63acc7818ed90426393a759c63b1f553a861f88e450d9e1bd42ec90510d32425c31f822d1d424b7c7594ea18af2160c7504eb39a3a070c750ceb31c9e081c78145e58376179497381fc9c8b1b3c36f43f18d9e1b7c36786f51c8a1764116905107e23b6c7294d5d9d423ba41068d5ca03325542d6891e87e339141f89018a0370fec23650199b9e081c6f34df98b5a11bc5828b01133210ec6fc4f498b4a004c0058351119a234403a83bb0b5a22ea1f8c1d9037e1b3c37a863f0bb209a482886990d2a12fc25a84af212e0cec14382890cf617f496f8e511e0a069407785a50d9e41f4295901b02d606a428b83f106aa0eec7a485cf10ce22cc46788c7057e4062782c14500e93946008801320bd3916828833f0d9e391437a85d91ca23b6e2c192df0385394676e8e5304263c1a465c8cb119a3d22722c6e305023b6c7828e5104363912782c213042e3c1276dce2d1db6088476452ed8b06070a740c2e505d63a02975d2e925d624842228912a5d7112c21f8930a5d3254c48f843512754b9e00c905ea233132488c52e585d60b8475852e38e521f32931c4c924c54b8615e8e38a1bb35bc762c2091d613a6e2d68f14835706ac7e54d1d8af2171a68dcd1d040e346a70ec2231c393a3e0f28e069c73134c2d790dd0a69389e7478e271d8a07fc71c4e27840a082c7134e8f9d363a3c10b8e18a5bf0024005905ea5bb13747e552db8b2e1a7a96cd2d9088e114452f52d992f211144b852d783364ae296ac41325a713cc299407f895e01fa968c6f50dee1a6480b52cf89624b361898f40a597146c29952c98a361114299502589aa11340338539204a45228a1d1430b6d49be08e868509a60c2c937923da47a14d280fc4d30896407c8224fb189be12247d8865f01de0aa214dc1b1036a0a6a92cd2590f8533463a387a30e8a149496443a389b616b4033813d19a20e8a964c0b106f21e2427c8410a58f136c09c52c589fe103a154c68505514176850905ca587185c37b86f5095e1a6424590130b0a405a960c425084613042898196a57f))) (q (q (ReplayFast.packedGroup 6 0x154a806cc4f09c644c480652598452089c157524b895212dc0a851d7895e475a02dc12100b543e61ac85b31e513bfe0de81b905593be66d78f0d08fe3c6a6d5ceff1b5611fc77c506d85f643e22c2c04f006201e21b8c103189e138c806858506e24aec0bd4ee7a0d2053244bcae704ba26ca44acebb1dce0b9478847b582c606f4138855d1ed11cae2248445085e2792359c4730a3a1e2a355c6ab092a1aca300c61923c917b628e84cd0b5a0d6483686b287a70a3c143865904e102f605e83d28baf225444b801c829f0484038814e85df1a0c26686ad0cc20a6c14e82ef05310d367e584af20090bbe341852308e6133428e872b0d621ab41a6858d009a159c36485230b5e071c3ab87b50bda18041e285d705de1e2a910c10b02e9483630c85e2a3331a0c36486032331480e17a82590655475627284590a7d457e12b82f5065545262918fe10f5e44de27d9152a243147493c40e9825203a400e51198b5e16b450c50f985f20bf454f50cd8d0a4b82856c4db2159430e26d9202a08b13448224f0589b6457a019c0331e0942ce28c911894e34a34538505d85b2492a815c4db219911d626d914881cf11d40734709869a1c2274cc52b1d310dce2c283729d671654759501b89b64a820c8c12b03211f4629587d0a033132428c9136a02f13742454ff5834e39a20d5c4e903553fc60d1929e9fc71b2417e915298df48347ba476d8c064b14375476b85e21db43b58fbf103e31ba7e1d01503053d260b0819902e91a66298844b0f8e1fdc31c46958d321a5480b8ff50de910762198379081d024e28b80930839310622383ef18823a3a76dc3511d5f042c2454e9988f20d4c277868f09893a2e18a83f09cbb19dc3714e1392ae43744724da389aa133c4a24d4782063f0a661c35106aa43e2646cc8d198607940f88e129a630d446274d0b820605ea672c6832569333628a8174997f180c0588da29973145436f4c91911a16b443c4c8d9a163a2c0eb8e5c991740644a94c378a3249920eeccb9186e077470781e9199932161a8835309da0eea63ccd311a8d31be0ad8c6b86121ba4252818098d3019479b4c65837e35141108d4a98c314ac23c835318471a6c6114c5d8612475262cc45718a524a62148c2f18a624a4216843f122924a649484331225314e1a8835524c131462798412989f138c65f4c4d8d9e14ac625c35508f2058428b4c478a3610b41e192591d1d31063cb87c698730d541a9921e986f32e46728e2f03ae39da617c35106a64972615c4ef20153096277847906a61a4c611c1230989307e16e8ff2983b498c0c04c158cee13bc16d90b2981723d41ac88fc981324d44938359129d300e16292c69033116c40c4487a2423e521b9c48706e52b8e7f190d8958b3fc40c14a9589ea140c81546138c262a54628821318552a561008c788c27319461782071899152e001800d01510dd601e858106e90a5613a82951816152c6328c2f040e08846268f9b18d1152e13a82951816152c61b8201043630ac7cd8c408a9709d414a8c0b042607fc6358f9b18a10ac6309860d0ac10a56629803b007e3a6213ac275244209d411482b10a120a5482e803b0386160c2c386e0852b307c611820d05290ac613a822925ed09d613a8c84852b307c1078207181109d661c854b052a430c14a82f70976149c25e852d055e0ac41668275035a323214acc39052a0c2417b854b1d5e0994294852d18c208b454a4295958a30e414a854b844e318214ac26505ee14ac7578ae31db6306421d8c150676152c132852b0456315c6278c47052a2bb40f081e318064bc462c4c19860a26da60acc130456307a571c2f71d5e14ac2968a8f15b2264c54f8c1d05b20b5c56d8a130b5e134c032915e8a9730742948c19189631bc2a58ae31329152e0f081d503c6152a54acc25182a2a52612c52d182a324454d4c15982a307663782951895305619d8c26958b30e417b85290a56149c2968ac515aa27e49498be716c602c47578231044e3052562c26505ee14a4293852d06122b4456283070c062a647578233044e3172604cc1d18124c0c6124c458a52149c80d4c3985c63202603c03b18711f2e0d887ca8a97311460392fb191512ae191852b0a4e14b42a5832109560b340d68c26990706ec0fe855b003931e60ff8c3698d731e46328217186d12ae2558c6a98e305c414744ab8a9608a463884ab06464bca255c52d0a560c8c2a583211e9209bc11b822f097212ec2d184ab19054bde6408c61040e3112255c1bd25ee0c8c2848527097a14b425586dd04fa15fc64681ad04ce054c2fc85f3006202a400c8560991b142c0ba4c838a121b7a638cc8118c2083c6464c538386160c2c392f88a97152c1924c398b0e070a2a5cc7125ee4c042a58c831f36314c1038c39260700ec976454b841e08846298c39011607f401d854b03854c0661383232602430a638c3230a4e14b463890c3064a0b340d68c22a603149c29682cd0359303e2be8c0d8076070a605d301181a303c1098c0aa6034c046178219186d4c0610a821f18c94bfe0ad90f6a5f715f497e52f7a5f64bda97ec03503853d2625d852b097a14b47a452fb86464172192c3251909154e2a985fca5f3142437052f78a1605da97ac64d04cd4bce3248266864b31bc1928c80a5e314a429383b108dd4bbe2cd81d098d7) (ReplayFast.packedGroup 6 0x1f047f0837d088e10b44c0884112d620fc4d7841d136e0c24991441d8c2a1b3c88786f086fb146c26985350f8a408c1be89b114622a5c08990ad15c90df628d84d30a6a1f047c3837d130225ac3f792ff136e0e0e17b83f086fb146c745837d14061fbc51c437d8a36134c29a87c50f7a0df41ae86ad0cbe1b7437185150bd6027c0bc8c411f360dd423f8da905c63be21aec2c706b90df629a87c11f0e4bfc95a8a9e86bb2a043f78aec863b21ac43682eda41e1b3c88482a98ce248dc36f40b588b61802000c001016a039e0cc80db82c23f5a05ac001016a2e5c52280db0a362dcc39c8af881b7000405a8b9709a6291406d8b3b057e039c077835d1385039e08b82bf0d0a0e3c269851b0a3e240c48381610a6a270c3e087c30f8a111c1ae87950f7a3cdc8158f470ace197c7c98b9108e6198423f87af0b1a0e0c0bc80991e79036e00080b502c2036c07e810702562e5c28d8909120a270c22380e7239d036e000812b016a2e5c269851b148a05840bc80990a6a270c3e684470e52039c0cb80ab01b6019457c40e789a60bdc18e8ce5173d02d689180b501ce29d45af8bbb09b60afc95880ef22462d7c342810b17de147493c90870f52197c7f0920f21b22ff2073c2a92562039c0858a6f176e40944f740e7a562039c154d123256203bc8e88a5316860bb44e840b5816a25444a9819b2562041c96b831301d102d605a92b10552039a1aec117204d0aa607784d3021629bc15f8117204e27ba073d12302162d6a05ac0e70cbe146c9588107016a483c96b82a90d0a03bc269819b12f2215442b89fd057e045c07482f70d924364932881f104210a43d287bd2046120c815813b06ae169491a42a981de134c28d84470a661f047f082a905db0afc08b91a08553436453e40b589a6146c891819b11ce23a490792d716ce1a0c07482f70d92499422380b481d305840748f4081cf039c15440e98326021c07442a9a246066c0b0817501de042c5378b5b057e0aa2073c4d30a364ac407784850f4a20243e192cb088e02d47a38978816b448c4da40a191ce23a400e400186fa2e5c00082ed0142197c073837d172e000455580b505da028432f84d30a362dcc21f85330f8a1e441eb835923a203bc166828f0e6611c49938f091dee056c75b86a705c61b2c1ce40a189a6146c5b9843f0a661f147b28b910142313a176c37d172e2aac00080b509a6146c29a87cd0e52040c2768123121224141668153138601740398071088e121c1298af881cf41645c840b5967602ce269851b263d02861ab91df0b662be2000c37d172e2aac522933916764c843e0879d1f0e1f0c28d87ef173e1b3c34d92ff05ee1be42ff862317120f0c000841d172245345b940018d9e1a6c7c392ff05ee1be43118b89085a0f0c0ad87950226134c28d851f0d660bb4059865f0cc61b842f58c4707ce028423f80e7000102ce3d2851b2516120407880f306ba00063ce8f870226146c28f8903120e1b3c34d815b25fe05fc17b86f90bfe188c5c483c3085a02cc05a8f510d661274000837f0d9a1c2a99cc37d148a2aac5cb9337a4264c8299ad14d06ea0ee2825c1a50206412a999c4ed266300c4157805300f13d9621f83591eca14ca997c423084e0e142384b079346019c583532da026137c868437d9dce0df2995c44725954c660db8286a62310fc4e84ee787ae06940818fd705ae391c0b28ee686fb4c445078ad10a360df426d85350f8a1ef48119319153641f456c86830f9a1ca48a68acf131e111c54582c700ca1ab409a865f01de11fc995851502f2026412980e0a657263c28d86e10bd6027c62053279a821b8428a86d3038205e298cc4db0a6a1f143de8f470fca197c9078ad8a6234c4498c8a750a364c9a994c3c108414c9e53a84d3146a4c7e9098534a6334c4498c531ba15a2ba2988d311022641f498d907d0a364c843e290230fde044c4fe9313a15a2cb2988d07d26210df61be8a0f15a2146c559873915150df61be931326334c645af90dd235e2ff4920c7452482483a98cc51b26421f047c387ef26320fc417b931ea63346bc5b3531394ea294c28d84d3087e14cc3e187a52632483c367904d0cbe41ac537437da0fa4c4c98c437b890603cc07886b30f1212041e283c706fa0dec331866120014c96085867d21a14c4e089907d26264c6c83e851b0e721fbc5965323952a1ba298cd31914f94c8628d92b6a63f1f0498ecf8725fd4c6e8948bfca6331a0c53a8a530a36134c21f931786124ad298ac5eb22a14c4e8948bc0a62329d453e851b0fdd498e089908886df4764931836ea61f16b42d78998a61b1a9c198529d8ee61dd43de87f70d5a18d4340929c8e83056c17d874126014c2e1e180b102fe45ec20850bba1761ac2984c44914ae29ac04f8798a5f33e1c7f092f8a60f0c0c7dd85031f994c1617a908ca603056c17d907490371a0c181833120ea1dc4281881aa5f30c0c97bd1530a0643da877c2fd21de3f8a978c2fb02264bfc7a98754a5c33e1c7f081830a06454a757c4dd1d5d3d8626d82c50d611e662f78f5d1ec20f042ff83ed0f32497287dc4db21f54a860ad82fb05ea3f0a94fc449013e17bc1f786390f331e643fd519987860de48cc5293888211244dc5263820e05ea6cacd991b1a081c6ca526186a611e4262525d8bde18d27d5cfab0aee)) (q (ReplayFast.packedGroup 6 0x6a41eb86a125863f2c1798343095e131c27282b305ee3b5499190f994de43e4529532387ae3b542a192711db21b3c36f90fb8c7a1bc276cc07d0a4a4c7c99190fb149e3b64526532392fa36a452b80691a054c7e2928a1f143a289c76cc4730a3a3b6287cca230b9a43e2961c1a907ae3f2c272834300fa3b5418a835d952e0d7276cc15b0d920f0c89a915286bb150c2148ed924e2493c1ae923713aa4ad60328cb286bb044c4f98be306ba2ee2927c9a7161649060338cb2a46f0d640358d02a46b16cc8f4c06b1a1945b603e8cb2a1f716cc5364ed98d4217345968bc121f22fda76accc906d90dee364830922a6207c41087a506f50bce0d4834685df3474191817d01664a3417982b305de28842d78a6d1d1629e2536c6830d920c2486f42ef9a3a0bcc946832302fa02cc17782f3064605f40598a6d0b5e3a2c15989f900ca0b2c93a90fa94db2cac83e8f2d15cd0bbe341811305661b241849153103e208441287bd0ec61ac42d78b2105de0b2c57343a98afe3e62179c3a91d1629e4179824f064605f405986c90612454c41187f7144225dc2d784490e7717bc31c43a9952e044c179832302fa02cc1278e8b13f22cac22485af215a17bc39d42f39a3a0c8c0be80b305e629b44bb8e8b14f20ea486e8a3287530c24364915310461fdc410879102b6149440f86b308920c3451085af04c21fa431c8ed91dae29441ed83a91da93e4e35688071f0e3f848b690f685e73a2c089875324ea3cd4179437d87621732179d08902262d8c1be92ff01de3be43a241b5836606d41794d519aa20a2268ecd1d0cbe1b8c68e865f07ae1b7428a810b100b123c7c9880523d10df61be8b62a3e3042c9964d1da3a234728f7c16503f9477e26e90132262405a8e8c1a925b915662a6855887df177c0fe43eb87d613cc1f751a18cfa1b8a868cfe122a53cd6184830516c53476191817d0166189c350867d229a34742e68f34a10f3d1c8f891ae9e5716b4795506184c218e2813c5af0c713e5e83090468e7718e43fb873a9ea729cc51390f914ad3cfe058841098330c2460c4f3d809e01d26d4ca7306b2295a672c4cd09b629ba096c0ed0d3604b400e81cb055d2b0e1c2842694cb044c8fe488184b626ca402c57f0b02123a2c9c265068d0d760ad85928553133426b8bb481670d7405982a888b710b496542a986ba0aa4000845b023a1494077830502b625dc7458a790d92436440f882502161e947df928d14da061c28e86b3016249e41e08f3d14c9116e1ae82a901de0df615f811d235e3d4c963435d855200041be835d08b6146c3f7831d1471116e9218000883b022c054435d89a603bc99087c5204642bc3e08f870a3610741ae82f725fd0d761f8835c883b4c8426980ef0f8a408c85782b324510df6154800106fa28cc561888111061494077815b06121b248a9881f0f4a042c9468a6d0a3a1acc94592790786197c528910914ca116c1c2880486fb0004745837d05ee0c2484282cb16c50df60899129022627e467292fe855300041be841d0552283445488a705da045c56a90d91042408c4c690ad15110aa620e837d000236a4441888122120aa486e8a789e7b02d452842a9a41e1b3c1544f378e8a3cfa6d4d0dd1b523cb692091ae9df30afc34287bd0ec63d1c14c865f04d20a2a75bceb11d2a084c7124da9823a27e48d78ce58e8a408c8568b2a98831d1481190ac96a30c547834ae5871a109a19bc3371bdd10761be8001083a490c54c441d86fa000420e924314652b0e1888a78952f1a0c93148638886164e1bc930a883b044c1be80010b261074089907d22520b2c1eb89f9177a4424992806717e60db41ac807d1a0510765a088e311ca26cc22188630d9e107436f8b5122161cbe1e1872e8b270df40009243022626cc2c9886396c649d4844459391c62394367841d0b261b7c5a8910b08621cbe058917c8e133aa41078efc8b270f041e187d116a10df61be80010b261cbc2698863140e146c21f870890c7134c43192cb1e7210fc4c248638f8a1ef4815902308ea218c81285b312fd218e542806513091cbe99b84d30a361cbc90985328e5f10fc223896e8b270df400080b30b26259c269851b088e1c2629987c11fc21c2486c8a128e13218c43282ec8b27045c15f84d30a36164c8158f470b4a197c7c986dd0dc614542f5817901320dd429a87c30f8a1e548118475258e01741dc842908b60fbc1f6847f07862b0a2c9c51b23dd0136239928b09021ebc072835f009a164c07a872f0e11280e1c385a28e730acc35646959c6e28ba1bec00106fa1a5439c8a0307ae0b2c549c67d26591ce60008695152e0df41eb8ae50a362a4c39c8a808d2b00041be8a970d2a0f5c572c2cb26492a7e2578f968d2b146c90884d30a361c2c29987c520460f5c34a8b45147226dc39c8113153e4c9234ac4d30a361c2c29987c520460f5c18e84d3062a1a5441f884125851a5608990ad153e434433f88b3116a0c5434a89ae953f0acc09e806715bd2a5e8a6837c81db058c07649af862a48ca385c43f088e26aa1bed24306f91b3618491548c03019407043118622493a28fcf111d76083c796449d85ee0e0e132834286fb0df428d84d30a6a1f047c3849d130249f44b5838325fd127634184a50a36134c29a87c520463a2c93b90ad15d90df628d84d30a6a) (ReplayFast.packedGroup 6 0x46c04e809b0e0517b60939169148211cc28e85ed102628ea482c25b0c71204e341852502b60c2436487d322a602ac40f8f5d07821e2a2f6c12722d2290428e85ed102629122f6c3d720ae117451d9163088629041ac8f2723b2027c6bb442f85de1c34093929d0bda25cc95386cf25ee25e421782fb22d225d426686dd0dbe197c2f58259120a0ae496152f78d9e20dc41a910ea587459c4b552a7824e17b4953897ca5771c0438f52a792e60f0c8b4897508e61474952c52502b61fd2855c25924b917b609392a512f242ac4be86cf22d225d495385ed23d625ba953c6cf106e20d415c896b0dba1a6c36f857f0ce24c922f6c10d0bd942ae0ad85250d061b247f1881f10421e4484487d3092e128c055916912ea1acc1e08f5d12de16b422090aaa54b049c7bc845d12fa458c29e8975095a11cc28e86830a4a056c3e987f501564ca294ec2ef0e1a049c4b6529387861e6e0588449013e1e6c996507382b60bec8398182a3f30bd419751eb89ca116429e51df85f602c48fc8b72a2af0bd483b51478d063f8c8448821092e47aa864c18522f637da7eec4810f5a1e943c988091fb93df67be86ac8bd317a41ea50518f220e727d6c7791df3095c1974df7886210425b9c4430786451a482d29d0661240e26e901287130d4c1c44863a19205e23cdc0dd0e521e6a3ccc72301bd1cbe8ab8d028a77137495d91de87471a0c98341278eb6049a1bdc5810aee0ed2093c11302b60e8c15f916906f61b3c36e867b0ce2218c09384e50a7a116429d9167166a2cdc1e180b10a3a4cea093c6270d9e1b7c2f586dd0cbe0afc08983d72526049c29d846b0a7a12bc82886f105ee17fc97f87470fee18cc39792c2824f4a4c36784db0f32459c5988b370b5a019c1ac851d024d1e6642188450f3226a2431c6cf0dba19c433d86df120e240c47b83c30162218c218917d16e61a6c82b8b3a91ef1b3c5c488f711f2443a481cf791676242448287998d364c921bdd16902260dec481912925ee2e5428e815b0f324cf45c64799972a14740ad87989207044c89492f7172a2ddc28e881386b232ca1d1c15b0226136c1d186cf22d21b7432f8813210e37dc272853d0852116429d890301624c2c0bf84a1254937de26d8df71f5a481c5774df7937e17b44dc48138d9e1b7432f86df0226136c8438907102604f40338b7320ae459c59d481389b61cdc3838f8710264bfc35682f70d0241425b9c8f111de3be45b949078d9e210c422910f1385240e8b38b348a77459c4d443a382b6044c26d916906f60e8c89492f7172a112428e853b078602c4985817f09421d0c3a287470f2a1ef481187a30d621ab496392a708fe18a41f3453b822644a45ca851d02b61e645c643a382264a4c89492f7172a2ddc1ac83a286f7044c1bd905722522e7a1bdc15b02260f5c1bd8ed522524bdc5ca8b77268a0d642218df70a763c9a1bdc903120e2e7c5c8837b16e54d1682b8b770a7a218c22e8b8c8e271c7438953438ee60cc29a0c69b063648ca7c9c2c509b61a0c1818f92a67f02c4652533d878602c499dc17f26731d0c99bc795265b112404f8f898bde0fb23ccc449013e096c3cc80ab02fe3e2406e4cb38b5a32ca1bdc3590a3a11cc0ad811309b61494341837a9ef3185422e92711ef214f2992c61b0de14c3e292930ea6471a6c378530f878602c4218930b02fe12643c58742a5ef44a44e34fad89b6019c2d6813d1f5a1aaa961cb890b5a2db295ac69b06361bda94dc1ff1c991c0e381873101e943e634282b90d593eee2bb85c48e1b1c340ad82ef21f2290c17a929b14660ae408e8fbaa5371c341778a4321f24a6c17a817d063606b46f3529b8e1a0bbc5218a7905ea41dc1618a20a1430c0c17f8b628b431f2c02385a09df3442c850470d8e1a1d6e16293048cff042c33f470d82260bbc38682bf167244a48b38b9a8e1b0bbc08984db0d421c3489492ff17361d143a387bd20461e8c09c80ef0eb62ce416f8ef88eb723fc48082ed00021b3c18d869b0eb61be435885ff0c4612845c3842f1ea1443e8878ff8a21b144c0bc50a18d9e442488686dc8e1b0bbc48088ff05ee446418290a10d9e2ce4000869b0df217fc3118b87078610bc3ad870d0bd61b84927c67b0ce23fea3add0a1000216bc57b467f8cfe404a382c7050eb548d67c38fe125ed44d63678ff922161b6a3fac6c9226a3f8a386c6330e1a1fd4250929aa2330bec1848b9aa1f30bec52150bf8a2a05e27a9cf870301167e2cf81d09dcf153c2ab85c69a3b143c2624adf8aae157434f92608ef7153c2ab85c485df3b9c177435d89fe0fa2177cd1d05de0d7456f81a91f96139431386a122321dea50fca1f00d225d2659c25b253d2b7e1ae81a91f96139456f82b300fa3a2c0898cb3256a44a49274cb38d42189c2e684db261e29b4927923513a92b7e31381a91f96139408986a10b9a37f42d685af1bca0afc56f907d22522c2a2c4cfe10dd9010e0218588960f16b485f435d83520f5c35092c306ba3f2c2728ed521f20f5c0d48fcb09ca3b542a184c724e2192c32686e30dbe197c36385150d9e05d47a980ef0d060a0c1a082f7263e454c40f88210f4a1ef494586a90b66293a1aed2c303520f5c7e584e51daa01f41ae9323256a2c1c659532393de274491b89a286bb0f5c76a85430c961b7c367835ca587)))) (q (q (q (ReplayFast.packedGroup 6 0x1e5e3e0879702ad21461b38c4e8feb12cc28b47e9858a40223d4c2c521191d96342811d05321d948078fbf0f511eb687c880710223e1c80787a99e8a1e5e27b85348e83188c991445982b60bec71b435d8586026e12e8330809b026c7fa804c85df0f0c6fb404d809a0d743fe82ee87b7133428e848085df0d741ed804d05de1fd457343d9823a4c02177c35d05de0f6c026825d07b2197c17d83310ee23e1c8d788e511c61d0489a85af16bd0d7604d82ef07b6013422c82b305861a6c09182fb06360abc36793230c2e0d741318b2686bb0f5c1ae86170c4608cc2368ed68b8b4c8c243c65d051e1b842c18ffa87b309741ec849726011166177804d01360b3417d831b1de90f6617d848686bb10c422486170c462f92177c3db009a0bbc1ae8b6305720474980825d16550d761ec809b07ae048c1ae82cd0f590d761ec82ef177a0f6c221804d01360f5c5f9851d06b20d7432f8103059a0a3c399879705ea3baa1aec5c50b662caa177c3d907b6013404d845905de197c82c82a906ba110c3f482b90d4e1ea45ac435da1ba2d02177c4590d060bbc88c83d907b6013404d813107ae0d743f482b30f5a043c844435d85524374438835d16b11ea61ac86831fc6422441084a320a111661eb809b07b2048c3f482b30f5a1ea432f804d05de446422c47ad820a21423d4c04d0fd20b0c177911907b20f6c04d8131055221c4590835d88861a0c28e835909021ea43d6835d1f0e3f849708793018e1ba41cf850309460602438c2a90d06246c48e8bb51fc61f4c844851d103e02bc05681190f4a1204945835f0e051e5e1618b2a86bb1ea43d68fe10f2e0d7437443d987b601341ec87fd0fd22d8c3fac11d04ae4c021ecc09b09da0f6432f83db009a1fd408182cd051e2cac12e82c320e61d0405885a50b5e3e3c5f3881917f91fd604d83d90cbe0bbc88c804d0fd20acc22cc103051609a40ad86c908b11fa61ed87f500991ece12e90ee87b30f6c026809b07b21ff43f49147099a21c21ecc2ef22320f6c026809b07b221c42668b2b04ba0b0c243d301094a3df21ecc09b024601341ed8525228e0acc161810321623dac59088c9118e017403980711fc6056c3648473099a147440f8823104a1ecc3d287250902095c1ec848691ff047440d48978d3a446a438d0b117e521be05883c321911fa63f487fd85860ae457347e9a14249d43568f7d0f7a097444b8f371655013604d87e907b60bbc292815b21622e3c0268b9b22321a0c36486e9103e1acc1e083c3170e437459c87fd0002464c3e9404d85de026c8588b8f099a240447f87e907b61b3c887800108921ff459c804d0cbe1b842f58af70d0a09842d782bd21750136177809b07b61fa400087fd16720c148588b8f02b60e3c0988af7023a1a1428e84cd0a4a43fc15e880710123e1c3b087a5030e0a7414c80b100991ff62248103120223fc09182cd15ee3dac13085af00ba01cc03884870e521ff439d47e985de240447f83db01362dc48588b8f0fd20d6428e86cf221e32cc00047e985de2dc404d90b1171e0f6c5cd91190d92454c41087910fd22bda428c4e3201a205c0a943db87b61b3c429885105de270488789f51342204e12f85af05861d023b5c58106d9171626b8fdc87b7026c1ed89f9216227b4239851d0b8a0c0c3418fe3254a1f4c41383c1078602ac3bc89e5232227d44d0825f21811c3616182f504a243b22e2c3db013642c44f6851d020627e44e78359099a0c0c0ad86c91fc6437440f89b30f4a0b34240865f051609a422cc2f50ed510be7f183e39f6e480a1edc2ef13810c7612890c0813b048c166815281370bbc3868127085e026c8b483db013a0c741f182b90b8a459c5158a351462139428e853d08b24a4c51743e3863a1b3c8b383e304c641cc98080ab01620474517908b14550f8e6728a350dba1a1482a91ae863b1b3c82b887910ee443a04ec3db22d2026c093838f0d9e0f5c35083e305720c748b38a3514621b7476a867b013917b633d86710ac11716131916714690f8e1c783d70bda0f8c53783591daa0bd478643e385f6056c12b9075023a0c768b3831c87b745a404d812707b60bec1f185c50d063f8c3e9882701621de4409826323f1204e894849b14a629bc533851d102517165398a7d0a3a098c2e292a08feb095c87745c5815602c498443e3a0ae295c527868308e614743e992a5015602c41e08a4d0c32117421143db8886135c8b4809b024e14940ad85c510de21c47f19129103e2084411849b09461e943c887f710e629bc13185ad0c720e741ed83e30fe921ce26b851d06b21204353839c90e30e3c5398da914fa147413185ad253d21be22184d70bda29f453786831fc644a487783590fa6208425180cb230d17b613185ad0e81171604d82fb08860e3c8b4812707ae171476a85ed05864c7a2f6c4d7071e3b622e2c2fb08ba14f479084ad0c32109411a82571dbd0fa634191a28137049c04d8a4922d2290428e83e91476139482b853d148a116451f83c322ce28a499c91ae87d3049c8b4809b14921b3c4388875221e29041ac851d1966291204ecb071f8e171204dc12710e621bc34185ed147e0f0c058843122d2290428e809b1476415c522860308264cdc3cf409b8a3a13342398431078614941bc835916e61e7c3d087950f4a1e241f492790232) (ReplayFast.packedGroup 6 0x3b7c74581130092197c8d191e50a32134c29c87c70fee1a8c16385af1c721a0c12a89e09833306498e45a9821647b2024ce8b034a134c02485a91016114429c87c11f0e3f848d786cd1471202e4be926f12d516a60248e8b034a134c2d484510a721f043e287c71f0e1e747f087bd0f221fdc798865f0cfa3bf428c91f9049e20b42d790370d5218dc25284a10d0617fc4058a57226a29aa798c4d308a214e43e08fe1034a406477e851923f2134c29c87c70fee093c371882d0bd6409a77ec6cd14e520b69088a268b5306944be92110a3247dc4ba40499d16134c089804921863cec90387c10f8a3e1c3de8f470b521d468cf8aec8b533a2c02490c31e6219c433e82cb09a63cec3e2879108a21ef42de87c70fee1f3439487c30f4a1f047c38113240e3a2c18691ed23f2093c59285192166120407980f106ae16a472781790132301c07081331de63bf41108e428b530d2c12783d70bd617d431c86350b5217fc1b0877d0f0a1d440d7920b02f205640b2817f03fa02ac05780ad049a1bec0dc81cd105a3d2a905cc0707f63962798ce8b20323cec3e08f870226134c903845123da1b8c79892250db947e61868390a3db03bc8598b25a33e2c92861c113218647b460c867d263a3f648f250c38226430c8f291f78cfa4062861c1131e861f143de8edfa1861a8a727c51302da1012351d129134d0126745865f009247b479d87c520461144269810d0a2a096c72782b3067642bc37186a31dbd393e2698e8b0cbe47b42288f3b0f8a408c3e387f7021a145472751ed8226134c93e8c19152a4c743e085351e861dbc27b91e502ae12244ea40498cbe012480cc10b091e0b2c7c7828e9df71b8c28a83fd02f10126024810d0a2a3cec3e387f70f8a408c22882cb0cbe134c727c25b0dc617ac31c86a7215e3bec351c0ef24450e46165833e8093044c74591e5021a144428a8f430f861e9428c82cb0cbe134c0248429072203bc0b8922d090501267a187c520461f04165865f07ae01240778391851e05e405386e30bf6070a024c66308e6044c2698525215e04dc80c82c70d4600943d783910092393c1b051e5a25227ca8d5c0a7038546468c891aaa3a71dfc3ec51ab887646aa8c9c0b1232546ce2ff91b08e77096c39d51b184b64972076c0fd01d9468e16591f08b7b019c2de5193a35646462518414a2f301a41d05135879a114c8f250a980ce037a842c5f9079a115c7ac86111fbe332487449258e8e3e1c3d187c125a610423facc530fea18448bc8925257e25323facbb3257e2f8a328d1a30fea144489a80ab210a29ac448888f04ca1864213838b21d217dc2bc8650a10b056c2698113232643dc17b90a90a36482c58f9191210a2c2c1599290a1532f2c8c88619175a109c58a80670b660ddc85490aca26b1fd4288815b09a644d45318a6b0a3614cc3e087c51f0e1e440bf84a3016a295c51380690b660e8289ac4d3022644d40bf47f59fbe1fd48d1c429088e11345e58a63175a468c055920ca347044c0ad817f0e8a408c8568b148feb1b7c2f98fdf02b646c405591a3235e46cc8e98a6b04ca1864186852904963e340fe842702ca1fd28e9d24721ed46ce5a68a390a36044c9058aeca363056c8d191af02fe060c08982f7248a28e28d1cfdf2327134c89acf870f8214cc747851b2269461e089815b0cfa27cc60e82f7248a3062715c5f90876134c3a287471f0e43b481187a30e4a1f042ff80dd0a66093c2798653082238ac23084a314ae42b458540418a22100c23085150a2201040bc514789a6056c88680b10876298c089817f1f0e1f047479135900a2f4a898c6f10de617fc17b90ed030613dc2808533236e104a886c43b0a3614cc3e08f870f3a4432431c0ef10c5446e27b8532a21b0f0c05891b2a1ff0d9c95f8171080143b63a38f870f461f0496a50df879a115c90f50d18dba197c240848506ae03bc8868400900b19f4085904d0dc6145440250c99d0e289a820cb4b24de2f6a743c5af04a9395e98b8a389a0b341472b81d71d0d072e2d6869880b700740e5805a824312dc0909040a18b16bc86750c1a35e2cea85dc681094a1284342818116660bdc37c85ff0c4646c459a50a18d9e23c4477910ea13b1b3c7ef508b8c423d72839d129172941662c08800a0ab1b3c47e88fb221d41460008b7e84ab095439d501586120c1459f4fc7841637327ddc359125d3d367e38fbb1e9a1b6a801d0030df10dce15c82c514650106202804106e5404e990804c94830bd4520500d8fe20cba3b7c44b0a711d763b7875c8917122c89890129623013458850098f821f147c387bd218a06027eed1ed0eed3df634190de9ebb19747a586e09e6f201c27a90d0960f134c3b887771fc2403c5834ed98e9e06ba525c04d1495240e33e89029daf0964723c251164d37de0558f629b5316bc12f863699cb081c6eb4cb38d9e42725f9c37908560e7a3d3c7a70e9605fa5f3c0ab08412ef626d82bf0d0a47da5dac2bf009a2cca5acc1031c8d2d060898f5502fd2c868948b82960f4a3c8a9475f85fe047483a46678cce1d7c2db4a4d85ea0cb22d3c5a72001292622680e0948309641974a3f81de49ca517c263065d28a6128825704b2268a4f2c15b18b9247613180b1254104b618d812c923740540c048e38856474a438c4d306061a0c08992f9152a)) (q (ReplayFast.packedGroup 6 0x40c0248099014a029c3b285ad0896016c4228843025a271a02dc2cd0246040c076825b01ba038431b80ab00ba17fc8dd8153095e3bfc95a891100b51d963e08fe10d9a1f143c887bd0f5a0b3409181030eca2e7c2fc885d0cbe1b8a42ec44d09a640dc57e481582f2393c28a83570dc2197c24047ad920e271a351c7910f7a138c8f046678f8a1e44269844d0cce2e4457a85b300d242941d08b8506ee437a333c69b0a560e3c1668123020611dc2718c4f02a60dac40a8078879f06f498c438981661e0c1668123020603b402484d307123d0c29c858d08a2199c95f8f6b172223ec47e807100e60f3c00e4667a1622dba2c6d0b1137d0e260598783059a048c08180ed00921f047f086cd0cce1a8c0bc816507121eb402480b30f061f047f086cd0cce040c09182cd02f2145407686a302b61f0c3d284d3137242c45b793230c4614642c68e3716d90e2616681230d363bfc295810301da217427683891a3a05e2351c1030d46243c488800d2409199e1668123020603b405280a70d461a6c77f885d09da3dac630866690bb23c409646a38d462ddc3d6c0731ed51d9634d909d1dfe242409646a396ee243c4888f6b0ccf01c400e458d8a2a0bdc34d86f911e223bc31087f51eb902ce35180b307270e4c278c2b909a6047417f87f924050e4e26987ad05720bfc3b28657023a1fe419886850a4a484c29a8f430a7213dc2788f450e8a1ef43b187890d620a741c985670b1a077c33340b38d4602cc02484d30f06217485892131e8614e422889be95871aa432f89b78dc217ac482485da1622e447a187c11f0e43023c1c0490a5e05f40d646a382fa14bc02481ad016642c43518783136a0bec4d8815b148214643f8478381662172398c7310f0523563e68779111f0bec32844818a32120242ec4d32162095c42e886b88a214e43e687790e7121765ad82f502b60bec28c900c90171de452046a3809226a4059817d0a5e06b48588b371e8614649088b3f0d9e1f1c3fb87c30f4a056c59d845111aa235c08184d304b61a8c0bc87f50dc217ac2fd85f50c6a072c82f85ff16621be489a82f71c6e2cd23fac6cf0cbe19c433d84811ff60d5c72785f522b51a8e02489a901662cec12d817d0a5e06b48588b370a32484459f86cf1e861f34394845111aa235c14a809902da029405380dd0d4602c400e8b3508fa420a39cc2fb14811a8e59d89a9166e114412d8f430f9a1f1c39487f701c2037405580b1166a0f341c68f63237216b4598469588a210ec5a940b389a602cc34a811d05720bfc3fc8331213a095c12886a28d2b02cc024852f02fa06b426990b1213a0bec34a89b716ba3d0c0ad87c11c6e3e1c5ab91cb03051a5634a8f9113611a5617d8b070ca30bd477c40b381660124297817d035a0474858909d242a41ca059c04902fa14bc0d690b1166e427428c9211167d0126269852f02fa0c8c0d280490c4e02cc328868324de1ce434a8971145a0c243e986cd104a403c132830d0a72033c76e46958fea012439c865124de1b940d284d3101621b4435908502b60c2434a4739952e194629781a5064605f402486270166134c3288e8b14c625f4448888f0bf23f7c84286e3008229ac32f8099087602c40ad85391c56060c0bf87c504ca0bdc25287bd0e720cfa39dc529210519460d280491d16217439d91470ca11cee3fa80490bf21b8c7ef80410da602940fe81710cbe217474584d3221219f439d9171085214e43e087c50f9a3e1c3ce87bd0e523d1c56147f5a486012239dc5f90dc6197c7ef85150a221424286838f08c20ffc28f835708761cec3fa47098e123bca58fd1cb02fd02d61e680b49587044c5a2844d00ce47148ff91cb16ad2176745852f034a0c8c0be80490c4e02cc26989e110ba21842fc8fdf210a1b8c020851113d6197c0b89187085210cc1ff89d506ae4afc4f9873b8a3244ea024c73b009206947458a7d24de28d48fb8f9114dd1cee29781a5064605f402480b31d16044c39d90412252044c4fe8b67204a0afc5e08fb117ee1c3c0328b2c8e772a5c39d4a93879a114c87f4a3f889a019c7c1473b9d1601244fe91f717ee044c7a187c520464c4a2dec0b1235916a626985ad0ede112c3e28a3f1eed09561fd83f5083d012674581a509a6012412a92d90a721f047c391af0b5249dc516851b1cad16a602485bd034a3a2c12a804925b2134c29c87c11fc23bf428c9211034a3a2c12a804925b2134c29c87c70fee4324531425582263a2c12a8f3b0f821f147c39023215a16a439d47518cfa47c239dd1af0ea116f633e91a28b533a2c12a8f3b0f821f1481182cb022642b43e387f70f9a1ca43c887bd0f861e547c384510092134c39d85bd0b522a4c8fc824f164a14649088b15161646c4996809f0bfe0f041e180dd163e02ac561473b8596044c79d87c5204642b43e387f70f823e1c22880491d16134c32f91a30e76093c37186dd164a17ac2ed86390bfa1a9c66490af01de36aa39dc0490cbe468c7458f3b0f820c3416581130f8a408c85687c70fee3e1c59285190e760a3c993921108a22c540ad817f015646cc125473b82263cec3e29023215a1f047c3865f23462c9428c87c70fee134c07790af0d4e4844228873b1629095608980491d1638e4222901304aa30643e04e39a252278212ac1131d16134c29c87c50f7a) (ReplayFast.packedGroup 6 0x2c32278c2fb21620e2c28c84f1072626b21c5c6cf071624b4495910e89e3056c1f5c7f10ca10c7617880b309a61e0c85883eb0a3614d43e6877924220bec328831d134d0fae17d83eb160e3e441f6c9d906ba2c3a1f5c9e117a6056c28c87f106ba2c521f3cf430f8a1e443e187a5089a134c240839f073a032c98643db8a32134c2408483073e0e7433180210b4d0f061ed931507cd0e2e5a384f1179d0e261ae8ae085e3012414a80b309a614bc1c486cf0f06040c85882f10a3614d43e187c70f2a1fdc1f680ed0d36048c1668eff07d64144222838b09da3dac630807100e600747ca8f69010e023404484b304ce17bc1e0846d084e17fc8d886670c650e2e2979051088a134c28d85350f861e9435084710aa20d4447e877b11e2302c1c545518d9e1714367924f26450fae166869b02463bfc85886cf07d6443c243c4ed18c10fb6269804901660e243c1810305e2146c29a87c50f7a1f043ce8f8721621b3c297848702f2056485d855120a211142ac865f0dc217ac1f684d30a6a1f1c3fb90cd0b5e41844d4455989a61a8c35445518a26056431383eb0fa2241c88688f6890f012426980b307121e0c08182f10a3614d43e08f870aa21f143de879d0d9e0a542978099090e41442df90bb0d461ac435482b30cbe0a3c14586e1007615648b5847d04e11a8e2d783ec8b7f1114269851b0a6a1f0c3ca85011f11121e367910f0dbe005c004928085e342c436788f511e62dec7a187c11f0e0bc4991924f059a121a2a8d1af11ad0fb68d78adc87d7146c36790550e6a42821e0c0990a3611142f783ed0782145c6398c8718ce08047cd8c548713012414a80b309a61e0c08190b110be146c29a87c11fc21d9442d88ef02460b342df850d217e0e24276889721d219ec2a8828e87170f6c77b86a71e490e2604c90b110be146c26985350f823f841c587c30f2a0e2421f8f6506b2197c1f585eb0dc516fe858885f0a3623bc166812309a614d43e08fe110b61d9408185bf10063dac03880731f2916fe858885f0a3623bc166812301da134c29a87c11fc2216c3b287c70fee040c14a852f10063dac351803100e2007404485bf20a2111474345bf88f63f8442d87650b7e25042fb909892833f8435181c318da310c0f78c888b7f16fc2dd85610be61b7a477c4d30a6a1f047c392110e0521ae01e913e90070e2c26988030711217e5c18f9116f5216e36689109007146c39ac10d1ec91c0e8d78b3e85e346bc599412d8872278a059c2f10166016c024852f02fa04b40d6462189da441a096c2cd0d36048c77f86cf06364c8c30e8623025a3ed4310851302da09bc381835118c21004276846e8e07158433d8f5c825b0b3434d81231dfe040c2958179014a029c09686fb88f2200a27ac20d1d290e3608982c526010bc684e805b89ea23bc3c1805b01660bc41c689f313fa14640ad82fb0fe229021c6c2cd02060f5c269838d05f6271c37d41cb84c6072a37dcf430f8a1ef43e187a50f823e1c28c813109a61214240834b005a056c3d58183094a046c08c80ad0d5203d42b4872d0e6a1bec3c3895b0b5a0d821c6c86b17ed0bc6059878300b60b3408184f511de04c426985f9071a27cc7a1815b05f61f043e18f870ed21e943d5818302360464381865f0dc20a2c363826905e11c0e28c885b10be12142408357005a3d6407a904913d50e362fc80b30f06016c166810301da13d447784d3071a3d0c3e0876905f61c0c32f86e105161b1c134815b05e30bd4178470389a602cc02d84f50f0623bc07685f9071a3d0c3e187a505f61f047c3851902621214240834b06ae00b47ac815b0f5638dc0c1811b0232250405687029587095c06e438d929e25340ad82fb1c6e2f8c1e6845708060294053801d071a095c5f392a089eb23bc3c1805b01662b0c08182cd09ea271e32f86dd0dc60a3c28a85fb235605e227ac3030d06134c48785351e8614e427b84f50dd2208441287bd1f7e1ab40c182c3133e02ac22880b1089a271c5db4ac380b623bc3c180b30bf20c0c34184d302060b34561865f0dc20a3c36385110dd22094807853908523e3c1ff4ac386061a0c269890f0a6a3d0c29c84f709ea10a43748821104a1ef47df86ad03060b0c561838f22e12b0e4cf80ab0162271c8e48bae938f3d8c58b490f8f823f847f148fb88a214e2477d0b10f0521764dc884388762db240ac9bf08762e123fac5ad0c6510162028407079a11ba3d6c44d086626f23b2c6cd121d1a8e3668afc8ccf16bc4cb458d8bf211841ff438b8d9a2e521c4c6cd16ed016e02484d30f060e2402d8f430a7211342c6405b871202cc3c181030092134c3e087c30f8a1f1c7c38fe10f4a1ef43c887f70d9a016c33385ad08961a8c1c58845108616344e3851902f21b3c3d6438b889616b40ad810309a60e2c34d86cf15861294250818102fe0e8417b80cb20050e2e22585ad0c4e0e3c269852f121e24445ca851902f2144c28a8ac30dbe1b746ab90d1094a12842fa86710ac211bc0bf83a1071646e2333c05b0f823f8436687c30f4a1e0c081804909a642c43b2890701661e0c166812309a6012408187c30f4a1f047f086cd00b60e2485887650d363bfc3338519213a1b3c0bc89090f5b1fd484593228ecb2e7c5ca85f91029016e3e08fe10d9a1f1c3fb87cd0e520e240598783059a))) (q (q (ReplayFast.packedGroup 6 0x446a416c79d1f0e464a409c25d245d1f462d380630a5e05f490d81ac8edb1d1c87687a3092610523b2c5370a7213cc40945a780e21d943b6843b213a169a3b6c82d00e21db43e88e8f17c221446ef8bb08fa301c43b287c11f0e46bc8b38b548edb1d94367882d11e60694038830505f62cf434d93230bfe1db48db87d0907f01a412980de8ecb20b43b2843b11bd1d96038882d034a225c0ad8b8b17da1b247f687650a321f045f0870b107d237e03881a5112e237c47748f3871223be3e086a2912f0c2444b48df9f0e27941c4889785f62e82416c52f02fa20b2439c52f02fa04c4416c1ad1d16018a240c4c909010aa626982a88ed3132c890414f89da053a3b3c4d723cd1d4e21e91bc8d9710dc66846998d1e26ba2dfd1a50ded16c6184815b016210ec62e86cb12490b2626882c889ff128437742c9889a02c43b440afa17e1b72031c063015e0b2427584ff0b6212345398f430f823e1c8d7900b147116c603180af059213fc275815b022612342d88f3b0f823e1c8d7817f015602c47b1900b16ad16c65fb8f430f823e1c0bf80ab01623d8c5f544ff89d6437490886c90612250428c87c10d4613fc1b3900b146113fe1858f3b104a1bac2ff913506ce2f7a164c0af00c605f429781ad059216fc3a98a7d14ae1c2c3e087cd1f0e1ca48d78a39061a0b4c2468a730a320cfc03e882d049e01a42d880e109fe1a623a9c0af02fa14bc0d68063059216fc08984d50a721f043e287cd1f0e408c39492ff05ee1d4c09e8137056603bc19f824f01c2026485f813e8ea7019c0328b0a8b7f11442268bc08593437490889410a321f0438585bf149e28ac27082c88b7f25043e0870b2422146486e81131e7642245a18bb70d020b4c270911c86cf0d9c71144ff844a33ea164c675206502be031817d0a5e06b416487c11e8613fc2308c2f015e499c2df8497092a13548448a728b7f3d0c29c843b0a3e43744a6908517c5147e46f9085169d13fe16487c10e163d0c031848d1772245c48c83090d4642145d742c980c605f429781ad1f0e25040ad84ff02262c7c16444ffa35e48ac51c42c9a35e056c08992ff02fe0bdc0588b5704ca0b4c19f40f1895a45d2057c4e108c2170c1b392bf07720ed402a8032815b0b4c3a940638a5e01c427f80630f823d0c4a4894b17f229c418485bf0d4642145f0406389fe05f429781ad064601c47c3851f00c6225c6fb887280c73e1c297928711e616fc22687c50f9a1f1c81187290fee250443991af14fe257c4b18c0117f202b4057811300ce28fc031813701e21bf43b382c904c216c403e85cd01c218e41128cf48a3f3e1c038851f08c2314c4a0889712c2421228fcfdf0bf21b8c02080a50da607f403888f3089a147c22b889689ff01c448388ef0f821c2c47b8a93112e1d2c413895b14fe29a453d8309016210ec30184fe92b7135479d853908762fa247bcbbf1e76295244bc89711ed23be7c3817d0a5e06b403891f711dd25060ad8fe11f0e1b2463549078bf2468247bcbed233e29a2479cbc3233e2952439c15b030605fc184887291df46bc51b919f16d1225e058815b18ba05fc439c11314fd217e607828e90b7355c82f43c7823a0f1a41fc85117611a8e058843b0d4614e427b84f30926060c8bd8f3e9027125c3c14803820a429a3e8cf431bbe1e9e5c9885116e91e5e27b85368f0702c43d384128edb02c4628876c825b14dc7a1812c8edb02c421d86a30a6e0bdc3e086f91f0e1e742ff91908de71bcc17b80b1087644c424b849322fa140494a476986f224923b2c3031f911d0621d83888e6b060c0c28503093d1c2e2268dde8d4710ec29b83890f81199e1c383b48c67087469745c5933e019c58145bf9e8614e45fa845113e1169e5f4845113d115664d28067161113fe37586ed0a061294250929487db0ad419843eb8dda12843b643e79ec608e489a43db879a2b921c5c06507150c2e8078fbf256e13dc87b415789aa044c185868b247a2a5427b8156878f1a2c0ab43c5a3ba2092031c06301e604da1c5c2bb02790e263ce8f8701620d3e0c28183094644aa18ec11303090bc62288fe90a7106d654a811309a61a0c91a8796823713041574119820e05e2059c251066101c618e86cf05e2012414a80b30a5e05f40d68103023213b408d80ed02460b3463083cf1ed6443c03880731f2a0074044826714520bd4631411b8d9e046c1c9883f1082443c4da88131329046e17d815b0236146c1f5411b85f6056c858838b0a321fc41c9838882331b3c26983ed0a3614d43e087c30f8a3e1c3b487950f4a1e440ad82fb0f56128c08d81190ab20f9c2d381b50b7e0b0c2d99008836b10fc28d84d306b23d941e0866109fe0d3c1e283c7036a0f6a2dfd0b1133d169e08182cd079e1b3c423910f13a2204c4cc43e789a6146c29a87c11f0e0bec0ad81830f56128c3e6877906ba38dc2d383e721621b3c3a08b168b4f1b3c3a08b008ab3134c1f6851b0a6a1f047c387ab094a128c3e287910f861e941c990b10d9e1c2c2ac89b1107e21044d5910f10e6407c4da455987da134c28d88d50a6915463e684f18ef219421f3c35907cd0fb685881030d9e0bec27882cd079e056c1f689d91092146488787f1148227721f6d0b109a6154428c8ba5089a14e43e6877907d915460ad84d31c6e1b3c3f8835d0e82) (ReplayFast.packedGroup 6 0x26fc0cd81a9131627b402d8e5d13e1108e020884d0846278c1e689f30b8a0bf44f68b570332262c02d892521ba27c421989b111be27325abc3cd13e60bd4364897516ae26c45aec2b702012d5e1e689f30082171417a82fd064606b418c8f06968b3edc86c40418bf2010437147098d060b147e640418bf201040528b4502ea3f7c2f387090cee27c2384c103050625d438482c7133d2d5678b8e4d169f082c7584b458a2a3f7a020c5f900821b7a527c603063228ac4f14925924a25043e0461ba24a262a1e6c3cd08073a2c4df43cd879a1b3c427884d080627c4207d1a90db9100e1e6862313c6185c4f785ff081e262c1a6840313d90d360ce834c881f0f3430b89ef0c46278c290840f13da3d6c7fa9167139a25d44d883790b5a045c17f902b177a201c27e8f52881f0f3430b89ef0c46278c2ff84038872103c6d4899e879b1b3c426884f079a17d436f43cd8d9e355c060d05f1ed902ee0b086cf0e760f34259847d08f6107c210861b018202ec2fd801d014e100a2e2c19d034e06a44c589bf149e25d408987ab0e8a408c3d485c513e1293e0d482f5137d171682b89cd09b2213c42684e70cee402c84989b10566045c2e2813c868706a47e58543095e18f43258f6d13e60d0c18683131362205e86e898a8917205c24546798cf215dc35e4765885a4b2c3b287c0943f0d2c90446f78d1e1bda334c5710cd11f563ea85c58b8a01ac03289cc8fab287c527466988fe0d8c3ea86688ccb11fc1b187d50cc903de32b80e501ed0a8625882a100ad2cd66e08ce51bdd2cc63a68de705c20bac6e64b2d9bda081c6ea474d85c20b946e7405780b2074402b84c4835f1d340d74b2596e210dc5c34b1f801a001403c4b17801a001403a4b019a8a352c112820f1a4d2bd679e804f224a03121d6c6b9075a17322b9c573005606ba572c00503850a4e2b581ae83930a4c0e44ae1a49e483a549c2b724f529ce26c904e9473019c8b64a3186264a5a18bc31707e128ae09580c3145305840cb49eb863244924e3c6490b9926de36780930de103d607280f4935f33ec1cc8f0c935b006400580a89357005c00480a8935313ac27384708e7f00bc3bf85ef06c10f461e884268a8b111c04f849304d74b8c06e41c98eb21cfc0e4854504d514c626985ad0a623ef43544995833e047c347901c868b0c4c1a240e982e203a24b1c045003e031c03746318aca163c1cd86310b6d25862b487cb12bf0d844adc77f0ead18ce2ba8ed88427084c31949498126485a1d0c49709460e8249bc1612441179e2f381fc922f14b4625490f921e23de2698538912f1e747f0850086e3136c16286ac86d7313c2718105034a0dc416b8b5902ea0dac0a8883f8a2a058c090482d82c24b5c8ca818e902b18548e0480389de1afa3fdc05300f508567148e3f03be38220c9c1610325084e3fd8803042608546b548038ff6354c10f8dc28ff7088411182171a9d18ce3fd86331a5208946e14633843618ca3fdce311a6a086472547a78d160a723cbd0bf0dbd124e28d84470a6d103e3f987fb0f3a403c29b853909e6124c20747658a42146c8ed4499889a42a2206c499081a1e2a280c415082612848b744fb89f61ba441088250f123efc27e818689f7140c27d8f85030d105e0ce918e830b10ec41687c10f2e1d920c1c1850306128c25285010a06105c82986ee8edb10ec3a0876d0e6b1f0444b470383523f2a2d3c19d1e81147e00f856507ca12061cc836088af0bec0ad84d325e243dc1c68f8701ae3dfa202c15b05f6060a0bfc3030e69018e038817f080a018c22b81a50e163d0c24090dd10062cdc5b781230d260b54122448196ee21445ca4457834a1c2c7a187a6880b05fc2d384050d9e188c8df442398b24212202c7c11f0e147c2d384ef034a1f1c3fb87cd0e521f143c887c30f4a05fc294852f12821c0c091869305aa09145bb844d08462e7c4018b9508ae197c859848121aa03bc1ab85a502a6096c482805d01c217ac2024457834a134422684ef0d82169440a850d098a0ddc8bc8afc884709145bb83cd08ae186421180ab107e2bf2122cf63226a091412382ae902b169422889b6880b026420245a78a3e06943e08f8702fe01c48d78b3d0b4e1f4631192b48b4f01c44a08ba08a3f1f047c3817f10e601c4297817d035a018c8d7851f146e1a6c90c451f8d1e48620bfc5a70fa205fc21d8451102a3d0c49b88151e86169c3e8817f08761134228880312722f8c5ef8baf21ba170c86a851e91bf170c86a481582fe169c3e8843b089a114446a81a516da2e2442885c3102a3f642778f87235e2cd416a91c311ed05fe0bf88df122d24de4018939126e25245ef491785f614e424b87ab1f0e1dc432848df91aa05fe46f817f0fa206942d3895b0f823a3c48b495b9f0e46bc59a831b212d25267fb8cb2920f0bec47948df91e6169c0bf82f7212d05fe3e881a50b4e05fc46f89071d1e24944018be2924b056c36490d70a71245e4018b84920f1f440d2817f11be1f043e687790ca223de4a08b8c91df13bc84d47359fc23e1c39a48df86120bec5c6417f8fa206942d3817f1d1e237a0bfc0b10b4e1f4427781a50f821f347c383890e52056c8d789e505f605fc59f810f0d260b5457e883f16ee3f945cf826101be017475048df8d460c2417d848d1729225e0c28183092e)) (q (ReplayFast.packedGroup 6 0x213c70681e51a09213e0df81f11a0921360cc8f6e838f071c3dd85b4907f0c0c089886e8ddb1a0c376481780e20132403ce9912211b867c685df1f4e07f2360c5af21c9190672e86bd068e17ac92b440f834a103a30ec2b9020106460b081908bc3095c42b44e1809a2e7225ec983009a26ea20cc52b1845023e047816101890f562f0841907a9108e2e485c70d263e92090c4e10241103e09182d7206a412c5ac84af266505467798e4d03aa3a120a6c065099e3d5497f407389da05340a8817b02ea01cc25e883e8807040c5ac8c07050d04260848f691fa90f8e0038270861f0c3c13843839e361a9c78a437b86f210dc05892948687190436040938d9e0584296819d0a8212a425784b10de2024c7b7433d80b6100a09fc3130705010609f89ed00b626fc0208fd113e1010609f89ed00b626fc0d4813f13da01042638fca808304fc02089d9067a01344c5433d827e27b402d89bf1f6627340d58975062e3fbc4f989b10d920c1c86c82bf10423df43de85ad1e8e27bc32f83430dc503a6083831301d104fe02d89bf027e27cc1f8813f13e6016c18a89be848b05840ba92d703bf041c074413f83be27bc09f89b121b22094807881700b626fc0cd804113b24b2426984d513e2186c4ba41df827e26c486c88210ec61ef434583070a5e016c4df833d05660b5c16c899f12ea27c453890cf022e091414e898b03ca07640ef8313033609947168ce3032600d479e433d80b626fc132813f1362205c189819b067909164039210827f04fc091805b137e0b2c0d2810316b2412c81a91d709da0c34998413f92ea016c4df8041084627643e09320825b442c31f8f6c80b704b409f824500b627ca122c84f109a1b3c12289f1081e46fa122c37b048a27bc367812d1362293c09f89ed09a614d43e187c50f2a1ef4811839321f2262c32f831f0df2188c4f1804102c2449421c89d90dc225d41e185eb10c62a4a1bdc12d136204fc4f6868f13e20e4c4c5812d13621a3c4f882b9048a27bc09f89ed149e134c29a87c50f7a43e432f8681203e273425f84af0d9e213c426831f0dea1edc311861d0dc6216c236837a848b1b3c09689b1149e04fc4f6884f109a3fe4347910b13e2134c29a87c50f7a454487c412d825a459c4f9412d825a1f0417e8a4f027e25041f1898a825b293c09f89ed0a6e14d426984d509a227c44ba89cd0d260b540918fe513de04b4222824513b1293e09f89ed100f146c40347f99fba0cba29fc6cf237e45043fc868f09ce46a430e86db1c3217f209fc53f131614bc09f89f321ba26c402089d9009a1fd44f8413f8d9e14fc4c5852f00822764026813f13e128ae22e9140900f01044ec453f8a7e201c4e6453f91be27c451589ef033a440c27291d513b214fc4f184290a8227cc7f18603104626de3fb90aa900f010446f89f1207e26c40ce8a2b13de0ae43429047100e3f847f189f302c2149c2a084a9095e12c44db8f6e9457237c4f8819d231e273426b8161207e26c4342852700823f2c93889d9095212bc25884e913c610ac2d38f6f12ea14841bc83c305ee02ac4db8117082227cc3d087a30f12208c89b48df89ce202a42fc6c916b9202e0ce8fca8ff31b3c34790fb1fee1b6a360cfc50daa46fa35fc31f22491a46274853e8c37047c08182db1fe5162644b87c087c727b406d89f10d92010402d89d907c627bc22285370d7e1f021f1c84f109a0f36167903a81b7134c89c8fe280b727b402089d90a3626c402d897509aa2b8c29a405b9362016c0cc881680b701044ec851b2422036c4c54041879a27cc02089ef00b626fc12c83e313e216244ba82c521dd16261e689f307c627c4341804113de016c4df82590c361a440d384e9220614fc4e6842908aa16b44f186030b1218da30dc2f70606186a348c05b079a01041f189f313de26fc4f889ed05fa2c1c52045898b121fca1f1c05b137e1a444ba86c113620adc1e689f3060201041f189ee8d831a4436087f589ce402a360c975008227bc02d89bf04b20f344f989ed09aa1b044c5830302261fe419882c1133d1b0602d83cd13e601044f789bf0d920bf452087710d7f3f8452786ea8d530c6451543e387c64362348c67705b613bc1e689f3008227bc02d89bf0d221b84363851505fa1aa436086810dd2202c41346a98206217c0bc469189de213c42685fb02410f6e29681612339048636e86bd0d7e165c874405b909e213402d812107b627c416e88030dc61a343488f4a87b7048402089ef079a27cc02d81ab13da0694427884d0d06040c958817502f6262c28a816502c6029c36686e1003a208441185eb029e1ef43fb89cd208a112c15987f5029a17fc301804f07b6278a298c3132249048602d81a51a16197c02d81ab13da069402089ef079a27cc427884d014e1aa4285851502c2058c0b78f690242262c0a78309139a14c460f89f08d53016c0d28fd68b8b1b7c2f38b548a63134c34185ad0a623cdc354405b92ea17141e689f3060e0c2402d45c5879a27cc2e289f109b61b2421191530e6e20947df919f1316448c95889b101de04e608b82bf0271171602089ef079a27cc7e889ed09aa17144e686c908461f0429c843913c644d47b185ff0dd6209418580c31315171602089ef079a27cc3b787c108473f844a090d900b7262c89189b080830f342fc80410846) (ReplayFast.packedGroup 6 0x1494348838d14c5149634f8bd90d2a2f6c4f082570c022b0429286f101622f2c8ea8bad0b5a113c17d815b05ea0e34328891b14c61dcc24d84a3094a13a43b346f193c2095c30092a115811a7e34a89e104ae1804560832300e2099c6ec469593c2095c3008ac10d2a2f6426982fb02b64a843288e3701561ddc5e5900f0c321c2c8478bac8d2b27847fa8a630c022b0422b92f117b2019c82b8bac8d2301c40d38bd88cbb019c162844f0b5a0cc43b9879120460e861d08a728c03039c53189e109b60c8c32e819d17b2180429c8f3b0e1610ec5ed8bad1ebe2f2a32ed18d169a039c53189e102c2136c16282f902ea03bc54990230ee6457a300c691169a1f047c386010cb91a463e6877917060be4328465d8cba2e0a300c7c5204618040778b830f9a1ca40b0812b0632065c0558b1504ba019490080d88c032e0c1628601026919768038ac08c03019458a45bf834e1a42280c74b104e1d1c3d180b10c0614021a7c79f0e860d3a2cec4eb22ed16263c78077006205ca07fc0ff214d151617d82b90e9246ba20dc5891d1d0f6e39487790662037c159805d1ecd0f5628c80da86d714b48c68ade86cf1b4432e43298cfa042c247904d1df6201218ad2a30b7d059e22a84008253068c7e5410d89de0b6c0a940dda3524702050c0a11fea2d7c06e8a9b216218045ad40dd81761afc050c0bb014212bc06e8a9b021a06742a0410d814202ec3478b6500e62cec5af8a35058a136c3678681095e41ec5ad8f430f8a1ef408686ac81bb01cc59d8a35136a028405d868f16ca0b1412b82fb05ea0ca47dc900681772d9c05d8a9b01ba04a41b58b64825301cc59d80dd0c0221c43788b5a81bb03740558b5f014212fc4da80b116a63dc45a58681009a2d947b992631469037605086810fa502ee05084c311ce23a40b080bb16be06747b78175020e03f48e640bb96ce02843408073167602ec5b280dd02520bf436486e9104a403c7a18ddf16b60d9c5a141299696146c29b87c11fc22d2c4da816101421a0426186c90dd20bdc0cb80ab1036151206ec9b5089a111c34a8b4324be2d2a05dcb670d4202ec039890f167502ee05d8695136902ee2148161014202ec5a58447136902ee25f84b5225e1cec2ce86d10d3d02860398b3b136a095c0398b3b0fc22d944398a35058a0c545af84d307b62a6c0b088d50f821f0c3e287cd0f3a1e9481187790e520cc417b898b16b614644cf8b4310d61b3c37c85ff014202ac05d80dd01be026402e817901de300c9398483094616941ab84150772106c5a940bb87b62a6c18a8b5f11ce23a42148447017502863678b5b00e62cec3f08b6510e628d4162831516be0f6c54d81610a5a065c0b384b1021e12dc2608129258e1c3c077805d02f20f5404480a7014121ae0398b3b0fc22d944398a35058a43bc5b343d58d9e1be428b808910d60f541db499f947e12640879182931723543e68729062a2d7c4398a3507b62a6c0b09185229a02645a1897580ce292246ac31516be3d0c3858b5b229a2d0a439c3db01ce2a6a05dc69501762d2a428c11f109a08d4892461b8332186a3f0c48d16b621443e687790fc121be33b920e90a30c547a18b5e903726d4039825716751f864da867700e62cec36e86cf16ce1c9e17e865087b71c9c5ad83db16ce1b3c82643db862a2d7c3938b5b216228d40398b3b10e20f6c5b24727862a18045af46f1a16228d2300c073136a2cec271c8d51e850f6e18a8b5f06d712347c88b5a862b0c547fa8a34862b0c5433b8b6500e62cec162860109c62a6c0b0906318420f6c1b58b6687b71b3c04983db0dbd138e18a867716ca197c0398b3b11ce23a42714601862a19dc5b2865f00e62cec47388e9033a2a6c271cf9316ce1b3c57086f08917044c162881a862b40a49078b6700e62cec17e8315146a0dac0ce89b51536056c089825705ea246a1b5d16916b60c5451a84cf00e62cec47388e902ee05d47ba803901fa2d947f182c5104a3f847df919f153647347b7810f1fb50c560d38fd6848b408c9a1414f8a6a3eb43e6410982260b040a641058e4e1dda039c9b5020a2a6c0398a35029e2d9c8cf8745204601cc51a810916be3f445b281051536044c98d4109829e2d9c08482f7020a2a6c0398a350226056c8cf91290e8a3e1c5b2879120461f0479c8b4b062a2d0c1b3824516b61a5460e431589aa11340338e8f22b22d6a122d135048e3d8a0a7c315021304241f88b668213041454d8073146a044c191810903522d7c038887316ca2d2c28d8f39088e1f340a78729067e093c574809f0c01053e1598c6910dd04260828a9b061237c2082c3130336239c474824480e70dac5a5807316be25d43f08a9a80e704145ad836b169601cc5a183590a5e11c44da8447034a37cc8ec809f1a4101ce08188e711d2069416b8072820b0dac5a589b5034a239c474810509c62ba47a48a9b12ea14bc223848b029e0422245c9b5168611c42458069195d0dae47388e913160dac4cf8b5e86d72144293836a933f262c0828f49153621445a189b511ce23a4268844d0a721f044a08b670a560daa4c5cb5b0a622a6c0d58b5f1e861f044a08e8b16cd25d65af8fd1009a2d92437cae905a62be2431c4eb07790e9e26283a702a9216e0de81b9054d12062b48480897312e425684c109664a241d385c8909f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c46f88dd11c902ee383877909320bf405d88a3105e24e63288846905f012417e88dd105d24de1bc8433127120be17e86c906a2388c46f8da3086614e43e08fe10dd21a1c37586050c0e127c48a90d90f8a1e441bc86a1069220bc49b893995f204f41cf85690582451249bc06710812376098800b00260c6403b8cfd00d6019c41e48a3893202ec1a88e230092237c6d182fd0262148400580131096247c239837910262394451831900ee33f2451c8df00d62322409c11723ea436205dc7070ef20d4471188df1b460bf42758b150176239415b8a4c81770d4471182fd0d9201244378729017620948078f430a7210e44a340bba1b2245405d472989d60d441a989290b8614e41dd87c100ba3f84374849f0d0204f41598fe4893321f443788b11146237c4ab8f430f9a1de4394849912ba24a4409865110c1204e0b082f705f223b40958b1510c2065c27580ab124e204c469449990de237c4ab816114820bdc17c88ed02562c54430819709d6098c0558499124d21f6024886f05f6401c7c3874b0f82209c246887d11ba24544ab8f43129d245636486030dd523768038f870f82123443e8da311ba23e67a185391252251a46ec8c905824c12460c957129e4874476487d85f605f4024886f0646006400984e710fa0314430900b01620c846ce487d89ce149c803874b104e05f409886c921ba21f4805812e91470d44711894e90970d44425487d8d021a4c47682fd0dd1212e71189448fcb056c90e470980ce2b8a2d3c35106aa0ffa024c70912860124437893e80931c244a187e50b4e21f4024875b11f11c262d3887d1096228c0898709225224fa384c70909ce212c45190dd20162372425c7091096237c49f484b8b4e21f402488f90e12230446e82b7022e212c26d819d02c23f6a460d03f0e11212e384804911f23f844a088a30d920bf47f190d90dd224fc46e868109ce2c1a3f8c3591a051c2602488f90b4e21f449d87f112861c2449c851901b624fc90888a30d920bf47a187c11fc21ba434090d911ba2c1c2758915093e1f14811884b05822302425c5a710fa29cc4254709809223e43f8894305fa1b242d3887d06a2388c49f82f50e111fc6626886f127e24ec45185a710fa012447c845710951f9662688a28f3f118c62945a78b4e3fd449d45a7809223e41a88c4f127214642d3893f0f3e250c2958c4d0d9e228c37d815905f6212c3f8835d11811e7e1a88c4f127214640738a9a895712ac61245a789de0d4462789390a32132449e8e8f0f823e1c2d389430f3e228c2969125122e309417b86c724fe23723cfc4ef06a2313c49c893d1d1e1f047c385a71282250a2d3c04911f211e41a9852b189a106436786fb114623740ac8f44809301247458942809326c446e804912761c0c25885a721ba228a024c9b111ba1e7c49f8b2d128649bc3f288a30a3224e40248936965b26c446e831707e21b3c45182f7209a056c90e8938936326c443e879f127e448c4518113225241f44a149b1936224ec858907d1272250c28c91231537484445149b1859606a481e493d925224f4228884a8f3f157400d855f05b21e7c1388a9a8f3f19dc36e8509109621bc4a18fd11276123449c9123184a402c451887d09d6056c1848113136224523c7c78f0f3d2c563498b078a5a04ac93040498092066c4514af989a243d257ad02d20220d442b049cd82262732574c56707320d8a320c2d90cee19023a9c75321792b8e1bc835907862fcc863841095c342dc8484ac185b20d1a54dc6771cba19e48484a638872180c20d4a4f8d921c22524c4b10b4f0c4c2d34245822e091251fc301022e29cc8a48736946b415c818846309ba45c2122c06709b20adc122813c9023098c18083eb2129203e15f90ee8f271b3c7a6473d86f210d430192c522c10e8603385ad089e411c40788110f261cf41d049f383aa3b1a1b3c67106cd1bb634182c51f2e1bb2426c94121d50fae7f0879d0c0610f41f54501823e21320c1c6030a0202c40c149f1a0de1baa331c6630cc2450a4f7c31303251b2e1bc8603016249348fe44fd8d961e2427e91fc93db136481749e386f220fa4ecc0b1086e0de4089919714e5273626c8067231126fe2bc85c88e6b371c0f78db0859302c416487410e690d161328344936b19dc92449b1889a3072240c025090104be009801b025e49820f5ce7b03d639ca4cfc06b1fcd262e7338e7505ca39c2474c11714e5239e26a838b822e0e2a416c16125ae20b401c817491ab0a0c0bd48cb86b201f4680487380ba4bc2438c06502b62d02435c0ef15251c163828ece9037176446543bf8a2e1b3c1df457b8af6466a3ebc4c50546167a378c58b0b6e1bc43eb47e18b1e07942db87bb1f150fce01e83f322d517be0f285ee8b0b00c4043858504721f8489a80a88bdf163c1cc80250ada25843e585ef1cd519a6016866886c700b41b141c981ca0722402c2850dc5050e028814300e91f8611a8af48fa707642c7804b1d011e7e6d98dbf041e36e23c7cb2d04423f1a3b3c6491f5118ce31987d88e9300dc8fd473b803e0f7c240473187be034c4e4470f8e1e36cc10f8dcc8e1f08341048db88df300fc0e146f18eb21f2a34fcdd3041a37aa348ce031bfa1a9c6f2460187be272207cc73101f102262fe86d301110fb612e83ec8a4b180456089e104ae) (ReplayFast.packedGroup 6 0x180c8b08825201e061c47b8900830f24240248073121a244430186c922c220843c888230f461fdc0e888f1104a3efc21e827d0946064c0ad83090162061a0c9c04900e6243448886030d924584410879110461e8c3fb81d111e2226c0ce9103032623d213ecf51082a23d40589103033a226a0e8c43d09ae16b41bc8752832710f48cc8fb311e1054e024800b00263fd443a905711e201dc21b806702a623d42318d0682a7012482b88f1086e0de47fa8875025e226c03fc07f101504be0ad8113261502ee0338065117501ce039868f0a56064c0a9832b0176012484b91c105ee17fc0e88901110641f492a88e5115204bc08b815b09d60dec48f41d180e6064c05d8049238217fc367868f1d161bcc136889a80e70d6c16c8049032609f421d815306a201cc7118e5d0cee0c3c43f85eb0d7a222c28c85470b4a1f1c3fb890480e70d6c16c8049032609f421d80bb0656054c0e884d50a721f043e38fe112821fdc86c80731cba19dc18785eb0d7a22ac2d2890480e70c3c8918073033619021adc27d02a602ec43a84d50326012421d832b03a20d44711867711fa146474785b10f821f1444d8fe10f22436446b82cf162a13ac478806715f20d3e2d286bc861f0b64005855b0032153c72e867725021af40fe81c30c8e31e213ec04901760cac0a9819303a2157400d854f1202220c16c884b1cba19dc13e88a9069e24bc218835b12a641741878ae086b701242ad85570c4e180c312846d1e5d0d3e024855b0032155c2fc81fd0c4a254c21e86031e5e3c6476183fb041a35fa13ec6c913ca127c13e892f0bf2254a1a2cde70e9a377213ec0b10d9210f41ad41d192220744448426182b629920e8c957087612344a78e8f0f8e1fdc16c8e5d0cee1b742f586bd0d8e16940e88935093e311c458809925ad07462f585f9120a25720c9c1d103263a2c43041d1832602ec4378910832702ec42281d11072066c0c982d90689064e0e8826110720c4c0cd81930156012442b84390c06106c246804084c30cac42941d183a20cac429830902b6135487b8f870e961f044138049122a20ba0e8c153106d06166328b0082a7061416e801b0aba054c14882710016153c08181c3050d067e42b895311e622aa0c2c153065602ec02483511202211421d81851136047c40386c90d160c1c62788fd099230da0cac3c521b10616480843b060a23ca0a9c4ef065602ec024847906a6006400981531202211446b81230832309458a880725ca226c06286c91826065403188f482ab4ba4219843b087227420a9c2dd09de002c009818502aa067c0e881230d26499c81982ab00f209f40a941d18aae004c45a81d104c1067e0cf834484c3210419588e50092002c00d8019002603142eb826106121a644764261816210ec6cb8d910e8207840ed879882ab061416e832b0092002c00d801900260bdc18688e5108210ec0aa84c3023e3f942eb82c911b105560c2830d10820cac47282f70092002c00d801900263a6447686c902aa01e4617846111b612640cac51b078610ec290815b01620d3c88684910f15055621d82dd09de002c00d8019002605540cf85d7059223642e18c84830b0cac0c2868711c9061616e84ef0092002c00d8019002613fc34380a1116a210421e8261030a175c4ca819f023e46d40ca88ed00ba02ac30188970f3106164798185061217fc37b88ec8d0f0a5461244ff85ee0124005801b0032004c18680a1108210f447984998626175a195cf7301760cac7e884988957236c40989348933237c44d432b81760124195914108523f4443a884506a2388c47e851d02260f0c0ad84990f061b1c36485ff237e244224fc3c302b6148428e86b309321d0c8cf88608933044c987432b81760cac7e88844865705f405d80490032004c062832b1fa223d2195c00b00263d6c03b832b01623f44478806719490d6e3a588270e8e1e8c301830909fe1052195cfd110e902ee05d835b09ce0cac24c900b10d912667b9835a86570d6c195849901763dcc14884e70a4e04bc34790dd11210d6e1ad80bb11060cac24c84ab182a384a195c35b0176186c46f888284bf0ad412f832a89330d6c45480bb1fea21921adc04906b6127c1a884991c4622947a187c11fc21a1c45586a3182a22c2351c2fd12291a1e005801b0032004c86d88b121b230ac2eb449985f6012424f84990d0e3a6408787ab1f0e1f043518f4306a21a26627804089330bec0248925242210e4494851909311a1e0ad82fb0a5e0d4471184ab1181127e05d835b10ca056c17d8351093e388c492887f1122307484b811d063621b21adc26d06b5151e6fc8e8f10f210a421c8c2f11150d6e05d804906a20d24711861b1052224443f86c905fa132428c849f1d1e49fc93287c110da1a243438fe1162a245437584eb1116181443c83191e3a0d641ad887b0a8e17e43f185f11e45127e02484391252222a24cc3511c46251a05dc49905fa1b2443e80490d420d441a48e23017620ac45284cf0e0e22a47a187c10f8a3f843c890230dd61ba448a849f0c0e181434388ab0e52227449b806b11251c1e364800b0036006400987f50bae0adc17a810081770d44711849905fa012446f8da30176209c3e690d9122a1c1c41788e5123e13ac58a482f86a2388c47c470786a2388c46f8da300921c1c21985388e0f)) (q (ReplayFast.packedGroup 6 0x3c940e8832b25920d643e287bd264609f4470432b8016006c00c80131c4e3a3c99187c511b61ef413ec685057241120e5c07325d6119c154877b00920d44005801b0032004c0e585ad1e4a074413e8e271d1e1f1c3fb8da9117909f696491b711c507467dd894483974bac48f891912263a3c4db87c6822b4bac233804906a2156c2ab86251e5e3c9c3018c08821f03cc03f805b01be01cc3bd80490ab6155c08a8919128e16b40e58625021e253a0e5c04901e6016c03f80df055204546268945114a0bec0ad8e3700810456079807f00b6037c0248115123e248421c81cb030e22720e5ce8f0f823f847f18191989a249a08ac05b01e601fc06f82a900e601240478519086614cc3e08fe11fc6064408a419f989a25720c8c77b08de3134795895c822b03cc03f805b01be01240478433055214cc3e6877906a20d5423783ff0bd6045417d8a41033d045645581cb1071023e02d807300fe1dec6458115189a14ac36788a90df64ba4024801310a6023c23780b11b3d04562ad855712a601244ab8625021f180c79940df80e601244aa8959129610e474787c10f9a3f843bc86a312ca313439c88ae80b701fc079805b01be06440e8819d00e60124491896506f210d435186031042208c81187a3082a02ac7b7918d10b2045408788eb111a0adc53941d1832206740398049231a045413e82fd1fc6180c41088230f221e8c3fb832b106e074443c432b8c060b1437688d91022211a13ec92710c223b4448826305f2197208ac19d02290646039892112b2257434184d700920de40ce918d10ae028415c8a3f11160456274827c81bf016c03f80f300e6012406f88ab12b225747f188251f7e279442b40df80b603cc039804901be248c4b288af06f210d4351860310461e8c20a80b110b1037e02d80f30092037c44e88b11fc6180c41088230f221e8c3fb81d11071037e079855b00fe155c02d862500e61dec024811509ae16b40c882c501be29b443041918b5a012400c8013018a06444488cbf106d06462d681a71bf6361c30180b110c104564938fe3104620943d18fbf233e21e42df8847085216f202dc0f300e63fd402d892310f20b1462693051139016e079807f189a3fd4009807300920064062805a81bf401c3a387250226056c17d843700ce02c41bd92f12312037c317895880b7002c00980770a4e1dec1aa84790d9e145c0ac805b106e219444580b11922369202dc37906a2136408a82fb200e1d143de87910322216442b82c50fd216b421a80ef073a1aac80b847f00b50646033933e822b22bc41c88ab00ce16b4686407f81e601cc024800b06aa11e400c8013022a149c0c8832b1fea01dc03f879f0d9e02a428b815906d60d6c16283c508560cf441c806704ae027c64a8c970c96391219ec42b07861364293835508f21b3c28b815906f20d4417d812f200e1fa43a180ef0f2a1e9480b833d0a3a0d641e0436b906e21948ef887a8657002c0098ff500ee1e7c039804906563fd41bc852f106e21ec4468891086e0f0c7f1804d104621943d1819d1016104425880ab1edd0cae039804906560d6c16283c508560daa1e2c84913b2227a1b5c52f06d6013441c436b86f20d44033812f1a060d6475788a486b70de44998859115e10ac097432b89b201cc024819d231a202c2a192dd096210a47b780ab065624cc42c870912950cae26c83790a420cac20884f9078612aa195c2c50f421e8c81188231fc6218447488ec84fb047c1b54191822a03cc03989230a5e064444e804d0f3e244a0c8c073124606748c688d905f2064418f8df08323245c363892705ea187208ac0f300e6012408a8923123e061c44e8c4d124e0bf47f188270ef224e20c3c4d305f6056c71b8846822b04540c3804909a2116c3e0879d0f8a1e447f083c307ae10cc1bc80f300e60d44005801308d201e40c88fe304fa20f42d98af9073a01ac1ac8689106d09f61bc8f3f214a234c4498d070d7e081605d88688323216446880691a0d061e0248115086603cc03980190026061c499884908d2243c34a8c4d113e03140588da0830f03cc2fc82f5001600642a781c30b89054e7588ed3040a3c5a09ac10b091d04560398955009203cc429813502a6214c0398955022a22a417d835d119104564aa811505fa27ac47282b922bd04d64aa888300ce4bc4454813502a71dcc3c890a5119104d64aa8883058a457c17e90e112ad045635f8956822301d41db40f386562114039890d0092054c480843b032224440c380f304fa1f047f0915505ee4492079c6830d92134c422843b117220c41a8834900160d4c009887500ea0b1c03288f70f821f147f087bd0f22408c37386ad0d62429485681350c0e18142d285ab11e2126c08a81111a0e0eec23084df11ea23f43b2866101e6057c8004191989a0caa0a9cff506b622e4422887500ca01cc48682c70026002c03a832b0aae153c0a9819d032224242e382df0b5e33b21adc32b108a22e4039890d06a2155c2a78187033a105c7e588f10b961e7c26e85b318163ca2195c845117201cc4868049113602c4195887506b63fd4480435b81620cac43a847906a610ec479827d06120c143e2891111ae1e4420c90a509da23c2195c4db058e21c2187c4df1db509f61a88e8f189e23f20c9c4dd1db5061e0248909087a01cc48689110d92) (ReplayFast.packedGroup 6 0x13940af918d1156098c2a088b121de0b1481a886482bf057408a810f004201fc079819d034e22ac4328263058a43bc14e415d822a043c06d802100fe03cc4a988a904c646340cc8883058a43bc0ae4115821e036c03f805b01e60454429903f107104561a88353009a214c27288492206117c0d383b710e620da087c0db004201fc02d80f30092043c08a804d10a63d6c424411586a20d4c05884050e8a1d2c3de88271fc62474050895312ba1a1415c84e51fea222c36784db25e21b7402e865f0d5e0eea087c0db004201fc02d80f300e6002c00d80190026043c05085d711ca139413e884110da098c16290ef0395043e06d802100fe016c07980730572043c455895302c213940ce827d1116136c08b8fdb1fc23f8c0af410f80e603cc02d807f0042036c08782f90572012440880f70ee61ef4811811502ba13940ce827d122e31344488ccd09b621aa08ac35106a622a42728ff510ca40ac08a8474821f215c41c810f0ee23f847f18c4d10c105766268956821f0be452040f784c60cc206dc02100fe016c07980730092002c00d80190026134c087818f01b613b413e85390f821f343bc80f702ba22ac2eb8839033f098c15c833081ef3e1c17d91af0e82210206dc18f09a614e43e08f8701b6401c8d7886c81b7134c29c87cd0ef2243c1c7819f01b60b140e582f907da0cc413180f68397002c00d801900260a6a0cfc38f0f823f847f181cb061e067a0e5c7c11fc23f8c1a4800b0036006400981d103960a6e2eb8c4d11d9072e162851908e61f343bc87c520461ef43e0876109a6148434282f92056045c23a8a930f5e3fac198829b053207dc1c090cb079620720cfc8a5189a253a0aec00b0036006400982f705f244942eb410f804201fc02d80f3009205742768c6109a6063c29c890f0f9a25744308263021e241c458415d80fe03cc0108049031e243c0ae81d1120e20da0aec07f09a603cc0248021031e14e43e08f87121e0b14803815c831f10ec21c885682bb00840ae815f833e22aa0aec07f09a603cc02484390a721f343bc815f02ba20e20afc07f09a603cc02484390a721f343bc8c4d10c2057613182f50665036e44581d10872243a010c07f00b603cc024847906a6063c0e5802109da10641a88c4f01b601041ea886081b7134c21d8539121e1f3446982570ef20d7408782fb1161008602480f300fe072c01088370876243c48381d080430124079805b00fe063c0e5829f02560b142698627071e14841a8834906aa3ebc2c6891701b61b1c43088330d2a10ec1e1851b08b61f043e187c50f3a1ef48118319145202ac2098411094612841bf8381081a300c3aa90ad0d620dc40ae815f0042159c918429f81e601fc3ad81cb01e601fc024818f107210ec487829da2ce22c206dc90f01b610b428c914d1259072e03f80f30396016c0888883058a0a748ab8956853b016c0e58111031e03cc14e82fb1f5e22a214ec05b039604440c78faf0213016c14e84df128a03cc441885311520424464429d81e6220c429807f058a012400c801322ae255c295869b160e498445481ad018a0bec0588d83053e36120e5c18f00fe016c079847906a613b470f84191192214c4ab82c30f65063e03f805b01e601cc024818f039613b470f88e50ffa2324429825d04fa0f64454427d8a5a047c892831f15bd072e08888e511060dcc290835106aa163449783c3022e0be4342804d1152313448b89570d8e3f8c83b881f10421d8c8a68299128a0b9c359418f80fe016c07980490016006c00c801309a6063c0e5886d04fa14e448787c111da3e1c8038c4d0bad09f621d884081ef0be415c868509a614841a48539121e1f043e287cd1f0e1d843de90230ef246bc87c86b1065a159c0e8811708ea2a4c14d829d053200842c782e905ce03dc33184730a320f243d841d190ca313444841cb861e072a0c7c07f00b603cc0248351189e063c0e5c1cb0eee403c7a188f7087601020e5c2f9039623141f6804083970ae417c83310a32023c06d825710c2313441c418f86a2313c005801b0032004c47088b51082146421d825d0a6e1f343bc810f06ba0bec2eb411186a2002c1a9801309ca1194088411580ba45ca06fc4ed083101fe03980f300fe255402d830f12963d0c3e6877901be259417e865110b1037e03980f300fe2554024805b022a2234187894b1e861f047c3900701bd0456187894b12aa146426488d110b2097421d85330f9a10ec0878459115d043e0b0811f224a06640c782f701560f6a06fcc4d115d023e17c87e480ff03cc039805b20ae21644ac826309ca0124187894b1eb6202c49988af078614743cd405b81e601cc024807f00b6037c087808f12aa248c2688d31111a1dbc3e08f871fc2401c35188af189a2592047c0df1a6203cc03f805b01be04540474191915201344974115809201cc08784d3087214e40248073021e1f043e28f871fc21ef47f1811510f222440c884a5208a0b0c43441918f5631344324115858a401c2d481911139043e490895912a6135c2198d311116243c29c895d0f823e1c8038c4d1155037e02d807f021e4bac23380f301be01cc3bd8351022a24844a3893106b23c940c3c5b31199045602d807f021e4bac23380f301be0aa4039877b0092045436781cb0bfe074448f8187189a22720e8c3510b5a))) (q (q (ReplayFast.packedGroup 6 0x38ca209c35306aa107c010441181163e6c207c5e70dbd103616c9180853b147414e44058da219bc36e42b18c3200841584403840608046b74169a39a05a21ffc693213e0aba1f6c3ed0e6a37121f6c3ed1bc607546de43ed83b2078c6db436b80ce2a12135c45104d63cea007c28707a605d400787b4868b1fcc31a42e3868a2cc41b582e31b910f6e1de8a1505820ad451b43d9896a25221e5c12b0632473a1e4c5ed22950f1627782db21e10f062b6802906c10ef61de8a17142a28921dec3bd15ba0afc57d43bd856e285457543b793aa2ecc0588ab6873b15242a94391803e16821c0c57d0b8d0dfe538928d0992133c53b437b8daa1b5c7fd906486d72cc46ed42eb9e0e3b941758eb0838f163c2b581c686d3332c74181f11c150d8e23b84b3095241643b5803707790d768e985b686b700dc82c43498ad607642c785b6867b15dc32385c885271d5c3a78292840b0e64102432b808a032c037430f861e30fc1078c28861f08841038c5a85e3075c174c5911dc61d7430442e787be266a164c28503090aa6249870b17490a8616182b915010a7e226845117510a76265906a82ff05fc3e0429b8536112422289ce853727242288ba684fb0e5c39842618a4a2f72125c0671a05092632292a8842b130c1504205804a25820f5c5750e7d074e17d89248273136c09c41d181621db20c3c019030d073e2b88362839700d43fd4097812e17a20e2cc390041064e6618020831f3164010418d90b6073a0c3c0172409060e131891b065e125c178417d84c61d7c19884f70eee403c1b4415f839a0aba0aec03d06ea0ff495e91fa82ab3f2c237414d8ae2199208ac14d022a08540ed81e31c5d05360a681eb03ce07bc73b414d9c12381c0fa8e0e822b074c0ec89f2822333c40eb8e42821310b44f340f3a5b225dc53a844914b9036e2a6855481770c7c31180c3062901fe272870280e71a1408b87ae80bb02ec035884680b7081441e4049887a060a010c0730042017406d895900fe22bc024895510b203cc02d888c81e70c5c4b28f3b0f823f8486c912311d50126024807300ba036c4ac802100fe22bc18b89650c06156c2ab8625035604a40d184e50ef6248c1a8800b002637d46fd839900ee32c203fc07300ba036c4ac80210092056c03f8955035206ac2a18fb3111a10a449181131d162594365885880ff01cc02e80db12b2012421c807f12ca0c240c1885881b701740398049004203cc084888d01b625540888e8b12c9044626a835106aa0c248cf8f870f82116c4998c530b1a216421482c9124504261a881ab12aa042408888eb20fa2594627894b10b2146426485b0822306ac4aa815b06a20c1408e8c1d189e252a079c05d00e603cc45740db804206a402e80730092036c82b926d06b6248a084c43b10b10316089814c80bb055408a810900ba00840268111110624bc84e80c48223002c0098111035249b403b891310f6490442440c580ba044c010811502aa05f42ad80190026255c36486830612467c3a2874b0ec6209c37785ff04ca03140fe82490496071418688e5057e1e9a0aac11500ba00840388def0ab600640fe8dd7040209946ec4115822a042402e802100e605540ae8883022644a44ab920f20fa197c84388e482bb01c47738dfc82ab0454084805d004201240aa85af02ba220c0898853225209844ab8745241e41f43de865f1e8e23920aec15b087223dc3e08f87128246bc0ae82f721ee21b483e889082bb0fc446941559116044c8948e8b12b904fe09f85ad030d04fe49085af117504560108e8b004201740d480731f661dec6fe81090092156c2ab86251c0204544ae85ad124d0456341860324c6222a084c0210212043e186840e8213006c2ae827105ae040c201828a80bb0084024805d0212043c0d588a900fe22c408a843b107104561a88c4f114a06ac4548519099a06943648683093a4992087c0211d16042402e802100e60124458810f10ca136c005801b0032004c41c8115115210ec29c87c11fc2455486c82f70722175a08ac83910ca0d442ab854f022206a40c9926d113a229444f80671126172c2d988ca821f0994010410980ba03ce01080df833604fa06dc02100f72924405405d804201740d4807b14923f2a03dc8ab00e6008402e81a91f661dec0d48fb3113a16b40d588650016004c449807b23d10176010804900ba22a445584391126036c43288f7058e16bc269800b0036006400987c50f7a431435885d70d0641f445840db8872134c1a8800b08f2006c1a980190026313c4528e8f0f8a1f1c3de87910fee43142eb88390d824294301889d01be22c203fce8b0041017602d8c4d00ba006c2ae8021224609c40cd81610a5a01cc56f807f20c64b5c039854f0aae171c02483510016004c3718f9b00ea4acc2378155112901fe010912300e614b402e8adf033601fc0c6834080ff00840cd89ee80bb00840cd92ce80b714c4010c0db004201fc02d80f30092043c08a815d02fa0bec05884050e96209c7f1805d0212121c4ab405d816210143a588271fc6056c17d852106a20d4c272815f034e063c4ae888b0d36136c97881130fd2017407783b7202e10a422f8947126211cc28e83c30a0a1b1c8be418f84c601341c68f5b10f5057e881804d1262098c7fa838d10f5057608a810f004201fc02d80f302ba) (ReplayFast.packedGroup 6 0x129440b8b7d17b216e423b44a5973212945fd45b996fa2f5413189da8b672aa45688ad515a641c44c644fb95762b4463e898d08923c44238862108d913367fa8c1503421b3c63e8c810dbe1b7432f857f0bfa469c7ce86f526460bdc2668def02da35bc27d8bd7013e27da27dc81716fa2f545a482590a8913365548ad115a62a6412c832909f6133456645b19e0e0c345b045a18b422d222d5c9db08da2f1c21e8f108b53276c2388ba7089e3c422d0c305057e14122c6cf0d1412282c1ac8a06865f0cb4197826313220b144b345578aae0c2417d8b9e8aaf2aac17e8ad88aab277c1ac89d2839733ec72681cb1d09154e0d48dee8a9b08cc0a84549835a37ba2a3c04d14ed150654182bd152114c66ad8e3b04463bc2295d29906f201cc39b415f8d3a057a292c3fb197114167798337866e3c1a27fc4ff132e01ac4dc44ff80ce019457741378c0604da27cc37913cd10d621a85ad09f113ee15c90f321f113e630186370fe61e747f0873c89ef459c05044f5865a3dec1b844ed80ce01a4513414d805a05321edc32307b512de316912c842b12dc10a44e983ca18c20e2c35303890f061f283c0830f00340c344e58c1e182c30a80210ac1137e0cd882c874f13b41d341218cea048226ec38f1471135e29184fa805700ac31944d183ca1bc2039c4db00e504be218812e839307840e444cb8ad61f4a261c43713990ba620582e885df02ac17744ab863e0dea237c84f1a0d07162a7855d08dd04b6096864b038912965ff8ad313ee128e1318476893f0d4c1aa817c86f70dec3db448f84ba11da22bc48f08ad1276190906d1e0d126e3bc8a2e893301f467d449780ca0b0409e449188420082247c2b705822b9a243c3591e1911de181884c88df0ac41aa925300410fae2e184eb10310d1621e860307d60d12233c455225d11961158eb084bf2d1412f40c18d9e355c36f86dd0bea493c060446384323b4a22fc1471bdd115e51982b514410c0670c86730db50bfe31180211ff5091617f811d12350416180824481b30b040328333020a03621e6c5af215a12947b042ab8d2e0aaa1d0cb7322f627921a1c4431a0d0b46997846c855f144436e42a99da60ce478341b5860a2d420d1c2d50d26200a00ec94f129a00720bec4270041055e2dc86bc826f10e444b40f7859619dc84f813681d3055c07b8ab9033603a209bc2cb0d26402c82e86771cba1af415784eb0cf2410a074c0f715720584496892b256203a40bb40f7826e069409b81a3168e0b440be8bd301ee2f340208d4717a2134c4a087c111f648a45e741a382fa43745e9413782fa2f4c18480f7179a296c26a919f036a044c3a28bd1204601040d18b4705a60aa409b80ef0cee397414786dd260642fa154c065161d068e07b8bcd11ce2c3a0c1cf55063905f60c18ab902fa3a2c5bd41a1834a37ba0c1c31702af2dec17a8182825306742a140f782522ae407b8b7b02ae296c1548bd303422e940d18fd117a1068e089868321fa2c3a0d0c129157203dc03f8b7a8253118c0ab8a5b05522f4c26d8683034204a45e7905700822e94033807b16f6117c5a38f05060228fc2d2824506f2093c32a8bc48343055c52d82c5057e2dec5a381a31fdd04a602082a917a61a0c0ab8a5b07422e94272812916f6117c131880f168d055e0d58b7b02ae068455c42a985523fd452d42a9925a24ac1548ff118de41f455c8bd11e5a2d1a154cb7b02ae024c55c41838082060c5e9815715721afc05d8a5b178a0aa45e6843b04da43845e88bcf058a23dc13190a28553055c55c8183069a2f4a0e8c1991bdd060e0ab8ab9125a24ac17e86c900820aa45e281d1168e117c5e6843b121e2f440c1819914b6135429c87c1079a0fac5e741838d9207440c18b4685531b240ab8ab903a21aa45a341d182ae2ae430e8b5d17a2186c52d418382ae463455c415781ee2f340be8bd30606055c5e782f502b6060c020415782ae2d1c07b8bcd02fa2f4c496892b079a2f4422b807114b640d402084ed12821f04154415781ee2f340be8bd3125a24ac0ab926f14b62f44277909b02fa2f4c7e9877106062f3c85c8b0e81ef24b449580f7179e07445e884e71fea119c5e9868f228201041a18ffd08c9119e7fa8a5b01ee2f3c0e88bd108be450482b8b4708ba2e9415b804113b22f120e8c0f7179e119c5e981d126822d1a07bc0f717a211dc2378a5a88ef03dc5e8846717a6074483c8b4681ef03dc5e9817d808205f48b38b4681ef117c5a383031fa61dc47b98a5b00820adc07b41d1808205f60be8a5b03a22f4422b846f179d07460be8a5b056e0bfc23b8bcf08ca07445e6446594b63de45e289d9174a11948a0447782fa296c15b811d04c64c020becff5179a05f460a8bd083a3470440a85ff03a22f120bec2ff125a24ac15c817d05da2f3a233c46714b6010483c8b4704ae0ae447f446f8082098c1c64457858a044c80387452046115c5e69057174a29cc020445788ae010222fc45f0081119e8408b0e88bf40fc55c825708bd118e46f8bd088bf1fd45e8848b20f2296a22dc45b08be39241128d3288bf08841118d6888b735e472d821f1e2511668828cbc8867076473c441b99f639340f88f14883308447584417808e163c956440384323b4c27a8d548433100c75882191a99105675b841525363b4a20ad2830402)) (q (ReplayFast.packedGroup 6 0x209a134cf0716c627e415b82631de63b4c35a8237055e4cba0fac2fd03e9097e5198a7905f2097c51041e781aa02ec238838503b6030c28086a902c2079c0f98373027241dc0fac2f916c507ce5b0885f17fd04e60f38373065a1dcc81187710ec249d427a865f18fa41dc5b1811702720a6437180ef04d21f7c695828c83cf29dc53c837320ed076e06185010d522ce44e08a43173643644109023065206865c784cf07162bda097c2b9056e2fec30d8a7481c311b478880e117aa27d42188be481c311b4788872b0b5503560cd8dee815b075c7424049809202b40708ff520ae04bc0f981db03ce035427391410d2611740d0908d056643c20d0c07d19f607d44be8969034211da0fac1f509da01a450e83a1143507d652b848f1431035607081f303b6079c7fa80d50b1a1ea484682c11349035682b8ff505a60b5406a81f517862eac5d89263094220fa06ac2fb02b6035216ac113009a0b141d1826085a7415c7fa815b05f6035416382d314d229841d08a7e85a7013413083e914b10b1e5258a5481ab415c22e86191e2214f4256842501563f0c06b80d519f645fc6b741e7a0ae3fd403e81e719f60aa64b68a3b00d2285a0edd0571fea01f467d81a303b6259a0d1c1a3140e01a450041f580ce12620f9d341025d076e4c2806b12fd068e032836a825f04bc24e8301078504be30b91c101c23de482b8ff50346072c2de81db176a2e044e28b75025e2e2a0f3c07d09fe33ea0edc1db009a26ec5b589d916f1076e4e28b7513b22e2a0d1cf791fea31fc63d90570346072e1ed82df1de5068e5028aad13062a44552852b1541068634982cf1de63f940f981db03ce072a070c54901c207d486d81a122321a4c0d190d502460b5478385c3090e0aa4769825104ae2682154c229045e192475882ad1e2e09ec1058e4c83eb15245548abb131a07d40d090d50b862a24558825d08863b4c3268f1083eb229c45487c881c307d416380e105520b4c23b825d16222ca2169cbd9009a2ffa163c1f515522b54569898d05fa4554122c4f1104d07d60fa80e102b64d0415482c704ae0912163cb49009a2d82154cb7d009a2e620fac8a711520bb20d0c49d06022aa2097c379025d02b60d08049058e0b4c1328def034a02b47698fd11e6a141419b82a91fca170c3408f1503ea28849318b2a85a73f4445488a715aa40ec1698337060e2a62163c55303420b1c0ad8def034a13ec5ff83090d920f1c2d842c783422b545698def034a283454482c71de6141418382cb15310686024869903410c464e7806b13410aa603e8cfb03e62684510825380ce2c120dac97700d229420d0c55300920684129854706220aa40da8b60855301342d04253931a2a2413282531da503864fb804d13b5012625282a90a920124070886f065d0386070886f0fea0c0619090151e0d03860708301065f1fd424e430189ce1b3c34791c11c8a0c048d340e181c21fd41e140e19132226c29f4049894a0aa42a4837b01c20124197839f079a30044fd825708ed0f3625f84cd04b211da1cfc32f0b1a29ec2518a7e865f01341308683065e044c1629306865f16342518a5e809316f42708113065e2e045d089c512820c2484484490f1a1cdc024849509422e2c8f58b7500ce27b41cf80ef06b2240c5c9432f809a2c82070c4f701c2155c56c8a0f149e2b5a070c3cd1322284455f8adb05fa098c22486c9065e27c43ba8603013e1c9456480e123d6019c55a43cd8b8a0b1483b82c51326098c19987730f7a408c1e68a8e8b8b284c17e8fe31f6e0cba27bcaab15462abc364898304b62aac55684f71e32180c55291eb154216b42e68f1489ef11242ff916110461fdc92e43c3955e0c8454883071e0d0dee25282a90a920f0c2e2811306f613dc17d87a902b6246c12c89fa89ef12fc84682b709ed12fe089826307a30bec0ad891a86f7129415485c50a920f0c6f784e106f6271440b89ba86f71b3c36f920f0afe197c8b385c706f6096c769437b921a242c1bd8237046a3db46cd84bf20be02c41e88b8a8b8f205c8438b3289c313845bf45c58a920f0c6f7858d0b7a459c2e2826314be013453d45c58b8a28dc0ad82448b8b205c2a28a2c8b7b28f40268a468b1b25ec02689708787483c32f858d0786459c2e385bd0142171456b45c7932226042e2c2c505f21a1427a45bd9bde0f0c36786df241e15fc32f8c7d1902469c7b686f50d020bdc19787730f7a0dc455f88ad115e16f482f43c3a41e197c5568aab1546260c2e291eb154a0f0c8b38a911e8e20243ca8329154e147499645c595562ab43c98e9b1541163636786df241e15fc63e8c81141216344b385fd0b7b027c7ce816d1add163696e8fb31daa1632243cb7116fa19d48f98487171d151e2a38a5c8553154c15445b9841235ba266c9ff009a2782154ce8b094a13342dc82a917fa2b4486e80a08b730c3407b42a99bde16e479a82a90a0a16f486e88808b7b29e45b182bb165516e626688a9114e2aec56a8a99131a0c1c22483371e22170423845b3861a0b4c1a045af84663a12266cdef099a13ec5ff90dd061216c227dc81717b22a5c52e44cd941a2b4455d8ad3131a11247888a890b5e019478a837d19f512967fa84cd0342129427784fb22323c1c805832089f712945548ad505fa3c1c19081230d2613ea252cdef0b66) (ReplayFast.packedGroup 6 0x72c0a2c447053d00ae014802b025f301c37141098822054a06fc10913b900ae78b80290092393401580de806b08ec742402b9c9a33ec78b820b1d6200ac0eb810080573c5c726820b1d6208b478c856f19f614bc01a838f025e3c4420e8039007a36bc78681451e2a00ac0214145883a00f4786838f045a3c64326846d0812174411582271b363a141788ee303d61d5a097c38f04163ac41168f19004608ac6cd8045019a01bc38887591dc604061138e84806b3c5c2b7852f02023c4420e8471007200f46d78f0d005600d2080c1011e1a00f420e410183423c5c1ee8afe81b7393467d8c7d1902106c0eb81ed0c9a3a14779846d08e208c42cd83ad042a0e1426286b70546036c96d8233045e0c52021c6291dd100d6313864d0c8a3c5478c83991dd100a60a280291e1a00d4021914d06b503d62658e84808700a4786814501ea453402140f580523c3401a81451b6a35bc2c0838f1c9a33ec104881b1d623c642ef822b1f321d9c6cd86271e2a106c2b5858b12c64aac2db40359e2e00a47868d6f1f1e04ba014cd6f005205ac01a80f51da608749768f1681eb05ac01480f503e63c5a07ac16b005205146b7810101ea3c441d883af1e2a084497e8eb10b0e19fc1138f1b01d23a1423f8daf04fe3bcc35e81e307062c4a07ac21125f63ac478a822b1b36020407a416b9b6a35bc0a28029025e3c5c72680490a5e020c1048eb10bbe08ac3b38d9b1e2a03d4788864b074a034423640f5819207d2068c22d017a0fba014c357028a35bc67d80291da636d410e8f1708c6350431380d10bbe160c0db83b90b7618ec20983c8805333ec6b78029028a01242978c7d1902080c12085831036062c32585fd03a2176c2ee8f9d0dba11b40b5828104f64cbc6d782311de63b94742813303921cb407a418b810633ec1ab838f1e220ee40c586490ae23eac33b8f1a8483080c67d8d6f028a0e3c78b856d07821e143c387dd0e32084475882271d0a094c78a81e50b1e258c2db8d9b0c52090478c42538afa070c01f8796840733ec6b78145071e39342ba812f1e2e020c0c58f110c960824758822b1f32089c6cd85771d0a031c78a841b0721062e06983df1ca106261188d9a828b062c0c4814503e700d497641e784f63b920edc39506c105160a28db481a3191c31e8f1501a23c620c5c1451da635bc67d80490a5e06240c58f1108e2191c31e86271e2a3c640ed80d183ee03441018eb1003e0e642b48f03082e1f74742871712c608ec6cd418b9da635bc068818b03b73c343998db48397072c222931083170e5c30041899ade0514769821d1e2d05160c481db0e923c340c48d6f03ce076c3258f110316192478a80830c7e01240fa8395019210ec6cd8ba3045605140f98eb083b7079c0c48d6f009214bc78b81db1e221914234812f028b00d403e807900aa013c213851302ee05140bc41f5872a094a0edc18b08523c5c0fa8f150c9e09e44e4839503b509e606482698472366a0fac22325f639320f3c1891ade012429784711e22062c14f81ca831335bc0c481e703ea3c5a129c3df0ad239420faccfb0c963c4406986491e2a0e6c4e483df1e1a1ccc20d899883cf189c67d81e71e2219343228f191e2a33ec0ed85d10aca0f9428f87850fce17c20f3c0d307c2079c4e44189809214bc0c484711e2107460bd8285205205da0c4cd6f03a2020c0fa8f1519f60124069839b031211144e841898736034c00f8ba9014618b438f8f190f021cec7868581234d020e0418081031107d62bb8f991d6208241ce8fcf1c9907ce1048e4c83a333ec6b7804903a23c5a0f3c39703b73c3411187331c99074629784711e22034c1f081cb93ba112c4e441b58b02466a0d0c39b072e3c542bd8f0c83170f841ef8f170e923c320c4c4651b3504be1118e4c82030f841f28f1107563c3202bc6b700ad03ce13c8dae81bf085c76940d9845a2d3a06ac2c7140d01ce23f87d48093012406a8072819715a42684073809201cc08080df01960c6478391250312036417e89f881b30c64783912501be04ac0b08197031203cc05580d91da6097417e8b2a81b3093c17e8bd91656027c06c40f385fa29e2065c101009201cc0c580cb01e626cc4fc885f12ed03ce0798ed304ae032e0798ed301be2e6c59c89c1060e032c783812f1b35032e0658def03362e6c59c8a4321b220848118475173212340d0418b83a20122079c26501e608d4783912503ea0622079c2651b3614040c481f50396115c7838ef3045e3a140c580f300fa33ec188806504a5062e3508627071e170c78a84cb1c9a3e3c140827f04e605367868f1b1b5e3b9432b814c83132df44e08af71486019404f8cfb1ade04e658b9068825f062c6f741018092438403940f380fa28840da8cfa81c326bc78a4073809201cc06ac19d1bdd01ce070804901aa02ec0398b9717fa0bf4783831917fa1b245cb80a1025e0402039c1db1e2203cc354807281e704e42d44073817603540ed8f1103ce07d478380c30a0201cc6f7818901e631f427582688273110414d4073817603540ed8f1103ce07d4061850101e6058463d8c7f03e60dcc09c832d20ee0ddc3b8807316c5097e22089da83cf2df422489c083b702ec06a8c7d08e2030c28086a903b6079c4d48def04be07d4783818904d3441c34082690d922d7437489b30936)))) (q (q (q (ReplayFast.packedGroup 6 0xd678b8c0f01b23932013c025046600b2012c02d00520f5c78c8025004e07cc67d80351e2a010c74281e5008a35bc041801f040a3e04786875707ee1c7478880d30145012600f80c701a101162c58cfb07ae0fec1fe8f111e1a26bc316856906ba1202021c0351e2a00b4012802703e633ec01483d726063e3c6b78f0d135e020c2b48e51018e062201ac02d004a009c0f98cfb0b063c6401483d7181e35bc0e18f8f0106007c01f8f0d1b5e0d2c01a8eb1036617540218e850b22011c02287571f020784779828104e63c6c772857101b501160d9834b0efe1bf41b280e503ce3c6a021c027004a00b42c181c3007e36bc00181f319f6303c6b7801f0106192401483d704623e8482192ef1b360b3c1c7804501923bcc051813300da1c7a01ac02701ae0092013c0251e3200b40148e4d00863c5401a8e85004e366c1158eb1041235bc1fd83fd005e3c4478687850c5a0e543ee8348804f39340218f15006a3a140ec856b004a3c640148ee30eae1dfc0178d6f004e06ba017c56b07ae0fec1fe8f111e1a00bc0ed40359e32010c78a8e4d0ad60094016802907ae00d475882091ade0fec1fe8f111e1a00bc1ca83610efa1ee402440439c9a009478c802d00520f5c3248577010a3a140468eb1041235bc1fd83fd1e223c3405b8cfb097244bc02192f302a216141268d9b0672102c2a18078816f15d401781d7008e0e5c4af8ece811b00a401680251c9a021474286491e320f5c1158d9b009602346b78083004e0324051871f0e361c043908ee3016e05440eb8409081633ec78883b125ea0eb419d81548193192463e8c81018e032467d8f111bde0ec419e92f500fa0df40a481410b2e0cec85a408d9f360092042c5770c923c641eb8c7d190208c42cd90431b360e3c1138eb1041202146b783fb07fa3c44786840b005e15d41b0877d0e42023467d84b925be48ec0918422811b011406680b680f32c6c58c84511339010e1338585066a0932012cf19005a00a478b802500863ac4108820b1ade04bc72640439e2e17441eb804325f64bf41138f8f1e2a158c2c38e851e1a162c1158f1b03620d2c6cd804b00f202260f18ef304fe09cc0848dae80f318a42e880891d9d010e78b85d11c9a15bc1118d6f0456089c6cd8e8500f23c5431481d90296010c78640799c9a088c6b782271d0a16441158d9b0ade17441eb81b502a20234788862b0816182403c87ea836b15bc2e880431e1a052c1fc862b1e21010e01781ae804b3c6478b85d100520f5c67d81b503923ac40d982111ade303c78a85650b163e3c78689af0086009450f81f9180e3bcc78d82730cae3b920e4ccfb1e2e1744016802907ae089c74281cb1e2a159431481e50086052c6b7801f0392366c063808101a1072e01682271d0a011c0d8802907ae303c2be8d6f03863e3c00f803f1e1a36bc1a5822b1b36031c04080a30e3e1c043c086ff1dc60d9407281e11e363b9413b8ef2836b33ec72681b503963a120a5c3f90456052c78841cb9e32075c78b820b1d62008c2b781c9035e366a0e4c22b005906d678b8e4d041600d4758404399f6010c78641099dca036e1b2865724a1023632683b106fa4bd416e807c806b089c016c08d006a07cc0168db481a33b8c95d80a2811b3c5c769810901a100d67698035011a4c0c06d418b9f1e3c3206dc21901af160c57283ee811b3b4c78b808d01a308746b7408d9e2e00d467d8ed302a60344788808d047a3a146078f150f961eec274408d9e323e3c04640d199f600a41eb83f91e1a023478c823d1d0a08146078f14811b3c342b68cfb00520f5c6078f1503ee010e4d7848123a6010a044c75700f31efc2f8403599f600a40c58db51da639340f4802307ae0fec1fe8f111e1a035c2ba839706c210543c38719065601bc6cd80470069012625b818880573f3c1c081c31f1e0e3c3508677007e3c3478d86691b5d00a60248029005601e49818e4c80f3320463e81b501a200c405480891e2a02340438165083a3ac403c8f1101b618fc0b5839d229e0efa06dc56b1e22366c78c862d08163d3c3f687db01b607bc58b845f1de5036e2c585b7071e2c7a044c6490aee022203cc1b501a200c405480871b36023420e8eb10a5e31f4640864b039201e406d846d1e2a33249978f0d046600bc742858f05263e2a0dad30301a200c420e841481a34c0c068414b85d2366a06dc64b011202a2068ce4d01b63c542b5841b01a23c4467d80f918fa32044d689ab02960ee401e858102ba45ac1c390e882970e6c297816b036a0a6c31f8f0d1e32162c2db87d90efe1204223899881b7072c07c406d8e2a01b2068ccfb1c9a03e412785eb0a5e10a432580db08e211b41c7838501a23ac40e58f150ad6052c2ff82491036366c6648f0d0776131c1198e850fc2081431a88cf2591052e67d81cb1e2a052c2bf8cc91e361b747868511265e021c05480391b5e15cc30f8ae8829731f4640814b0bf9072e63e8c810ece052e7ce816d1bdd03e6981802d9f361052015c029005600c40a58c0701523e3c78d8b1f162e3c341c78131020636bc23f81cf005a03e20a5c1cb1c9901e60188c7d1902072478a81ef03b23bcc74281432476014c0a580790b3e0e9415184c483973c5c018841d169d072632683b108e106860a18079074a0ebc3eb418b9e2e3b4c10b8e4c82d7) (ReplayFast.packedGroup 6 0xd540b38401085221bc12d848d04be156c2a7819300de17f40b3810900320d541a8840108520084229886f029e082413f8677006a03ca0a7c06f04cd03ce079814f008220dc4308519099e0bf417a87f8829f0c5443f88910a322fc40a743159b460c544ae89470a32053e17e82f5029d03ce17a80f2862b17ac29c87c70fee0d3c31c425b804223f448089110a32484444d81950d52235a0c9c193043b002c2a781c304b5064e037803504be008404c89ad0326169c2298105803e0bd4422887512122404478821d1e7503ce005801300ee00d4010888310a6255c48f810501e6239435481ac8623192c31f841286030064104864b04b50a2e0cd8a3080df00841aa8353051626b40378e5d07f60b64942833e80df0a2c4d68013003600640058c8300de0b4c178c02106a60fec12a823903110a2e178801b0aba157c2a782d90cee0a2c13890908517002c2a780f70672070c14542f182ee19dc814428b8032082212fc0210a5230942ae801b0515096e0c2825f0425086e2778fa30d85059e010835106aa059a01ac03504b6096442241538436054c74a820f1dc10a2e13882db020619dc14542eb8016006c2af80c30a010ba6146853685cf1864209419f85f2067a16ec5c310c50ab626082ac82430d44664812085ab17e472e421b82a6080410d8ec085a72d541698e61041e3892169c20704423b02126ce8903ae34220a4c24d02910b1e64d8d3703e235ea155c20f1b1109be1378d11044a3632137c221043e345a097c70f1a3604ba12fc22d0456127a0dac1b5134d05ae1378a7a818f031c0b589cf04be27d2151c5431f6611aa11ec6bd07fe40cc2bc823c828b40e46a840c7828a031c5dd844317a90a8673f8cd303da385214fc969134e269454b897e853707546624293874e1732146c51b0a3203a2129c44704a509e68cf8113188109be0008a5e84d30c3483f425388a22af2086cc2b0cee0f143468d51213e4bec08640278a9e009a126c7ad10b909260de90b6824b0c4c0924241882a10446da423d89d6410a11dc26f055508de6bd8d630d4e3602111c3831de50876971897484330a842a0406f807601ba0f4c2bf03d107ce16081f2834311f40d041c58abe0712069c0d305cd085e0f28416842b14b41ec413182621372061c0c300424732104cd3f07de084a0b9c107014e05ca102c2570a89080e74681d71a1d07de05883890e46027c561416993b23ffc2614155a0da05a2027c379086e148426d811301622764261915d0d4a13f2001c1610006004c2c4400382c216240aa80030022013c03641f586120d120f9c1310f9e0aec59e41eb897a27120b4c16925ce2cfa0b4c30903d50496092816883d70c1c54841e98d0a44420f3ca7b141e013452f41db85fa10ba0e8c7cf0779073e6518c9f03b232720e5c1cb00ca01a452a41cb93a601ac4bd41c98b1a259a0e3c559144906d62768b0a836719e48108fe48363037c4fa414996fa052421f842d16d906be2fc916a8343058c28b4197806e0ed202ac07d222613ac02a83b483170584190418986a60d54248417d8456127c0dd822925a1012e02581c682ab003492d4151a3de05da084c10902f5052e68c8d6508fe35b20a4cb7108562e1a0a1c66b207105067248d6904123ab2097c70f1a3d03ee05280fb238d047e2238af0821305e40b081ac81e7019c65640e580a2203206dc23520cd036608f819681af1b8c068c2850f2d009e2ae835505fe009a064ce9f1de2082c71d40c7889e0a6a05bc99b15fe019c50d40a381463c2c1cd8cf281470e541cb8cf48107020c789408d997a33dc1058cd680f301e41b440899b32344c1118d8a810739241058eac80f301e40ec81e5197902066c5820b1b2501e67248cf503ae3a0a037cc0f03860b64913406da2663dba02bd2dd02e214ea024c65b04e1011e04080488087179c37a40358bc22422017c99d12e601ac4e5402d895a109a015c59b0d72015a014c05300620682013c35302f900960b68516803f00b401280350c7e009c0f9858319f600ac78a801f03ca16ba00fc02d004a00d431f80270b0600ac78a81f319f600a41eb93031ade020c00f82331d0a011c01783f71e22034c1cd80a30e2601ba017c02907ae00b40128035004e07cc67d863f0b0600ac78a823300da3a12015c5950055009e012802d006a18fc63e8c811c9a009c2a6802f19f608cc74281d91e2a15dc25c86c51d660ecc35b84c500863ac42dc8031028500be72681d70b5d009e7268035004a00b4014802719f601e40218eb10b7208cc7428e4d07ea08e46cd80891e2a163c017895b1f1502262ec863f0aee165497984b91d16108431240279c9a009401680350052009c74280891e22010c75885b9008e008c1eb83fd1e1a15d41cb83610f0e1c6403780cd04d102267268079806a00a41fd8d6f00863b12022cf8f080d00d6014802d004a3c5c01a8f1500f201146b74085844635ba03cc56507ae08b475881b30ba603647268079180e3e3c78d8f0d069608cc742858f011101e606c8e4d07ae01e467d82331d0a163c7c78f0d180e3c6c1198e85045a3ac42c282371b363e2c3ab877f06ca03cc175407981b239341eb82331d0a01e478884e90fb21dfc240818a80f30f5c1fc806d840a3c3201acf17004a00b401a8d6f005a0094022c22d0831010e016822d0049)) (q (ReplayFast.packedGroup 6 0x2fbc56881ed02b2058c81484cf060a449c33b86710e8a2fec13890230ec61a1415f82e3027a0a64282833505ca04ca085ca7504a603dc08e8951020e042c5f78e8b00162ff459389f515a20c1c15d80c484a729d408e80a1059640f407bc11d03360ce456889f507e22ff412980a101ee2fec13c8b2684a704740cd8ad106720fc45fe919f0e8a408c1948bef099e27d4125c38b164d004e0d28012843b06b46f0419f818601b208ecb971dae067c568811d05f60bd413382011d920c6c5fe419f823a2e5c4a889f504ae0bd44f581610d5203b40cf81070212029c236802d04ce3b2a08ec0a1172e0bd410e8a75056e0be408e8ad113ea095c8af87711fc243645fe831f04ce3b2210ec11d15a22e5c8928501046a391c769411d814204745cb89f504ae0bd41e840fb814e03ea100c2f508ed07fe62f821d040207fc61a421d98c6081c616412584fe0492104c1a902a107860f0858703860014606827b050a1e5c1f7801f043a08241068e9c843b07842c38c0d050a049400f81c3000a1e5c1f782e505c2100c19c8eb48267369c0998dca841335341728d5883df33ec66f820d193507b61f7840e83c31b8c2c19303038600fc05741df8396071a0ead32f05a200b46b88f01044a3c7a092c17b02ea4c0c606858721cd002e00581248367002c0d940fb801603ea036c00b00d9074e00584aa8183002c06041578016055a0e2c00b079106c60059020833f002c1e541998016438a0c9c00b23c503fe00580fe8323002c477418f8016493a0c6c00b05d9062600581de81bb002c06e417f801643a20b3c00b2135053e00585c0827f002c7e0413580160632088c00b0ac10416159824f05e503ce11080f319de075466740f383da075c73e40df81be396c1038ebc81bf08841078e2081b7036c0f7843281b7382c0f18e3a813308841128d2c810b0a8408881e1053501be03782070b7101be726820d1a6d017602d8e4d1a6e0894730405b80b6021478b405b8442087c6be4035987630f428b402d806a00b402d843108762f5202dc1b1006b1cac01a8439087a276a01ac72b13ae11445e3402d97ca037c2238bc8804f1c0c0d4802d054500860d48542803b0674957401b843e388200ccd5115c20f8c0e1401385ae2d647eb904b02061454018800f03864c0c84c400b80160d4433e813480170084005801308ba0b9a009c013001614bc06d802700b6008400c8965122221844ae804d04c624d41c684550b7e224200cc013001614bc06d805b004200644868683009a498c47a887508aa16fa00cc01300160064297805b00422164366804d104a21247df8455200e16fc41b4019802625043b8888e8027036c02e802700b622bc44d88b11fc60bf441387790ca220e2005c0db00ba009c02d800b115e226c45288b107aa22a2005c0db004e002c00d8019002600d44ab8911003a138c430403581b600d447e8f91120100d606d802700420d44181803500de49a404c81d310a60bd4251406f80ba03cc037403580420d541a984290312104c9428619047200d476e40f3851a484206dc00b0a9e070c009801b0032002c64182d300ba009c009801b0032002c64180db06a2008493480f307ce0bc40b3800b0a9e070c02d8ee70646007c0978e17027e322c42c80630b9d03ce07c80190016153c0e1820881b7002c2ad80190a9e02a410e85fd04ca100a04cc05b12b2254c487895c80bb017400c800b0152004c00d8c830ab6153c04c85fd0622100a04cd2b90332066c0478013003600640058c8302120b24371408f82c206740bb405d8042017422a812880bb00840b0828b00b901de40282d280bb0d440109269006a01dc02e809905d6041203bd25f004101761a8802706aa059c200842925ae007c17a825a804f1b3c0108e8b06a2002c00d8019002601749348c83006a009c6ec80210a520d5423c80250805009e010855f0c46036c013405d80ba31340378e8b0016157400d855f0032153c009808f00ee139424f9067190602a411a8402811f016c010894b115e243404787d111d501de02e8c4d00de3a2c010800b0036006400980771072226c455825305d21f343bc819f0fa2175a03bc05d189a01bc269828d0d9e0084294847906aa145c0ac855f0c46009c2099067015610a417b8ac50a6501be02d819112a9017636780210ab6153c7bc86df0bfa00842ae855f06a6153c17f846680b703cc0c780f302fe016c037891f00ba24bc221814f00ce097c005801300ee0d4400c854f10960d6467f81c301520c02037c0f31456008202ec05b01e60084515885280b703cc010805b00ba2054430405d80b603cc0c7825f0016004c0bf8077029e00841a88e23102a3024125892680b703cc010835124d2123412f800b002603cc0bf8077029e0d440378847109201041ac8d0300ba016a037c14f09aa0a3429a87cd0ef21c9c037417f80420d441f5406f82fe03cc03781c5113505fe0a784d501e601bc0bf8845031e23d499587c11f0e467a0bfc4d506060c2c54a88250dd617fc209849f085202ac0bf8538829f03cc12f802106a228ac441814f10ca388c40a818f051a4844448414f838a03ce010855b06a6153c0c985fd01e60fec12a81890472097c0378035013245040c480ab029e0bd4769414f908a21d4484826b120103ce2ad854f032617f4246806f06a2) (ReplayFast.packedGroup 6 0xbd407540659fea415c03e801d146a261c4c2897f00d64424194836d0fe20102030ca350a5e0184032899b107601344d2806d89ce059a032c303200e0b047c3877101650186181806101ee02c418e8f870ee20194160809a80cb0c0c03080f720ae00747fa8a350a5e0194273914101de10a40fb8afe80cb02c4181806d1eae2c244f18b1280c33fd482b807d003a28d4297845d24e228ac8b1853d098e03f41818113021a01940368cfb1a0e018419380cf03050186372848b00c2110c5894065860601940478cfd046a024a086c07d008204344d285551daa072c681410da102205c4cd40fd88ba458c7fa905700fa007451a80fd130e2614020897f1daa48da07ec45d0a7a12b425480191fea415c03e801d146a068c0758619083e144466f852703de081c8b5803b198903de82b801d146a03dc27380fd021a22fc0b3410d82260c0c1608251066241d43b887730a063f8481186e9133e125424b89ca81fb22840b340f79fea01f429780f701fa0194085c2f519f503f65438b1d009a2c3207bc9e9131242044ce40ef89b2044c0b4837901621a0426b40ed8c960172075c1a30931023e12e806519cd007600e808f0072067451a8fcb096246547b740e783a20f6c1de81f3148d038e7c7840708024bb4289811881b713fc15440c98192036c70d82211d4d036e103820f1c8103161878c5f18ee082c61a40bb9326049c4ff40b780d20d0a050c0ed05bd006600c809388ba186493540918bca036c04880f303ca07e4704409181e6179465d81e3196901b60d180b7009a071a030cb0b150a2c242458a1880bf2bbc2218af0809f3c347888d6f04fa33ea019cf211e3a33f413e8d7280331174115861901220fbc32940138d9e0c7c80281d320ce17ec10a400b8c72233c29c40038b0606dc0b68f9d1a5605fc7cf40018016283c0018a7d0d9e0004049808f0dbe0fec09440018002000c53e800b141e0c5c5228013017609b44bc8a6714f6095c21d84d30a721f343bc83330586288a009c00b141e000c53e831705ea2912005c887000629f4005818f241d002e0018a7d001621bc53d8a450d9e4c8c05082f5040a25e2005c0031d1629f2001c003141e43744a080a10f82004c0738f430fea0002001c00b148a1b2417e800314be006428d897925b2124c0ca87c101421e747f0812b0dd21284354831914ce0bbc5144019800240fc05086e50002019c0ce800b148a0bf486c88270ef2457c15c8f7514f5000e372800b148a221c444888500320004033819d003a023c881818900720294529800305ea095c036823f046a3a4467081fb00be01a403080c30486091c07180eb13161c147684019818a25e40058a4505fa15447a1400b8dca013c019801901de028453d800b24de283a077c6e50066006489180e7141d006644381431cba19dc20682d90bf603dc84f85970032166c7494033910e00cc027852f064605aa005c8870015039e00986e501ce29147c8804e81cf25e453d86cd06060912009c6e5002603161948a6e80270314009810f0189035e7c88040818b3fd400f80010652039c17a8b9f17223e4455540778206434c16d810c80cf000403389fd11be263c86e87f50141019e0278001138627f44fd80671cd2270c4fe8fe310421ef434189791ec20dc42b389c313fa3f8c4128fbf12f2401c4c7801d01de0b1426d88210ec6408c40f87a505fa45a4020807713ba14743b4848306be40fc05081e9022e085c09d4077938627f47f188251f7e25e4803898f003a03f495c803910aa02940cf4067800206740d3898f12f242044d1404f800206a47e881ab00fe013c4fd8a7b02622efa027c0011fa206a48e885431f9612c403b8429098e06ac0858067009e079c53e8a6f141e11543668a67103e208c1bc87a50f463cfc27980d680cf000408581a923a2150c7e584b100ee131c0d589fd12f201044c7847300cd01de95892b909be10441fd807680cf1a0c2918001009a044c36689dd1042115427c8788809f000408581a90a86019c026804f152e2f6c22a8bea80cf019c0d48fcb096201fc8e881ab018a137c1b78abd159e027c1ac872f1ae9042e0d48fcb096201fc0d589d114a62f0434192631566031426f40d781ae197c371902902ee05d41fd80ef0ed2297a06bc29d090a297c07781750a4a05ea062c1a91f9612c47e880c5259a2b5a062c1a91f9612c496681a91f96150c22a8429098e01fc8e88fd115b22b3c5598ac70d0611cc03382690142045c2e784a680a30624958400192a204740288bd5064600045fd80339cba103416c814f073a26fa006c0510216035c6da810b023a014496b8ad1018a2ff400683a91f1a08b4115830904520752006c0510216035c36e9029055e1b8c057822d07de089c11586d302ee4cbc168800d0ece2c9c019802d08dd035e6a080d68217047407dc1e11c3903de33c867702fe1b72062ce8b0239014608e80c505ae03dc4a881a50206412c5ac8fd701f62b048eb924b00a60144285829303c2045459340c5823a2544062800b82c2066c0b9800a818b2b4453a811d06522fbc08582b305962c9c0508305018a27d2085ca7515a2044c0ad80f7023a0cfc17b81810e8a408c085830d0141042e4fa8a7506522fbc267824a81ef047407b810f002503de08e8a7501ee094c148811702160ca4958818702ea))) (q (q (ReplayFast.packedGroup 6 0x99400b40218b86167200bc64d0436042200ac0f10362168c09f400d80be265a003c265000e005c00481b703760f3c4da800d01924a04037400780ca04b4010804500ce001c132803901ee01bc1148f8d03da0c9400a80950092145c0138ef3043e304201cc1790a16062c0b0803b20da3572003c00726060f4c2f981c102e200e461381450db200d40d740658042019c032806922123032034c6e300ce0084068806581320324003841d00720f4a010c067004101160338065004300842fc807e804317e4010804480cb01a4033806d003a099403d86490c9617dc2f9808500ca4bf458b81fd00dd019603283b91f1e01bc114822b145212c4880408580f617dc32586490a5a099409c816100ca0ee41b1815d06ea0fcc2568387080a1b6457a407b80f601fe3718c070822032203dc2650132201408440718292018a036c06900ce06341328155064201b482b821c80db01f406d8cea80d3019c1328851031a05541908ef4808b011404c40498db2012414440218c96008404c86df0dc6161c0e180050bcd019e13289b501ce019c0348afb1fea099457b826515ba06344288afd24de0862034c265136a019c07390b100d20af45c9818d10a22e845568ff5247e2e62034c265136a019c0738b3d04ca06344288b3f1fea2a448588b37167214643f7406784ca039c127818d10a2019c15a82c3153a08045b44067a162019c15c8a8d165e2c8c026923f1651019e540820115d9019606d8cf080c701f406d8d0680a3089c023ce5f1c2a07946624043964a11344214041823e2bda016c1dd0c7e08b4041802d03e2076408b402d805a01040f2810d19790106702820f08b207c40ec8cca805b384472d81e519810086010802d0422089474f402d9a86083c08c40219d4e35841068ef08027022c1148042800300844b6800112fa1b3c41a802d12f601044bb916512d60e4c4b3816100263912020c02d000225f441a852f01820d340e4402d800225f441a806c80430004745897c800300b44b3883500420004038897b008201a406b4041808225b4010802d12ce000403882d912f50006020896d00020784132824080030004010804112da00b44b38309008e25ec269915510421ef44b490c504d225aa023c04112da07842d9867705b20512010c04112da00b44b389771fa24744010807f12f607244b7901b0152115400089730b5a10d40828a6c808300b44b3804112ee01340008259040100b60238977005a01ec4b64047906a01044b6831300a1010617e82f5008e010428c84c90ff209444b44047808e12344bd404785fa023c4b4402d8dca25dc0268067005a25ac46f897b0572076a016c02d207e25da016c161106a1aa488f80bf12e602ac05c843914c604dc02087c101fe23dc4bd401f88f612cc25a863f0b460662006c10301cd002e6da800b052a2d6436c800307ae38741f7822b044e08b43708b17189230140428c171822011c647400b9b6a3874001902902ee0ce40d282490bf640e40c983ef044e08b458b801f0b3202f4005823d1aa1002e2d28003205205dc0d281a9049e483c96b83230bd6271c244837f010a0a7c0068a8915163aac005400d80c6003459581f51631007e07e8d508007000c01685df00ca08ac3b380f91a820ea47cc80d502a208242c0822d034a0cec1f78227018e0b4435e801f162e0ee4683846f038d03e6132806583c2000c6da403ba17e05e428786e0805b000c07d4027986630c428b401f844608dc10f8e431cca1a9c72f4003800603e419d8f9b26062cd2001c003003e009c124839d0dba05fc2c1830d0289000e013801f073a1b741a0850d0a1205c4001828e803f3e6c2a580270dba1b440329303051e051414481710072040c1a3834100ea192432582a5003e4cd4087869101d602cc1f6839b1611009e0138f9b0db200b4085916b00761052085d3030c2500b698181fe804f1b64013816d04ca104498180d5005a145c63e8c5f040e310a07ec69d0236168a013c57f004e09942fe402781fa05d4289850f04ea0d047cd857f10361b642f9916b046a042c01382d1018e043a07ec285007209d47cd86d922d600d607e8c7c805b14a428585070a4e00b46228c75006a081c62b40eb81d637aa08ec3670269046677882111ab5045e6678ccb041e331a063c429005a178c063411582ee05941f741138216070a087cdd11bd2081c6dd410b807e00ec0bd40819b2a0204110810a821b32dc1078cc082170aac6ca40fd98be081c60d40f78b061be2077c1f119a903ae34f8dd31a46081c9818dbc81bb3a94777820d040e357c9818e3e81330264298401b8282006c10680dc81bf386c6a1821f1d3d01be0378ea881bb081c69940d58bba416c15740a9835202a42c9408381be020a054c1a904ca049412040998132358410f8e408123089c048401b80363522044c26f0111001e00a80070151033e1038eb4816732ac1038ca88137104410940939bde37fc1108dc0811f1c348aa406d8d9e037436e40698242388a032c24902ad014602892d680c306f432c8110809b00747fa8a350a5e018402681c9106a01b2026c06500c23fd451a852f00d2286c433804d00da2892034c06120ae00747fa8a350a5e023c034887700da0352047cff520ae01f4085406580c23fd482b801d011e259a030c01d1fea415c0308065011f) (ReplayFast.packedGroup 6 0x152c8898265044e005c00c80db009a06d40238078803333ec1108d0e802b003451a85270a8614f425480150116006404b85e700490056169800d146a14f4254854302da00444d585270c9218fc7ce80130bee0712009c4af095a4452003c00d1fea099430b934110de001c16f80e7002603243258014801b006c70e8229001a48cc25780ed0a79003600d8ff5001a03b48a0400d8036007451a852f04ca003400081eb009a02ec130400d8036387400c822b003a28d4132800d009a098404f802108622fb4565812714d500860139057076e01f42768c9a801b006c70e80190456007451a8265001a415c031807d01b6192c0448023013e00846b740278112192c68a400d8036387400c8a3504ca415c006402396f202c4551400d885201f40068023016e10dc5bc402396d610c45b6402199320884649401b8042006c02e8265004606b408a812e8047008c02e8103004e004409182cd051e08ec0af857f00e60442013c2291c39008e0dd8e1c804308ac70e401b82c2447c00840158afe31c42a14011a212001e002801100ba00143718281000d00460028c0d05a608b400982290022099442881550029005e72f8e551c2a33142f78e60802b394c78382211e45001600280170bf2005200bc011000a303413288511f360c840aa8e53019e3c1a00ac9ab025900160038011000a4bf40a38d24800b17e413280070c9618fc32480110c4e005c0db8f8f03860a0409683b9000a40a41f7801b002a013a00dc231045e00cc06c8154802f099400890b10bf2192c31f86491c3a08a4115817d07de001404a880101b20ee40aa8032802b0ee40f780151afe35dc6ba8d3d1af60e6c0654015841a3aec13e8eb88023004413282df000d004601c82750022008400b802300f600540178027003619242e1807d0055006e1108207037e006c31f823301060764737401b843e081c132801b0462016401480470c96109443180db00c63374650840b005900a603e803700a613ac325819700e9006e033807d003604e423080510c9d006e0df801b03b234e2013c1bf04ca06ec116822b044e009c324864b0bbe06c401480db00fa018c0e78c8d081600b489e8677055d00b602189bc805313ac02f4027844e08b410f8221037e0994013864f008e01f4230813908b6076469d40278b86036c03e8d0e802b06fc7798207005206ec1168227004e005432780f30b8601f200ac1bb0c92177c00a9238805306fc02280c901be10a4324805101de0372011c0170042099445b804104ca19dc72e85f30322192c0d8911700c5005e00880390052005c16d82f51de5005e00b81bf005a0bd46b382d30d42189c324863f1e323c542c5856b00a216d467d87d900463b62016c6a10c4e08ac1138e5d0c920bd46cd8f1500963a12014c011037e09d401c802d0c96193403d803f019203146328083005e07641038221008e00a4737403f805a01ec326864b002206fc13a80390376009c017804700fa118409c805a804f1934325802700fd00b603d8011037e09d401c803f0442012401680550c9e00ac11382028057088410381bf01920c3c66d802b03ae39ba02ac2070c920154032406780ce39b40eb8cd880cf07c40ec8cc680cb3afc0f88cde80ab087c0df8f9b058d0126110820700fa13ac2e180490c7e014402a81bb044e177c0d8805f8d76280c09f4055837e3872028c13907fa0152024c64f045a3b02023c221008e089c12681f103b2333a023c221040e06fc04181f119b500fe0088275007200bc7794037844e48ec632402f837e189c63e802f00fa0e3c2e18f15006e07640808e1c806f161491d80f51b3500be0df841b19f600ac0564011802200868a080178c963972008c011002e192432680211c9a3c447c78c0d25fa3c342038d6f01a633ea010c017002219340108e5905ea010200bc24f04ca00440178039002e0bd433b807705aa0abc72e85f302ce071432584eb0c2201c2010c1c3007e30341328066802f393424686a11f1e303497e81c3022600fc032801704e60b6c140806d0772008403480a302962c0a017c1bd037206dc46388b3116e123446184c90a320bd471a8e0b052e1fe2008c05f1c9a00bc08181071cba192401b8011037206ec03a8e1d02e203ac02480b2806f3974017810300be00dc70e802f00be05c46e040378c92177c0d8805100fa13ac0d982830d75009e03e80270132118409c402f8072017c01b8085005a099472c8cc51cc6390c16d808f1b1e03342058dc1035a00bc114822f008d00be9608a29005e130416e408f845608c4023c2d30c92011a016c2330c8600b2042c64b0c9a0144169407f8c9a192c2148091008900de01b807b85b6001a01bc07d0b86017c726848d04ea099403f803700f501fe03e8461027203b203dc055021101ce2ef8e1c806f01f42e184eb04ca00dc03a810900220dd4327822d0c1a0c3c0d880e480df08a41158a2880bf30340e1803f00bd01a67c78069004101b632680e1029901a6786827d07be33e4653847f01d100866838f091b5a01cc78740179ab600846748eeb002e09f47764067800e0b6c084405f836e064402f40659f1e05e4071864b1c9d017e1328108809307946d8404184ca2bdc4cb843b089a010457980b515dd0116064864b1dda38f41038ea280730acc00340278c9e1af433682b0802f)) (q (ReplayFast.packedGroup 4 0x341a0800b014e0a54186800f028a05bc36c80351f3d00360048b3506761052005c0091a7e06142fc800b000e0cec46a90288013000420a40078bf205dc19d800a800b1964138867b04ee0472000c267000e00042c1800501ee4c0c31f8649036e17cc05781c5050209ec34e81cd055a168a003c0010dbe1b8c1428c07217d0006000800d000e192431f80090022005400b89ab0206027400985f30389005e2fc8006802b17dc0034009802200040818009051e001c2bf83cf001a00c4325863f0c9217e42f99281038a1d444008b1f0026199a004c001059a0042003c2d300020034045801102460b3492c84b50976001c00880010452089c1668a9f2069001e0b687fe800300041328007035a024c0068f9b04ca000400381ad1669001e0088161025601bc169852d02560c64132800100de28a4003800d231605c42c2823904621aa49a086490c9600541678008802b192414780fd054e15fc00f8f9d00c1002615980a1018600f405383b900e2002466f8cfb040e3312004c1df05ea41dc20d81b4800f0034043800925020b4a000c007001a28d47fa854b222600741329057002a192c22e8ecd002e020400c80db009a00041db4019811a0434110820719b500060da84ed00d6000200bc0150c9a192c51a800d20ae015c8ec80071fea) (q (ReplayFast.packedGroup 2 0xec2014001800207840028003082900160058f9b1b6a000e0058003000a3e6c1f78095000d0016005800500050026004815280170784169841103c20172004c6e31972104474b809a800b0784169800d0016003c0b88287051e05b405380a500120a542fa83f50db23e7c0d081ff06720012007c78f0012) (ReplayFast.packedGroup 0 0x4004800104824c0c07b82950002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30036 : (runProg 6 (evenMask 217) (s30036,get4 s30036 0) p30036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h29 h64 h72 h78 h84 h87 h90 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30036 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1097 22),(R Z4921 u84 84),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1991 u110 110),Z5870,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2789,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z195 1),Z4102,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1348 90),(R Z5196 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,(R (R (R Z6600 u64 64) u94 94) u128 128),Z2176,Z2176⟩,⟨Z2999,(R Z7531 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z496 78),Z4572,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1579,(R Z5383 u84 84),Z1579,Z1579⟩,⟨(R u45 Z2310 45),Z6864,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3322,(R Z7770 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z747 u16 16),(R Z4772 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1802 43),Z5765,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1113 22),(R Z4947 u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2044,(R Z6254 u16 16),Z2044,Z2044⟩,⟨(R u87 Z2831 87),Z7418,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u22 Z266 22),Z4226,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1394,Z5268,Z1394,Z1394⟩,⟨(R u43 Z2222 43),Z6735,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3052,Z7589,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),Z4608,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1621 u93 93),(R Z5403 u84 84),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6926 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3382,(R (R Z7807 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z810,(R (R Z4794 u72 72) u84 84),Z810,Z810⟩,⟨Z1862,Z5787,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4004 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1190 87),Z5015,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2061,Z6336,Z2061,Z2061⟩,⟨Z2872,Z7449,Z2872,Z2872⟩⟩,⟨⟨Z344,(R Z4288 u84 84),Z344,Z344⟩,⟨Z1430,Z5291,Z1430,Z1430⟩,⟨(R u107 Z2239 107),Z6789,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3102,(R (R Z7629 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z596,Z4669,Z596,Z596⟩,⟨(R (R Z1674 u94 94) u128 128),Z5675,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6960,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3460⟩,⟨⟨(R Z907 u26 26),(R Z4863 u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1890,Z5813,Z1890,Z1890⟩,⟨Z2668,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3758⟩⟩,⟨⟨⟨Z154,(R Z4048 u72 72),Z154,Z154⟩,⟨Z1220,Z5033,Z1220,Z1220⟩,⟨Z2087,(R (R Z6448 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2949,(R (R Z7485 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z379 u16 16),Z4492,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1467 29),(R Z5355 u84 84),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2271 107),(R Z6820 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7684 u64 64) u128 128),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4726,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1754,Z5699,Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6997,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩,⟨⟨Z997,(R Z4882 u72 72),Z997,Z997⟩,⟨Z1959,Z5840,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z7354 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1101 22),Z4929,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1996,(R Z6040 u16 16),Z1996,Z1996⟩,⟨(R Z2810 u23 23),Z7401,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z225 65),Z4107,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5203 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2202 u110 110),(R (R Z6686 u64 64) u128 128),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3016 43),Z7557,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z503 78),Z4576,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1588 29),(R Z5387 u84 84),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2320 109),Z6874,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z7776 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z756,(R Z4777 u72 72),Z756,Z756⟩,⟨(R u107 Z1819 107),Z5770,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z7069,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3898,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1176 87),Z4992,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2049,Z6298,Z2049,Z2049⟩,⟨Z2841,Z7424,Z2841,Z2841⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4236,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1408,Z5272,Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R Z6764 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4624,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1646 u16 16),(R Z5409 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6934,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3399,(R (R Z7826 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z819 78),(R Z4839 u72 72),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1875,Z5792,Z1875,Z1875⟩,⟨Z2639,(R (R Z7226 u64 64) u128 128),Z2639,Z2639⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4020 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1197 87),Z5020,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2065,(R (R Z6398 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2879,(R Z7456 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z357,(R Z4296 u84 84),Z357,Z357⟩,⟨(R Z1435 u26 26),Z5295,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2243 43),Z6794,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7652 u94 94),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z609,Z4682,Z609,Z609⟩,⟨Z1678,Z5682,Z1678,Z1678⟩,⟨(R u113 Z2506 113),Z6966,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z960,(R Z4868 u72 72),Z960,Z960⟩,⟨(R u45 Z1904 45),Z5819,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2677 u84 84),(R Z7321 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3762⟩⟩,⟨⟨⟨Z160,(R Z4060 u84 84),Z160,Z160⟩,⟨Z1254,Z5039,Z1254,Z1254⟩,⟨(R Z2097 u72 72),Z6480,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7492 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4500,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z5359 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u107 Z2275 107),(R Z6839 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3234 u64 64),(R Z7733 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4735 u72 72) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,Z5706,Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R Z7004 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨Z1001,(R Z4886 u72 72),Z1001,Z1001⟩,⟨Z1965,Z5847,Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1105 22),Z4934,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2018,(R (R Z6098 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2819,Z7407,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u43 Z2210 43),(R (R Z6708 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3033 107),(R Z7569 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4588,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1605,(R Z5392 u84 84),Z1605,Z1605⟩,⟨(R u109 Z2325 109),Z6886,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R (R (R Z7786 u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z773,(R Z4781 u72 72),Z773,Z773⟩,⟨Z1841,Z5775,Z1841,Z1841⟩,⟨(R u49 Z2588 49),Z7087,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1180 87),Z4996,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2053,Z6310,Z2053,Z2053⟩,⟨Z2852,Z7430,Z2852,Z2852⟩⟩,⟨⟨Z309,Z4252,Z309,Z309⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z6776 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7604 u64 64) u94 94) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z565,Z4636,Z565,Z565⟩,⟨(R (R Z1650 u16 16) u64 64),Z5663,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z6940,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3417,(R (R Z7842 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4843 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1882,Z5799,Z1882,Z1882⟩,⟨Z2647,(R Z7293 u16 16),Z2647,Z2647⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4030 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1212 22),Z5024,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2069,(R Z6416 u94 94),Z2069,Z2069⟩,⟨(R Z2888 u128 128),Z7464,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z365,(R Z4304 u84 84),Z365,Z365⟩,⟨Z1445,Z5303,Z1445,Z1445⟩,⟨(R u43 Z2247 43),Z6803,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7657 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z614,Z4694,Z614,Z614⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5688,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6977,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩,⟨⟨(R Z986 u84 84),(R Z4872 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1930 109),Z5825,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z7326 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩,⟨⟨⟨Z176,Z4082,Z176,Z176⟩,⟨(R Z1306 u93 93),Z5044,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2101 u72 72),(R Z6572 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7501,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z463,Z4556,Z463,Z463⟩,⟨(R u29 Z1489 29),(R Z5374 u84 84),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2298 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3258 u128 128),(R Z7737 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4743 u72 72),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1780,Z5756,Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z7010,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩,⟨⟨Z1005,(R Z4891 u72 72),Z1005,Z1005⟩,⟨Z1975,Z5854,Z1975,Z1975⟩,⟨(R Z2755 u62 62),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1109 22),(R Z4943 u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2025,(R (R Z6168 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u87 Z2823 87),Z7412,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨(R u43 Z2216 43),Z6727,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),Z7583,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4600,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1615 87),(R Z5398 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2330 45),(R Z6908 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R (R (R Z7795 u64 64) u94 94) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4790 u72 72) u84 84),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1853,Z5780,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z7141 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3984 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1184 87),Z5001,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2057,Z6320,Z2057,Z2057⟩,⟨(R Z2866 u64 64),Z7440,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4276 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1420,Z5286,Z1420,Z1420⟩,⟨(R u107 Z2235 107),Z6781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3098,(R (R Z7617 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z588 u16 16),Z4652,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨(R (R Z2460 u16 16) u64 64),Z6946,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,Z5806,Z1886,Z1886⟩,⟨Z2659,(R (R Z7298 u16 16) u94 94),Z2659,Z2659⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1216 22),Z5029,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2080,Z6432,Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4480,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1452 90),Z5309,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2251 43),Z6813,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3189 126),Z7662,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨Z1742,Z5693,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩,⟨⟨Z993,(R Z4877 u72 72),Z993,Z993⟩,⟨Z1944,Z5831,Z1944,Z1944⟩,⟨(R u113 Z2708 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4088,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1341 90),Z5050,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2987 90),(R Z7522 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4564,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u29 Z1573 29),(R Z5378 u84 84),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2306 45),(R Z6854 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R (R Z7753 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4747 u72 72),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u43 Z1789 43),Z5761,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z7027,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨Z1009,(R Z4897 u72 72),Z1009,Z1009⟩,⟨Z1982,Z5861,Z1982,Z1982⟩,⟨(R u126 Z2774 126),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1098 22),Z4925,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1993 u110 110),Z5980,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2795,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z200 1),Z4104,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1349 90),(R Z5198 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,Z6616,Z2177,Z2177⟩,⟨(R u43 Z3005 43),(R Z7534 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4573,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1582,(R Z5384 u84 84),Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3323,(R Z7771 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z748 u16 16),(R Z4774 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1807,Z5767,Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R Z7058 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1114 22),(R Z4948 u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2046,(R (R Z6260 u16 16) u94 94),Z2046,Z2046⟩,⟨(R u87 Z2833 87),Z7419,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z269 u14 14),Z4228,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1395,Z5269,Z1395,Z1395⟩,⟨(R u43 Z2223 43),Z6743,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3056,Z7591,Z3056,Z3056⟩⟩,⟨⟨(R u107 Z548 107),Z4612,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1625,(R Z5405 u84 84),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6927 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3392,(R (R Z7814 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z813,(R (R Z4795 u72 72) u84 84),Z813,Z813⟩,⟨Z1863,Z5789,Z1863,Z1863⟩,⟨Z2626,Z7164,Z2626,Z2626⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1191 87),Z5016,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2062,(R (R Z6346 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2873,(R (R Z7452 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u87 Z346 87),(R Z4290 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1431,Z5292,Z1431,Z1431⟩,⟨(R u107 Z2240 107),Z6790,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3103 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z599,Z4672,Z599,Z599⟩,⟨(R (R Z1675 u94 94) u128 128),Z5676,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6961,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3462⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4864 u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u45 Z1892 45),Z5815,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R Z7309 u16 16),Z2671,Z2671⟩,Z3759⟩⟩,⟨⟨⟨Z156,Z4054,Z156,Z156⟩,⟨Z1221,Z5035,Z1221,Z1221⟩,⟨Z2089,(R Z6458 u94 94),Z2089,Z2089⟩,⟨Z2960,(R (R Z7487 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨(R u29 Z1468 29),(R Z5356 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2272 107),Z6821,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7700 u94 94),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4727,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨Z2522,(R (R Z7000 u64 64) u128 128),Z2522,Z2522⟩,Z3575⟩,⟨⟨Z998,(R Z4883 u72 72),Z998,Z998⟩,⟨Z1960,Z5842,Z1960,Z1960⟩,⟨(R u113 Z2719 113),(R Z7357 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1102 22),Z4931,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2006,Z6044,Z2006,Z2006⟩,⟨Z2815,(R Z7402 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5204 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2203 u110 110),(R (R Z6688 u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3018 43),Z7558,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4578,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1591,(R Z5389 u84 84),Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z6875,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7777 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z758,(R Z4778 u72 72),Z758,Z758⟩,⟨(R u107 Z1827 107),Z5771,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z7073 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3906,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1177 87),Z4993,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2050,Z6300,Z2050,Z2050⟩,⟨Z2843,(R Z7425 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨Z1409,Z5273,Z1409,Z1409⟩,⟨(R u107 Z2227 107),(R Z6766 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3074 u64 64),(R Z7599 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4626,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1647 u64 64),(R Z5411 u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6935,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3401,(R (R Z7836 u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨Z822,(R Z4840 u72 72),Z822,Z822⟩,⟨Z1876,Z5793,Z1876,Z1876⟩,⟨Z2643,(R (R Z7256 u64 64) u128 128),Z2643,Z2643⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1198 87),Z5021,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2066,(R (R Z6400 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2882,(R Z7457 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z359,(R Z4298 u84 84),Z359,Z359⟩,⟨(R u90 Z1440 90),Z5297,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2244 43),(R Z6797 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7654 u94 94),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z611,Z4684,Z611,Z611⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5683,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6967,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨(R u87 Z979 87),(R Z4869 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u45 Z1905 45),Z5822,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2678 u84 84),(R Z7322 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,⟨(R Z1278 u26 26),Z5041,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2098 u72 72),(R (R Z6492 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u126 Z2973 126),Z7493,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4504,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z5360 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2276 107),Z6840,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3235 u64 64),(R Z7734 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4739 u72 72),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1775,Z5753,Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R Z7005 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨Z1002,(R Z4888 u72 72),Z1002,Z1002⟩,⟨Z1966,Z5849,Z1966,Z1966⟩,⟨Z2734,(R (R Z7365 u16 16) u94 94),Z2734,Z2734⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1106 22),Z4936,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2020,(R Z6108 u16 16),Z2020,Z2020⟩,⟨(R u87 Z2820 87),Z7408,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4192 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z5249,Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z6716,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3035 107),Z7573,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4592,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1606 87),(R Z5394 u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2326 109),(R Z6892 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R Z7787 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z774,(R Z4783 u72 72),Z774,Z774⟩,⟨Z1843,Z5776,Z1843,Z1843⟩,⟨(R u49 Z2591 49),(R Z7098 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1181 87),Z4997,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2054,Z6312,Z2054,Z2054⟩,⟨(R Z2861 u64 64),(R (R Z7433 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z315,(R Z4266 u84 84),Z315,Z315⟩,⟨Z1413,Z5281,Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3078 u64 64),Z7607,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z579,Z4640,Z579,Z579⟩,⟨(R (R Z1651 u16 16) u64 64),Z5664,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6941,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3418,(R (R Z7847 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4844 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1883,Z5801,Z1883,Z1883⟩,⟨Z2648,(R Z7294 u16 16),Z2648,Z2648⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1213 22),Z5025,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2076,Z6420,Z2076,Z2076⟩,⟨(R Z2890 u128 128),(R (R Z7467 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z366,(R Z4312 u84 84),Z366,Z366⟩,⟨Z1446,Z5304,Z1446,Z1446⟩,⟨(R u43 Z2248 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z615,Z4696,Z615,Z615⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5689,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6978,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩,⟨⟨Z990,(R Z4873 u72 72),Z990,Z990⟩,⟨(R u109 Z1931 109),Z5827,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R Z7327 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3773⟩⟩,⟨⟨⟨Z182,Z4083,Z182,Z182⟩,⟨(R u90 Z1335 90),Z5046,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6578 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2983 126),Z7502,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z474,Z4558,Z474,Z474⟩,⟨(R u29 Z1492 29),(R Z5375 u84 84),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2299 45),(R Z6849 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4744 u72 72),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1781,Z5757,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩,⟨⟨Z1006,(R Z4893 u72 72),Z1006,Z1006⟩,⟨Z1976,Z5856,Z1976,Z1976⟩,⟨(R u126 Z2762 126),(R Z7377 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1110 22),(R Z4944 u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2032,(R Z6234 u16 16),Z2032,Z2032⟩,⟨Z2827,Z7413,Z2827,Z2827⟩⟩,⟨⟨Z251,Z4216,Z251,Z251⟩,⟨Z1384,Z5254,Z1384,Z1384⟩,⟨(R u43 Z2218 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3044 107),Z7584,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4601,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1616 87),(R Z5399 u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2331 45),(R Z6917 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,(R (R (R Z7796 u64 64) u94 94) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4791 u72 72) u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1856,Z5782,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3986 u72 72) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1186 87),Z5012,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,Z6326,Z2058,Z2058⟩,⟨Z2867,(R Z7444 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z341,(R Z4280 u84 84),Z341,Z341⟩,⟨Z1421,Z5287,Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z6783,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3099 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z589,Z4656,Z589,Z589⟩,⟨Z1668,Z5668,Z1668,Z1668⟩,⟨Z2479,Z6955,Z2479,Z2479⟩,Z3436⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4860 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,Z5807,Z1887,Z1887⟩,⟨Z2660,(R Z7301 u16 16),Z2660,Z2660⟩,Z3739⟩⟩,⟨⟨⟨Z139,(R Z4045 u72 72),Z139,Z139⟩,⟨(R u22 Z1217 22),Z5030,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2081,Z6434,Z2081,Z2081⟩,⟨(R u113 Z2937 113),Z7479,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4484,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1455 90),Z5311,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2252 43),Z6814,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7663,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4717,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1745,Z5694,Z1745,Z1745⟩,⟨(R u113 Z2516 113),(R Z6992 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩,⟨⟨Z994,(R Z4878 u72 72),Z994,Z994⟩,⟨Z1949,Z5834,Z1949,Z1949⟩,⟨(R u113 Z2712 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3795⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4092,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u90 Z1342 90),Z5051,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7526,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4566,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 Z1575 29),(R Z5379 u84 84),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2307 45),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3317,(R (R Z7758 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4748 u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u43 Z1792 43),Z5762,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨(R u29 (R u22 Z1050 22) 29),(R Z4898 u72 72),(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z1985,Z5863,Z1985,Z1985⟩,⟨(R u126 Z2777 126),(R Z7389 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1099 22),Z4927,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1994 u110 110),(R (R Z6026 u64 64) u128 128),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2801,Z7398,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z206 1),Z4105,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1353 90),(R Z5199 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R (R Z6628 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u43 Z3009 43),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z498 78),Z4574,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u29 Z1584 29),(R Z5385 u84 84),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2312 45),Z6869,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,(R Z7772 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z749 u16 16),(R Z4775 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),Z5768,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R Z7060 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1115 22),(R Z4949 u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2047,(R Z6280 u16 16),Z2047,Z2047⟩,⟨Z2834,(R (R Z7422 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z282 78),Z4232,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1397,Z5270,Z1397,Z1397⟩,⟨(R u43 Z2224 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3061,Z7592,Z3061,Z3061⟩⟩,⟨⟨(R u107 Z551 107),Z4618,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1626,(R Z5407 u84 84),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3395,Z7818,Z3395,Z3395⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4796 u72 72) u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1870,Z5790,Z1870,Z1870⟩,⟨Z2628,(R (R Z7166 u64 64) u128 128),Z2628,Z2628⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4012 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1193 87),Z5017,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2063,(R (R Z6348 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2876,(R Z7453 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R Z348 u72 72),(R Z4292 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1432,Z5293,Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3104 u128 128),Z7639,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z602,Z4676,Z602,Z602⟩,⟨(R Z1676 u128 128),Z5679,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2496 49),(R Z6962 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3463⟩,⟨⟨Z936,(R Z4865 u72 72),Z936,Z936⟩,⟨(R u45 Z1898 45),Z5817,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2675,(R Z7310 u16 16),Z2675,Z2675⟩,Z3760⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,⟨(R u87 Z1236 87),Z5037,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2092,(R Z6460 u94 94),Z2092,Z2092⟩,⟨(R Z2970 u26 26),(R (R Z7488 u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1471 29),(R Z5357 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2273 107),Z6824,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3211,(R (R (R Z7704 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4728,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1756,Z5702,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7002 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩,⟨⟨Z999,(R Z4884 u72 72),Z999,Z999⟩,⟨Z1962,Z5843,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1103 22),Z4932,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2008,Z6056,Z2008,Z2008⟩,⟨(R u87 Z2817 87),Z7405,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z227 65),Z4112,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5205 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2204 u110 110),(R (R Z6700 u64 64) u128 128),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3028 107),(R (R Z7563 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u90 Z505 90),Z4580,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u87 Z1603 87),(R Z5390 u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2323 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z767,(R Z4779 u72 72),Z767,Z767⟩,⟨(R u107 Z1828 107),Z5773,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),Z7078,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3910 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1178 87),Z4994,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2051,Z6302,Z2051,Z2051⟩,⟨Z2846,Z7426,Z2846,Z2846⟩⟩,⟨⟨Z302,Z4242,Z302,Z302⟩,⟨Z1410,Z5274,Z1410,Z1410⟩,⟨(R u107 Z2228 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3075 u64 64),(R Z7600 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4628,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5414 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6936,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3412,(R (R Z7839 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z828 u72 72),(R Z4841 u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1880,Z5795,Z1880,Z1880⟩,⟨Z2645,(R Z7259 u94 94),Z2645,Z2645⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1200 87),Z5022,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2067,Z6404,Z2067,Z2067⟩,⟨Z2885,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z360,(R Z4300 u84 84),Z360,Z360⟩,⟨(R u90 Z1442 90),Z5298,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2245 43),Z6801,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7655 u94 94),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z612,Z4690,Z612,Z612⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5686,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨(R u87 Z980 87),(R Z4870 u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1918 109),Z5823,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2679 u84 84),(R (R Z7323 u16 16) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3764⟩⟩,⟨⟨⟨Z163,Z4076,Z163,Z163⟩,⟨(R u90 Z1283 90),Z5042,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2099 u72 72),(R (R Z6566 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u90 Z2976 90),Z7496,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z455,Z4512,Z455,Z455⟩,⟨(R u29 Z1479 29),(R Z5362 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u107 Z2277 107),Z6843,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3236 u64 64),(R Z7735 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4741 u72 72),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1778,Z5754,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z7007 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3595⟩,⟨⟨Z1003,(R Z4889 u72 72),Z1003,Z1003⟩,⟨Z1967,Z5851,Z1967,Z1967⟩,⟨Z2737,(R (R Z7366 u16 16) u94 94),Z2737,Z2737⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1107 22),(R Z4940 u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2021,Z6120,Z2021,Z2021⟩,⟨Z2821,(R (R Z7410 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z237 65),Z4206,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1365,Z5251,Z1365,Z1365⟩,⟨(R u43 Z2213 43),Z6719,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R (R Z7577 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4596,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1607 87),(R Z5396 u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2327 109),Z6895,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3353,(R (R (R Z7790 u64 64) u94 94) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z775,(R (R Z4787 u72 72) u84 84),Z775,Z775⟩,⟨Z1849,Z5778,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z7103,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1182 87),Z4998,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2055,(R Z6314 u94 94),Z2055,Z2055⟩,⟨(R Z2864 u64 64),(R Z7435 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z318,(R Z4268 u84 84),Z318,Z318⟩,⟨Z1418,Z5282,Z1418,Z1418⟩,⟨(R u107 Z2233 107),Z6779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3082,(R (R Z7611 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R Z586 u16 16),Z4648,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1656,Z5665,Z1656,Z1656⟩,⟨(R (R Z2458 u16 16) u64 64),Z6942,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3420,(R (R Z7848 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4845 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,Z5802,Z1884,Z1884⟩,⟨Z2650,(R Z7296 u16 16),Z2650,Z2650⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4034 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1214 22),Z5026,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2077,Z6426,Z2077,Z2077⟩,⟨(R Z2891 u128 128),(R (R Z7473 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z369,Z4474,Z369,Z369⟩,⟨Z1449,Z5306,Z1449,Z1449⟩,⟨(R u43 Z2249 43),Z6808,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),Z7660,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z616,Z4700,Z616,Z616⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5690,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨Z991,(R Z4875 u72 72),Z991,Z991⟩,⟨Z1939,Z5828,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z7328 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4084,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1336 90),Z5047,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6580 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 Z2984 126),(R Z7503 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4560,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u29 (R u22 Z1521 22) 29),(R Z5376 u84 84),(R u29 (R u22 Z1521 22) 29),(R u29 (R u22 Z1521 22) 29)⟩,⟨(R u45 Z2300 45),(R Z6851 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3261 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4745 u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1782,Z5758,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩,⟨⟨Z1007,(R Z4894 u72 72),Z1007,Z1007⟩,⟨Z1979,Z5857,Z1979,Z1979⟩,⟨(R u126 Z2768 126),(R Z7380 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1111 22),(R Z4945 u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2038,(R Z6236 u16 16),Z2038,Z2038⟩,⟨(R u87 Z2828 87),(R Z7414 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z260,Z4220,Z260,Z260⟩,⟨Z1385,Z5255,Z1385,Z1385⟩,⟨(R u43 Z2219 43),Z6733,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3045 107),(R (R Z7587 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4603,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1617,(R Z5400 u84 84),Z1617,Z1617⟩,⟨(R u45 Z2334 45),(R Z6919 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,(R (R Z7802 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4792 u72 72) u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1858,Z5783,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3988 u72 72) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1187 87),Z5013,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2059,Z6328,Z2059,Z2059⟩,⟨Z2869,Z7447,Z2869,Z2869⟩⟩,⟨⟨(R u87 Z342 87),(R Z4284 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1422,Z5288,Z1422,Z1422⟩,⟨(R u107 Z2237 107),(R Z6784 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3100 u128 128),Z7623,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4660,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1672 u94 94),Z5669,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4861 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z5810,Z1888,Z1888⟩,⟨Z2665,(R Z7302 u16 16),Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨Z141,(R Z4046 u72 72),Z141,Z141⟩,⟨Z1218,Z5031,Z1218,Z1218⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z2942,Z7480,Z2942,Z2942⟩⟩,⟨⟨(R Z377 u16 16),Z4488,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1458,(R Z5353 u84 84),Z1458,Z1458⟩,⟨(R u107 Z2269 107),Z6815,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R Z7666 u64 64) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4720,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1748,Z5697,Z1748,Z1748⟩,⟨(R u113 Z2518 113),Z6993,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩,⟨⟨Z995,(R Z4879 u72 72),Z995,Z995⟩,⟨Z1955,Z5836,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z7345 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4096,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1343 90),Z5053,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z7527,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4568,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u29 Z1576 29),(R Z5381 u84 84),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2308 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3319,(R (R Z7765 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z724,(R Z4750 u72 72),Z724,Z724⟩,⟨(R u43 Z1793 43),Z5763,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2552 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z4900 u72 72),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1988,Z5865,Z1988,Z1988⟩,⟨(R Z2783 u86 86),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1100 22),Z4928,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1995 u110 110),(R (R Z6028 u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2804,Z7399,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5201 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2201,Z6658,Z2201,Z2201⟩,⟨(R u43 Z3011 43),Z7552,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4575,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u29 Z1585 29),(R Z5386 u84 84),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2319 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,(R (R (R Z7775 u64 64) u94 94) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z750,(R Z4776 u72 72),Z750,Z750⟩,⟨(R u107 Z1818 107),Z5769,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z7063 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1175 87),(R Z4951 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2048,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2048,Z2048⟩,⟨Z2840,Z7423,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z291 78),Z4234,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1407,Z5271,Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z6755 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,Z7593,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z554 107),Z4620,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1636,(R Z5408 u84 84),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6933,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3397,(R (R Z7822 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4798 u72 72) u84 84),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1873,Z5791,Z1873,Z1873⟩,⟨Z2636,(R Z7175 u16 16),Z2636,Z2636⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1194 87),Z5018,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2064,Z6352,Z2064,Z2064⟩,⟨Z2878,(R Z7455 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z354,(R Z4294 u84 84),Z354,Z354⟩,⟨Z1433,Z5294,Z1433,Z1433⟩,⟨Z2242,Z6793,Z2242,Z2242⟩,⟨Z3105,Z7647,Z3105,Z3105⟩⟩,⟨⟨Z608,Z4680,Z608,Z608⟩,⟨(R (R Z1677 u94 94) u128 128),Z5681,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2505 49),Z6965,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨(R Z959 u23 23),(R Z4867 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1899 45),Z5818,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2676 u84 84),(R Z7315 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3761⟩⟩,⟨⟨⟨Z159,(R Z4058 u84 84),Z159,Z159⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z5038,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2096,Z6470,Z2096,Z2096⟩,⟨(R (R Z2971 u26 26) u62 62),Z7489,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z429,Z4498,Z429,Z429⟩,⟨(R u29 Z1472 29),(R Z5358 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u107 Z2274 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3232 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4734 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,Z5704,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z7003 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3582⟩,⟨⟨Z1000,(R Z4885 u72 72),Z1000,Z1000⟩,⟨Z1964,Z5846,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1104 22),Z4933,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2017,(R Z6068 u94 94),Z2017,Z2017⟩,⟨Z2818,Z7406,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5207 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2206 u110 110),(R (R Z6706 u64 64) u128 128),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3031 107),Z7567,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z512,Z4586,Z512,Z512⟩,⟨Z1604,(R Z5391 u84 84),Z1604,Z1604⟩,⟨(R u109 Z2324 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z7785 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z772,(R Z4780 u72 72),Z772,Z772⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1179 87),Z4995,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2052,Z6304,Z2052,Z2052⟩,⟨Z2847,Z7429,Z2847,Z2847⟩⟩,⟨⟨Z305,Z4244,Z305,Z305⟩,⟨Z1411,Z5276,Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R Z6773 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3076,(R Z7601 u94 94),Z3076,Z3076⟩⟩,⟨⟨Z559,Z4632,Z559,Z559⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5416 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,(R Z6937 u94 94),Z2435,Z2435⟩,⟨Z3413,(R (R Z7841 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4842 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1881,Z5796,Z1881,Z1881⟩,⟨Z2646,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2646,Z2646⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z5023,Z1201,Z1201⟩,⟨Z2068,Z6412,Z2068,Z2068⟩,⟨(R Z2887 u128 128),Z7463,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z363,(R Z4302 u84 84),Z363,Z363⟩,⟨(R u90 Z1443 90),Z5299,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2246 43),Z6802,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7656 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z613,Z4692,Z613,Z613⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5687,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6973 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨Z982,(R Z4871 u72 72),Z982,Z982⟩,⟨(R u109 Z1925 109),Z5824,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2680 u84 84),(R Z7324 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3765⟩⟩,⟨⟨⟨Z164,Z4081,Z164,Z164⟩,⟨(R u90 Z1284 90),Z5043,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2100 u72 72),(R (R Z6568 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u126 Z2978 126),Z7497,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨(R u29 Z1483 29),(R Z5373 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u107 Z2278 107),Z6844,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3237,(R Z7736 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z702 78),(R Z4742 u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1779,Z5755,Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩,⟨⟨Z1004,(R Z4890 u72 72),Z1004,Z1004⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨(R u22 Z2750 22),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1108 22),(R Z4942 u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2022,(R (R Z6166 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u87 Z2822 87),Z7411,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4208,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z5252,Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z6725,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z7579 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4598,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1608,(R Z5397 u84 84),Z1608,Z1608⟩,⟨(R (R u109 Z2328 109) u110 110),Z6897,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3357,(R (R (R Z7793 u64 64) u94 94) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z776,(R (R Z4789 u72 72) u84 84),Z776,Z776⟩,⟨Z1850,Z5779,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7129,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1183 87),Z4999,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2056,(R Z6316 u94 94),Z2056,Z2056⟩,⟨(R Z2865 u64 64),Z7439,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4274 u84 84),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1419,Z5284,Z1419,Z1419⟩,⟨(R u107 Z2234 107),Z6780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3087,Z7612,Z3087,Z3087⟩⟩,⟨⟨(R Z587 u16 16),Z4650,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1657,Z5666,Z1657,Z1657⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6945 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4848 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,Z5803,Z1885,Z1885⟩,⟨Z2651,(R Z7297 u16 16),Z2651,Z2651⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4036 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1215 22),Z5028,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2078,Z6428,Z2078,Z2078⟩,⟨(R u49 Z2902 49),Z7474,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z372,Z4476,Z372,Z372⟩,⟨(R u90 Z1451 90),Z5307,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2250 43),(R Z6809 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3145 109),Z7661,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z617,Z4708,Z617,Z617⟩,⟨Z1731,Z5692,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z6983 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩,⟨⟨Z992,(R Z4876 u72 72),Z992,Z992⟩,⟨Z1943,Z5829,Z1943,Z1943⟩,⟨Z2705,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2705,Z2705⟩,Z3793⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4086,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1337 90),Z5048,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7507,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4562,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1572,(R Z5377 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R Z6852 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3262 u128 128),Z7748,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4746 u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1784,Z5760,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩,⟨⟨Z1008,(R Z4895 u72 72),Z1008,Z1008⟩,⟨Z1981,Z5859,Z1981,Z1981⟩,⟨(R u126 Z2771 126),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1112 22),(R Z4946 u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2043,(R Z6244 u16 16),Z2043,Z2043⟩,⟨Z2830,Z7417,Z2830,Z2830⟩⟩,⟨⟨(R u22 Z263 22),Z4224,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1392,Z5257,Z1392,Z1392⟩,⟨(R u43 Z2221 43),Z6734,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3047,(R Z7588 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),Z4604,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1618 87),(R Z5402 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6923 u16 16) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3375,Z7804,Z3375,Z3375⟩⟩,⟨⟨Z809,(R (R Z4793 u72 72) u84 84),Z809,Z809⟩,⟨Z1859,Z5785,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z7158,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1188 87),Z5014,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,Z6334,Z2060,Z2060⟩,⟨Z2870,Z7448,Z2870,Z2870⟩⟩,⟨⟨(R u87 Z343 87),(R Z4286 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1423,Z5289,Z1423,Z1423⟩,⟨(R u107 Z2238 107),Z6788,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3101 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4664,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5671,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2483 u110 110),Z6959,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3439⟩,⟨⟨Z883,(R Z4862 u72 72),Z883,Z883⟩,⟨Z1889,Z5811,Z1889,Z1889⟩,⟨Z2666,(R Z7303 u16 16),Z2666,Z2666⟩,Z3756⟩⟩,⟨⟨⟨Z148,(R Z4047 u72 72),Z148,Z148⟩,⟨Z1219,Z5032,Z1219,Z1219⟩,⟨Z2086,(R (R Z6446 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2946,(R (R Z7482 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z378 u16 16),Z4490,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1464 u84 84),(R Z5354 u84 84),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2270 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R Z7677 u64 64) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4725,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1749,Z5698,Z1749,Z1749⟩,⟨(R u113 Z2520 113),Z6996,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3553⟩,⟨⟨Z996,(R Z4880 u72 72),Z996,Z996⟩,⟨Z1956,Z5839,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z7348 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z4100,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1347 90),Z5055,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,(R (R (R Z6599 u64 64) u94 94) u128 128),Z2175,Z2175⟩,⟨(R u90 Z2992 90),(R (R Z7530 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z492 78),Z4570,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1578,(R Z5382 u84 84),Z1578,Z1578⟩,⟨(R u45 Z2309 45),Z6863,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3321,(R (R Z7768 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4768 u72 72) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1801 43),Z5764,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩,⟨⟨(R u22 Z1096 22),(R Z4902 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1990 u110 110),Z5867,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2787,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2787,Z2787⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30036 ok30036)
