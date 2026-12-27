import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 86869741076510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 7231862342004387381256) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 8560054952304818077732) (lf 8657838161) (lf 8657838161))) (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15906218155) (lf 12214829110) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443753096) (lf 9445831918823750402056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 8560136018197622521894) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973581) (lf 13691543628) (lf 1140973581) (lf 1140973581)) (node (lf 8929061901273685835922) (lf 950352988990685192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 1071960072789655564) (lf 114912858317001) (lf 114912858317001)) (node (lf 1908945) (lf 9002893911361545863218) (lf 1908945) (lf 1908945))) (node (node (lf 972878684850667656) (lf 7822320286348798918672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416630936) (lf 1044951123972915250) (lf 12416630936) (lf 12416630936)) (node (lf 2023575) (lf 8560226076996030562318) (lf 2023575) (lf 2023575)) (node (lf 114852675792889672121417788) (lf 9445831948510564352062) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 7822320299542938452008) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840311429) (lf 6789167505832317108232) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 8707691955289546227748) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770711055) (lf 139650460008506) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 1098959680723648524) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 9445831935316424818726) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812127763) (lf 927851487487967304) (lf 1812127763) (lf 1812127763)) (node (lf 7852204053) (lf 116011630624780) (lf 7852204053) (lf 7852204053)) (node (lf 15101206729) (lf 1153049056546455564) (lf 15101206729) (lf 15101206729)) (node (lf 8389599349) (lf 9445579743632896262200) (lf 8389599349) (lf 8389599349))) (node (node (lf 14765211796) (lf 711652312061558808) (lf 14765211796) (lf 14765211796)) (node (lf 103916399583387) (lf 1062965523153518652) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272265) (lf 8560027921910960783380) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099197104318) (lf 8781713156148537688168) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 11543707692) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453701) (lf 8707691939896383438856) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 8560172045895129923620) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 13691224140) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 846767993437601804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906676909) (lf 9445579735936314867754) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235077) (lf 86871082516496) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 1153044110086504468) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974708232082422267924) (lf 8781388847497343172622) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783927) (lf 9445804923614265196600) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860077) (lf 1153051261139943532) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827019) (lf 7231952420594004721684) (lf 1827019) (lf 1827019)) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3359063) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 7600977388355065577518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 8560172030501967134728) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 6789167522324991524902) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431687) (lf 11274838056) (lf 113809185431687) (lf 113809185431687)) (node (lf 1384593) (lf 17046683772) (lf 1384593) (lf 1384593)) (node (lf 8781650092016033906830) (lf 1098976173398310924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 9445831937515448074282) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 783705508053106704) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 950367284655325222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679959) (lf 6936804512115580141582) (lf 679959) (lf 679959)) (node (lf 8389615731) (lf 8707908141265799938108) (lf 8389615731) (lf 8389615731))) (node (node (lf 1026915284316102818) (lf 94568603549726) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105015911309487) (lf 7674485120582419595272) (lf 105015911309487) (lf 105015911309487)) (node (lf 8389369933) (lf 9445795896623801139220) (lf 8389369933) (lf 8389369933)) (lf 3375385)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 8781388844198808289288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 9445498667844487168036) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (node (lf 12684992677) (lf 918834387595395126) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 828740400519954444) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 9445579733737291612198) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435957263) (lf 14228676692) (lf 5435957263) (lf 5435957263)) (node (lf 7852204083) (lf 1004417075240370184) (lf 7852204083) (lf 7852204083)) (node (lf 123709085573321) (lf 1098982770468175884) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 9003056040948131495986) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302683) (lf 918813496874467344) (lf 1302683) (lf 1302683)) (node (lf 34638710399027) (lf 1153037515030003762) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 9445669792535699652622) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634747998) (lf 9003074065242245660740) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 918826691282436136) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670170696942895236) (lf 8560054936911655288840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 7010609514903689986084) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 9371954898024021098554) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827885064449117683724) (lf 801730896981164044) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 9445534699940041080874) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 1008918479804039244) (lf 12013723795) (lf 12013723795)) (node (lf 7852040213) (lf 129757338238988) (lf 7852040213) (lf 7852040213)) (node (lf 8265082710607389065360) (lf 1153052355081388044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443654372) (lf 9002893914660080746552) (lf 16443654372) (lf 16443654372))) (node (node (lf 14765490324) (lf 94568200896536) (lf 14765490324) (lf 14765490324)) (node (lf 138001528610987) (lf 1153037515701092412) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 6936723450620822208532) (lf 761931) (lf 761931)) (node (lf 70927023841401) (lf 9445831971600308535400) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622626) (lf 8265060173910305767468) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259986953) (lf 7231970428395444469768) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 8781587017975575740452) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 13825409102) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 801734195516096524) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 8560172049193664806954) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691192343) (lf 92368640737296) (lf 3691192343) (lf 3691192343)) (node (lf 135802505339063) (lf 950360687451242532) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 8560036925811680657422) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926621122665) (lf 9445588753031174275132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6509764625) (lf 139648178307096) (lf 6509764625) (lf 6509764625)) (node (lf 1564735) (lf 738665108095467528) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 9445561709443177447444) (lf 2056403) (lf 2056403)) (lf 3211529))) (node (node (node (lf 22541129293831) (lf 3391835) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538124898341) (lf 927837189072076846) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 8560226073697495678984) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 6936777503711955402790) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 837765192699297838) (lf 113810124955787) (lf 113810124955787)) (node (lf 3691405331) (lf 918844283468480584) (lf 3691405331) (lf 3691405331)) (node (lf 44535523155985) (lf 882806686598234124) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958125) (lf 7674674294856513683506) (lf 1958125) (lf 1958125))) (node (node (lf 3825410057) (lf 7600878292670588829712) (lf 3825410057) (lf 3825410057)) (node (lf 3825655849) (lf 950367284923760682) (lf 3825655849) (lf 3825655849)) (node (lf 1777875) (lf 9445561706144642564110) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 8781713131959281877052) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368103) (lf 102265185058846) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 6051198663690790535176) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832804045) (lf 6936723459416915230756) (lf 14832804045) (lf 14832804045)) (lf 3293467)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 113260972589096) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 6789149491433807593480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 8707664933691781955620) (lf 876647) (lf 876647))) (node (node (lf 110511187370117) (lf 3342701) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763674276) (lf 100063880609846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 1044913185854963724) (lf 15772246155) (lf 15772246155)) (node (lf 1049465172316979368) (lf 9002947947960004640806) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957257) (lf 1335416) (lf 5435957257) (lf 5435957257)) (node (lf 3422855189) (lf 116009482878988) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573265) (lf 1044949469739221004) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 9003083062545895768114) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 954842293893496848) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 1044951124375568440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967257) (lf 9445777878926756741134) (lf 8120967257) (lf 8120967257)) (node (lf 115457101795695841518534718) (lf 9445831951809099235396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 95669054717996) (lf 101716168319113) (lf 101716168319113)) (node (lf 6912860231) (lf 6936777487219280986120) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 8707709969688055742500) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 882795691481792524) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 8707691958588081111082) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5704425491) (lf 123158389522528) (lf 5704425491) (lf 5704425491)) (node (lf 31339772796967) (lf 950352989393338382) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 6125057700878335901710) (lf 1728707) (lf 1728707)) (node (lf 16443539668) (lf 9445669815625443835960) (lf 16443539668) (lf 16443539668))) (node (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 1044951125180874820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007691) (lf 6789203541226405904404) (lf 1007691) (lf 1007691)) (lf 17249067233))) (node (node (node (lf 2617368583) (lf 3293521) (lf 2617368583) (lf 2617368583)) (node (lf 102816082665643) (lf 109962840309806) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 8781496930589865377800) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 8781695104366632828964) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789811215) (lf 13087408144) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745468561) (lf 14228062292) (lf 11745468561) (lf 11745468561)) (node (lf 100949364644900102929432590) (lf 936842186350477324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538449985582) (lf 8707800044979138199594) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268893319) (lf 7822176171160722800656) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841239) (lf 1062965521542905892) (lf 105015642841239) (lf 105015642841239)) (node (lf 8117540287063797563540) (lf 6936741461720796839950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955258445950943320) (lf 8781532987974186729532) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1351843) (lf 954846691940007960) (lf 1351843) (lf 1351843)) (node (lf 34638576082975) (lf 882780298318807048) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 9445579723841686962196) (lf 2056347) (lf 2056347)) (lf 3178765))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723179) (lf 8264979114614571089974) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 9445669789237164769288) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 6936804525309719674918) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 102816619585683) (lf 927853681746493516) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 1071957873766367244) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 9445561725935851864114) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715094446217) (lf 112159850332176) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136281) (lf 1071972721200316458) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 8560136005003482988558) (lf 1777815) (lf 1777815)) (node (lf 1144052310303654074) (lf 9445831947411052724284) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 88859811084653856798556166) (lf 116558836432926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833759) (lf 7674512142180183867400) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 8781397866791225835556) (lf 778319) (lf 778319)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 11275305000) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 8707610875103090622472) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 7010591500505180471332) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810471) (lf 116560715481146) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 1152999578522468364) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 9003056034351061729318) (lf 7449960491) (lf 7449960491))) (node (node (lf 14026940553) (lf 17046986878) (lf 14026940553) (lf 14026940553)) (node (lf 4094107669) (lf 116010422517772) (lf 4094107669) (lf 4094107669)) (node (lf 114912724066449) (lf 1153035862406725644) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 8560136028093227171896) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 6198817661073102192664) (lf 12550627467) (lf 12550627467)) (node (lf 138001528627387) (lf 1153022668267216952) (lf 138001528627387) (lf 138001528627387)) (node (lf 8120901657) (lf 6567779561946705330196) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824383) (lf 9445795929609149972560) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 15637881001) (lf 112161729380396) (lf 15637881001) (lf 15637881001)) (node (lf 15503843527) (lf 9445534681248343408648) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 8707718976887310499876) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 12819226767) (lf 113263388508236) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132676) (lf 1071946878649925644) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 7674692304856976687146) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235091) (lf 6715299469142098378768) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 950360686377500692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 7010501416418004992014) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 8781713129760258621496) (lf 8523800631) (lf 8523800631))) (node (node (lf 999886538786652302) (lf 102264782405656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227823600260169882) (lf 1062965524495695952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 9002812830075578630164) (lf 1810643) (lf 1810643)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 123156980039726) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135164195684672269221896) (lf 7674701293364533772296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 9003074047650059616292) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370723237347941498886) (lf 10940039198) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1433745) (lf 15033401440) (lf 1433745) (lf 1433745)) (node (lf 8781650092566125297862) (lf 1098971775351734284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 9445777894319919530026) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546503) (lf 7527046280379342618640) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 1153037514090479652) (lf 105015642742935) (lf 105015642742935)) (node (lf 778329) (lf 9445498655749859262478) (lf 778329) (lf 778329)) (node (lf 113643749955258445145505848) (lf 8707800054874742849596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351717) (lf 1143997876692516888) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 1152996279987568648) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 9445669795834234535956) (lf 6510321741) (lf 6510321741)) (lf 3326221))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 113261912113206) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 9445777875628221857800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 9445561719338782097446) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174406) (lf 1008913531397734458) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 837769598262853778) (lf 1008922873085821012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12396576851988690042896) (lf 882808885621522444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105581) (lf 9445579740334361378866) (lf 2105581) (lf 2105581))) (node (node (lf 828746454143238280) (lf 9664659472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279021593) (lf 950360688390766642) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827015) (lf 7674701296663068655630) (lf 1827015) (lf 1827015)) (node (lf 68727329366077) (lf 9002947961154144174142) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100616656707719) (lf 139648580960286) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019321196298398) (lf 6272631650169745866760) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1827023) (lf 6789167521225479897124) (lf 1827023) (lf 1827023)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 94569274638376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 7674584199774221926408) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537232) (lf 8707628904894762926116) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 84122371432583) (lf 3228009) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460059301) (lf 139650191573046) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 738668406630367244) (lf 1663051) (lf 1663051)) (node (lf 13282196222757367775272) (lf 8707709970787567370278) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 44531361898509) (lf 13691805772) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094107699) (lf 950357387037261832) (lf 4094107699) (lf 4094107699)) (node (lf 123709085573325) (lf 1098981670956531724) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105553) (lf 9445615769131380408370) (lf 2105553) (lf 2105553))) (node (node (lf 972878684850651272) (lf 900799098364952592) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717040758936) (lf 1062965522482430002) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798002143725928598) (lf 8707800029585975410702) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 114852675792886373586534460) (lf 9002947964452679057476) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335443) (lf 3244351) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 8265042157312772997160) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172896167502018) (lf 6936741458422261956616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 8781478931584518651940) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3375481) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61027123585063) (lf 900822188377571386) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 1153002877057400844) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 6789203553321033809962) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 4093943829) (lf 116012436029452) (lf 4093943829) (lf 4093943829)) (node (lf 123709085524113) (lf 1071986461069115404) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131093) (lf 9002866893062316474424) (lf 8121131093) (lf 8121131093))) (node (node (lf 120958896783508) (lf 92369177608216) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001394393259) (lf 1062972120223285308) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272217) (lf 9002749779680795328532) (lf 15101272217) (lf 15101272217)) (node (lf 9445881518900173848766) (lf 9003074085033454960744) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 25841543503883) (lf 11543740460) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259987013) (lf 9002839845076273135624) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 9445615761434799013924) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 139651667968076) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298815684) (lf 936839987327189004) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906480301) (lf 8707718980185845383210) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 711647914015047696) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669491) (lf 950352990869733412) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 9002749776382260445198) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 9445831945212029468728) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080579601) (lf 123155503644696) (lf 2080579601) (lf 2080579601)) (node (lf 8389107757) (lf 1153051261945249900) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 7674674278363839266836) (lf 2056415) (lf 2056415)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 918829989817319470) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 8707745983091911983112) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 6936741474914936373286) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 13087604776) (lf 96217938927759) (lf 96217938927759)) (node (lf 95669055717520) (lf 7600977402648716738632) (lf 95669055717520) (lf 95669055717520)) (node (lf 1712209) (lf 1153019369732063244) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 6936804531906789441586) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1677893641) (lf 783705508321542160) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 950357389318963242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 7674674275065304383502) (lf 974919) (lf 974919)) (node (lf 8389615675) (lf 8781695117560772362300) (lf 8389615675) (lf 8389615675))) (node (node (lf 8412490009117514285188) (lf 95668115193886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911309471) (lf 8559928836122088685576) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 9445831925420820168724) (lf 15101305045) (lf 15101305045)) (lf 3408153)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 7600878305864728363048) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734143692805) (lf 9002749773083725561864) (lf 46734143692805) (lf 46734143692805)) (node (lf 1153045214564942032) (lf 6789203550022498926628) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261111943) (lf 3195245) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218149) (lf 918834387863830582) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 846754799297871884) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 8560145025396877279270) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140957193) (lf 15033172003) (lf 1140957193) (lf 1140957193)) (node (lf 4094058533) (lf 1153037512211431432) (lf 4094058533) (lf 4094058533)) (node (lf 14027448521) (lf 1153025966801928204) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395719213236274) (lf 9445777898717966041138) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269907) (lf 8265069165716397735952) (lf 1269907) (lf 1269907)) (node (lf 34638710399019) (lf 1153044112099770418) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 8707908115977032499214) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 9445795923012080205892) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 9371873823335123632168) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 8707628889501600137224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 7231970443788607258660) (lf 1925283) (lf 1925283))) (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 11745452199) (lf 112163608428616) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947084) (lf 828752495148040204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 6936804527508742930474) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013756563) (lf 1144026468625399884) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950965997588) (lf 134154579509260) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 696403) (lf 1153055653616320524) (lf 696403) (lf 696403)) (node (lf 16443654356) (lf 9445615772429915291704) (lf 16443654356) (lf 16443654356))) (node (node (lf 1302559) (lf 95667712540696) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 1153024867290570812) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 8560036929110215540756) (lf 1007709) (lf 1007709)) (node (lf 70927023841377) (lf 9445804952201567518828) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 918828890037256236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 7674692286165279014920) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 9002947946860493013028) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458746023) (lf 13825441870) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 828755793682972684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538450182222) (lf 9002893906963499352106) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3691241495) (lf 7379454313390888255504) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 1004403882979688484) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 9002758783581515202574) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621122617) (lf 7674728343549600366652) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 303139) (lf 7527172385566955733016) (lf 303139) (lf 303139)) (node (lf 34638576148527) (lf 801715503818178568) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 8560136008302017871892) (lf 1728667) (lf 1728667)) (lf 3227913))) (node (node (node (lf 40133315338247) (lf 3318163) (lf 40133315338247) (lf 40133315338247)) (node (lf 24741897609229) (lf 1008901982096457774) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 8707800026287440527368) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8560090982201348735014) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717969971) (lf 8265069196502723313736) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412361) (lf 936849882931986444) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248936169) (lf 8560118010396182773810) (lf 17248936169) (lf 17248936169))) (node (node (lf 84628054252196339615170568) (lf 819734305340571664) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655833) (lf 950373881993625642) (lf 3825655833) (lf 3825655833)) (node (lf 1827033) (lf 7010609502809062080526) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 9003074060844199149628) (lf 17114816699) (lf 17114816699))) (node (node (lf 30239724216359) (lf 109961766567966) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866527) (lf 6124985639985762959368) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810645) (lf 7674593222366639472676) (lf 1810645) (lf 1810645)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 6936723444023752441864) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 9002812838871671652388) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 1062927584632881164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 9445669805729839185958) (lf 1925227) (lf 1925227))) (node (node (lf 9731956873) (lf 1597560) (lf 9731956873) (lf 9731956873)) (node (lf 7852154917) (lf 122606552645644) (lf 7852154917) (lf 7852154917)) (node (lf 14027448465) (lf 1062963868517138444) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 9445831941913494585394) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 79173159682064) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 1062965522885083192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288921) (lf 9445795893325266255886) (lf 6510288921) (lf 6510288921)) (node (lf 141304358985919) (lf 8707908152260916215888) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 100067101294636) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 7674647250169005228040) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 8781496945983028166692) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 12819226791) (lf 13422755912) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301381) (lf 936838887815544844) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 9002839863767970807850) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704458261) (lf 123158389555296) (lf 5704458261) (lf 5704458261)) (node (lf 34638441930791) (lf 1152999578523033614) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 6272631653468280750094) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543))) (node (node (lf 87421577519247) (lf 7379517368183718068248) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 1062965523690389572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 6936777493816350752788) (lf 1007643) (lf 1007643)) (lf 17249059040))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 112161863598126) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 9002857859474782650376) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 9003056033251550101540) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863553039) (lf 10939990040) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433773) (lf 14228095060) (lf 1433773) (lf 1433773)) (node (lf 131405666967695) (lf 1044928579017981964) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538181550126) (lf 9445669807928862441514) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12282175639) (lf 8264898028930557345808) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322675) (lf 1062972118612672548) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 7674611224670521081870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950943288) (lf 9002893916859104002108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1368227) (lf 954846692208443416) (lf 1368227) (lf 1368227)) (node (lf 69823216705583) (lf 936823494652559368) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 9445588731040941719572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964941) (lf 837769594571014198) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 8560118003799113007142) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600770206283894702214) (lf 13087719478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 1144026463994871884) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535388905489) (lf 1098979471933243404) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105583) (lf 8560136024794692288562) (lf 2105583) (lf 2105583))) (node (node (lf 119307280490633) (lf 113259361976336) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 1098994318964588586) (lf 3825541145) (lf 3825541145)) (node (lf 1728711) (lf 8707709957593427836942) (lf 1728711) (lf 1728711)) (node (lf 70926889558125) (lf 7674728344649111994430) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88859811120682653817520134) (lf 123155906297886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551768223) (lf 9002677715489687502856) (lf 140200551768223) (lf 140200551768223)) (node (lf 1040479) (lf 9002758795676143108132) (lf 1040479) (lf 1040479)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 139649252048936) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 8781397851398063046664) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 7231952429390097743908) (lf 1990885) (lf 1990885))) (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637770743823) (lf 123157785346106) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551710733) (lf 801722100888010764) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 9445777892120896274470) (lf 16846266603) (lf 16846266603))) (node (node (lf 114358941237384) (lf 17047249022) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852236857) (lf 116010825220108) (lf 7852236857) (lf 7852236857)) (node (lf 15101206733) (lf 1062977062656868364) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867123) (lf 8707709980683172020280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12684845205) (lf 6420178589958019465240) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648939) (lf 1153044112502423608) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272277) (lf 6789140490831622602772) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388927) (lf 9003083079038570184784) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 15637749897) (lf 113261241024556) (lf 15637749897) (lf 15637749897)) (node (lf 13893165191) (lf 6936804508817045258248) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 9002866882067200196644) (lf 7047258149) (lf 7047258149))) (node (node (lf 909820593553129611) (lf 3441021) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16040583343) (lf 116561923440716) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769924) (lf 1098968476816801804) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110016824868412175078228012) (lf 8560136020396645777450) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295408787) (lf 83572547584016) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 950367283447365652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 7674584203072756809742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 9003074058645175894072) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459926) (lf 109961363914776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 1153049062116687976) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 9445534687845413175316) (lf 1810635) (lf 1810635)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 3473749) (lf 10134610055) (lf 10134610055)) (node (lf 129205167022219) (lf 11677925422) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135754527527676485877768) (lf 8560145008904202862600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 9445795905419894161444) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 13087522846) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611218065) (lf 139653010145376) (lf 11611218065) (lf 11611218065)) (node (lf 8191291231262545068174) (lf 1153014971685486604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 9003074050948594499626) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 6862972500923845558288) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 1153044111160246308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 6789203537927871021070) (lf 729159) (lf 729159)) (node (lf 113643749955257345633878072) (lf 8781587031169715273788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3020234789) (lf 92369580261406) (lf 3020234789) (lf 3020234789)) (node (lf 69823216672799) (lf 6051171642093026263048) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 9003056024455457079316) (lf 8389402717) (lf 8389402717)) (lf 3211535))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723149) (lf 116560447045686) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560226109437932765320) (lf 9003074032256896827400) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757368004680) (lf 7010609516003201613862) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7600842271574514024582) (lf 102265521143866) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1089973376620322978) (lf 123153624793184) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12396644407632502292496) (lf 936852081955274764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941713) (lf 8707718984583891894322) (lf 1941713) (lf 1941713))) (node (node (lf 972861642219094152) (lf 9664692240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107875993) (lf 1004403883919212594) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826967) (lf 8707718964792682594318) (lf 1826967) (lf 1826967)) (node (lf 114852675792889672658419804) (lf 9445777905315035807806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 127005875314855) (lf 927828392710619166) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019321196232862) (lf 6567779555349635563528) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2089183) (lf 6936741473815424745508) (lf 2089183) (lf 2089183)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 95668786282536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8560027915313891016712) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 8781415881189735350308) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125925) (lf 7527172402059630149686) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 747675606019325964) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757233557544) (lf 8781496947082539794470) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1140973577) (lf 13826023502) (lf 1140973577) (lf 1140973577)) (node (lf 3825623077) (lf 950360685572194312) (lf 3825623077) (lf 3825623077)) (node (lf 14027448525) (lf 1153024867290284044) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362330144976) (lf 9002947954557074407474) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 3959676955) (lf 900799098633388048) (lf 3959676955) (lf 3959676955)) (node (lf 12416516248) (lf 1098994319501459506) (lf 12416516248) (lf 12416516248)) (node (lf 1777753) (lf 8781587005880947834894) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 9445669822222513602628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 8265060171711282511912) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 7231889363602151653384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 9002839860469435924516) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3408249) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 918836586887086138) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 747687700647411724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 8707664936990316838954) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 1144024269602144328) (lf 10403094675) (lf 10403094675)) (node (lf 7852236837) (lf 127557509644300) (lf 7852236837) (lf 7852236837)) (node (lf 14027399313) (lf 1099008059235991564) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 9445588750832151019576) (lf 8389566549) (lf 8389566549))) (node (node (lf 14765490330) (lf 7822176175558769311768) (lf 14765490330) (lf 14765490330)) (node (lf 105015911276715) (lf 1098994320172548156) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 9445471637450629873684) (lf 14564270233) (lf 14564270233)) (node (lf 9408965512754617893054) (lf 9445795942803289505896) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 139649520484396) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 9445561702846107680776) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 8560226089090658467876) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 116562057658446) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1062940778772611084) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 9445588743135569625130) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954846693886673028) (lf 711647914283483152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 950357388916310052) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 9445471634152094990350) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050111280365750) (lf 8560145037491505184828) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6509813785) (lf 10201530392) (lf 6509813785) (lf 6509813785)) (node (lf 12685107373) (lf 1153055659186454644) (lf 12685107373) (lf 12685107373)) (node (lf 1826971) (lf 8707691946493453205524) (lf 1826971) (lf 1826971)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 8265069182209072152622) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614601) (lf 9002893888271801679880) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 9445498668943998795814) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124972175) (lf 11544059948) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 8265060189303468556360) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 846777889042399244) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372022478413690945710) (lf 7010591508201761865778) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3825410069) (lf 100065222246416) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 950360687853895722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 8707691943194918322190) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 9003056046445689634876) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026913085091496068) (lf 783713204634501150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551866551) (lf 8781289765007005958152) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 6272640672762163413028) (lf 15101305037) (lf 15101305037)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 109962437656616) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 9445471630853560107016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564909264) (lf 6936777502612443775012) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906349229) (lf 1008906380142968886) (lf 15906349229) (lf 15906349229)) (node (lf 15772278987) (lf 855761998686830604) (lf 15772278987) (lf 15772278987)) (node (lf 15638241449) (lf 9445615762534310641702) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361882121) (lf 15033720928) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 1153044109281198088) (lf 4094058517) (lf 4094058517)) (node (lf 114912858284177) (lf 1098986069003108364) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 9003074055346641010738) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 927820696129224720) (lf 1269899) (lf 1269899)) (node (lf 33539064487979) (lf 950362887816708152) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 8781695092272004923406) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186097745982) (lf 9003083072441500418116) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 954855488033030184) (lf 11342749833) (lf 11342749833)) (node (lf 1630279) (lf 9002776794681489833992) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 7674692301558441803812) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 12819226795) (lf 113263120072776) (lf 12819226795) (lf 12819226795)) (node (lf 100344827939109294114897932) (lf 846766893925957644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 7231952432688632627242) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 1008922877850550356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 140751649374220) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 6789068429939049660430) (lf 942163) (lf 942163)) (node (lf 134706416615636) (lf 8707800052675719594040) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 4228112411) (lf 7600842268271616311320) (lf 4228112411) (lf 4228112411)) (node (lf 138001260109995) (lf 1153044112770859068) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 6789167512429386874900) (lf 761883) (lf 761883)) (node (lf 70927023808609) (lf 9445831973799331790956) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 90068884532266470469812234) (lf 100067235512366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 8560136001704948105224) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 9445669804630327558180) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 139651802185806) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 846770192460890124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538450182190) (lf 9445615764733333897258) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10268893331) (lf 7527028265980833103888) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 950362886474530852) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 9445480641351349747726) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 8560172059089269456956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 319523) (lf 7822320290746845429784) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 828737101985054728) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 8707709960891962720276) (lf 2056395) (lf 2056395)) (lf 3293449))) (node (node (node (lf 40133315338245) (lf 3375457) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926403964965) (lf 9371954891426951331886) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 8781587002582412951560) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 9002812839971183280166) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 13087653934) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225878437907) (lf 109959485259848) (lf 63225878437907) (lf 63225878437907)) (node (lf 44535523123217) (lf 1044936275599491084) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040927441) (lf 8707691962986127622194) (lf 16040927441) (lf 16040927441))) (node (node (lf 84122774184073) (lf 102264245534736) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639543) (lf 1044951123436044330) (lf 8120639543) (lf 8120639543)) (node (lf 1777863) (lf 7231970431693979353102) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 9445795918614033694780) (lf 16846315707) (lf 16846315707))) (node (node (lf 88858040197222780681601030) (lf 112160789856286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642808479) (lf 6567707497755597504520) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810637) (lf 8560036937906308562980) (lf 1810637) (lf 1810637)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 7674593206973476683784) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 9445534696641506197540) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770743847) (lf 112162668904506) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 1071934784021839884) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8707908129171172032550) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 1335420) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852154901) (lf 116009617113100) (lf 7852154901) (lf 7852154901)) (node (lf 123709085556937) (lf 1071971067906097164) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 7231970454783723536440) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550660251) (lf 1143993478646005776) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559987) (lf 1098994319904112696) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901705) (lf 9445804900524521013262) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953151) (lf 8781695128555888640080) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 102266124582956) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 8560090965708674318344) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 9002857874867945439268) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 13422788680) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 1044925280483049484) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590604) (lf 9445561721537805353002) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5704425477) (lf 5829855753602429288464) (lf 5704425477) (lf 5704425477)) (node (lf 31339772698647) (lf 950350790772703252) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 6789140487533087719438) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 9003056044246666379320) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031887) (lf 7527091320773662916632) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 1098994320709419076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 7674647256766074994708) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 113261375242286) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745161) (lf 9445579717244617195528) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 9445777891021384646692) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 13087473688) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745435793) (lf 139652204838996) (lf 11745435793) (lf 11745435793)) (node (lf 113813078204559) (lf 1062942977795899404) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718443) (lf 8707908131370195288106) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546515) (lf 9371702673355143708688) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 1098994318561935396) (lf 100617327796375) (lf 100617327796375)) (node (lf 9002984002601856041108) (lf 8560054940210190172174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950812216) (lf 9445615774628938547260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1400995) (lf 1008889887468552216) (lf 1400995) (lf 1400995)) (node (lf 69823216705567) (lf 1062924286097981448) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 9445615752638705991700) (lf 1810525) (lf 1810525)) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 109963377180726) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035209) (lf 8781695088973470040072) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 8707691956389057855526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842263877932630150) (lf 12483584058) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 8265096221399022469198) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750395921) (lf 1153022668266995724) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958097) (lf 8707709977384637136946) (lf 1958097) (lf 1958097))) (node (node (lf 119309428007061) (lf 116557896908816) (lf 119309428007061) (lf 119309428007061)) (node (lf 8120639529) (lf 1153037514493132842) (lf 8120639529) (lf 8120639529)) (node (lf 2023635) (lf 8781496933888400261134) (lf 2023635) (lf 2023635)) (node (lf 70926889558077) (lf 8560172060188781084734) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88859811120685952352403462) (lf 10604183582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 860289795624386718) (lf 9445399573259522048008) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 778271) (lf 9445480653445977653284) (lf 778271) (lf 778271)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 7527172394363048755240) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 9002758780282980319240) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 7674674287159932289060) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61027123585067) (lf 12483231802) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162629) (lf 828743699054886924) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 9445795906519405789222) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 918844280247222307) (lf 1204243) (lf 1204243)) (node (lf 3825508373) (lf 116011093688332) (lf 3825508373) (lf 3825508373)) (node (lf 123709085556881) (lf 1071984262045827084) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131123) (lf 8781496956978144444472) (lf 8121131123) (lf 8121131123))) (node (node (lf 14832607381) (lf 86871619387416) (lf 14832607381) (lf 14832607381)) (node (lf 103916399648923) (lf 950367286131720252) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 6936714443421567451156) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106334) (lf 9445804936808404729936) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 116559775957036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486430125394151096454) (lf 7674674271766769500168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 9445588739837034741796) (lf 7852630117) (lf 7852630117))) (node (node (lf 42332338626571) (lf 3506557) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040452239) (lf 123158993305676) (lf 16040452239) (lf 16040452239)) (node (lf 1062963875027697860) (lf 1153011673150554124) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726093) (lf 8707709972986590625834) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268876933) (lf 7822104113566684741648) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 1044951121959649300) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 8560027918612425900046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 9445795916415010439224) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459918) (lf 112160387203096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094124077) (lf 1153049062921994344) (lf 4094124077) (lf 4094124077)) (node (lf 2056413) (lf 6936804515414115024916) (lf 2056413) (lf 2056413)) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 11677958190) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485861384) (lf 9445588724443871952904) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 9445804912619148918820) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431691) (lf 1008913529518686238) (lf 113809185431691) (lf 113809185431691)) (node (lf 1417385) (lf 1015928) (lf 1417385) (lf 1417385)) (node (lf 8781650092566125297806) (lf 828760191729549324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 9445795908718429044778) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159239) (lf 95667175669776) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 950352991003951142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 7010564466812788293646) (lf 974937) (lf 974937)) (node (lf 2056315) (lf 9002947960054632546364) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 7600815249972386922526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216607263) (lf 6124958618387998687240) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 9445777882225291624468) (lf 6241820749) (lf 6241820749)) (lf 3293455))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 123157516910646) (lf 11611234469) (lf 11611234469)) (node (lf 8560262138234951729288) (lf 9445795890026731372552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004648) (lf 7231970444888118886438) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1187857) (lf 13423108168) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 1144037459111116896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12396644407632502259728) (lf 1044938474622779404) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248886993) (lf 9002866889763781591090) (lf 17248886993) (lf 17248886993))) (node (node (lf 972878684850667668) (lf 139647641436176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717040758936) (lf 950362887414054962) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023623) (lf 9445588727742406836238) (lf 2023623) (lf 2023623)) (node (lf 114852675792889672658419772) (lf 9003074061943710777406) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6715398561535624495238) (lf 954849990474891294) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019320927797406) (lf 6789140484234552836104) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826975) (lf 7010528450110397169700) (lf 1826975) (lf 1826975)) (lf 3227943))))) (node (node (node (node (node (lf 155659) (lf 3244331) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 7600842277067709333544) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 8707601867903835865096) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 9002776810074652622884) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92919001325703) (lf 3342697) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884139) (lf 7600977392753112088630) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 765690004797243404) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 9002857875967457067046) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 14228414548) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825623061) (lf 950373879711924232) (lf 3825623061) (lf 3825623061)) (node (lf 114912858316945) (lf 1062953972912341004) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 9445669812326908952626) (lf 1990771) (lf 1990771))) (node (node (lf 10404224882845061103626) (lf 7600977371862391160848) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 1099000916571226162) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 9002947934765865107470) (lf 6510288981) (lf 6510288981)) (node (lf 70927023726655) (lf 9445777908613570691140) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 918826691014000680) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 7674611221371986198536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 9445561718239270469668) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 61027123585039) (lf 954865383906115642) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344237589254090412032012) (lf 765702099425329164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 9002812842170206535722) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 927853686511222860) (lf 12013707411) (lf 12013707411)) (node (lf 7852236821) (lf 129756532932620) (lf 7852236821) (lf 7852236821)) (node (lf 15101206673) (lf 1153051255569743884) (lf 15101206673) (lf 15101206673)) (node (lf 134706416615636) (lf 8707746009480191049784) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 120958896783508) (lf 8264898033328603856920) (lf 120958896783508) (lf 120958896783508)) (node (lf 105015911211163) (lf 1153024867290472508) (lf 105015911211163) (lf 105015911211163)) (node (lf 778333) (lf 6789149498030877360148) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 9445804950002544263272) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 7527172396562072010796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874311) (lf 7010609499510527197192) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 8707800041680603316260) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270329483274) (lf 3441023) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 131403384971407) (lf 123159127523406) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 1153012772662198284) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 7674728333653995716650) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 6420223621556246741008) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091735) (lf 1004400584444756004) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771093) (lf 6936723447322287325198) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926621139049) (lf 8707718990081450033212) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 6509813777) (lf 10201563160) (lf 6509813777) (lf 6509813777)) (node (lf 12685099180) (lf 1153055659991761012) (lf 12685099180) (lf 12685099180)) (node (lf 1728715) (lf 9002839851673342902292) (lf 1728715) (lf 1728715)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 927837188803641390) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9445615746041636225032) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 6789203551122010554406) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 13087637548) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959873587) (lf 918844283200045128) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 855785088431357964) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248936173) (lf 7231952437086679138354) (lf 17248936173) (lf 17248936173))) (node (node (lf 31337759285257) (lf 7379517363785671557136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 950362886877184042) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 9002839848374808018958) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 9445777904215524180028) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026915284114751620) (lf 100066161770526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105015911243935) (lf 9002650693891923230728) (lf 105015911243935) (lf 105015911243935)) (node (lf 1843421) (lf 6789149506826970382372) (lf 1843421) (lf 1843421)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 112161460944936) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 6567788562548890320904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 7674647265562168016932) (lf 843877) (lf 843877))) (node (node (lf 92919001325701) (lf 3309933) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884133) (lf 9371954895824997842998) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 936826793187459084) (lf 13893197963) (lf 13893197963)) (node (lf 15638012073) (lf 8560226090190170095654) (lf 15638012073) (lf 15638012073))) (node (node (lf 5435957261) (lf 15033983072) (lf 5435957261) (lf 5435957261)) (node (lf 7852236851) (lf 116008409006092) (lf 7852236851) (lf 7852236851)) (node (lf 15101206735) (lf 1153029265336860684) (lf 15101206735) (lf 15101206735)) (node (lf 16846332147) (lf 9445795913116475555890) (lf 16846332147) (lf 16846332147))) (node (node (lf 1532059) (lf 927820696397660176) (lf 1532059) (lf 1532059)) (node (lf 34638576115755) (lf 950367285863284792) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 9003056021156922195982) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711701987074490430) (lf 9445804930211334963268) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 92367299215400) (lf 15637749925) (lf 15637749925)) (node (lf 5302198343) (lf 9445498652451324379144) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 8560136017098110894116) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 11745452175) (lf 116561655005256) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 855774093314916364) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 8560118005998136262698) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 1144030866671910996) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 140752454680588) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 9002677718788222386190) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 9002947957855609290808) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 4228112399) (lf 783709906099617816) (lf 4228112399) (lf 4228112399)) (node (lf 7010609527555859234970) (lf 950373883738456132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 679963) (lf 9445498659048394145812) (lf 679963) (lf 679963)) (node (lf 70926889590881) (lf 9445831974898843418734) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 102266258800686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 8707709954294892953608) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 8707908128071660404772) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 9664225296) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745468585) (lf 123159530176596) (lf 11745468585) (lf 11745468585)) (node (lf 100949364644900102929465358) (lf 855777391849848844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503516619794991923246) (lf 8560226092389193351210) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671562903) (lf 7600815242275805528080) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 1004406082002976804) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 6789167509130851991566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926621024313) (lf 8707746011679214305340) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 352291) (lf 8265096191712208519192) (lf 352291) (lf 352291)) (node (lf 69823216705591) (lf 846751500762972168) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 9002857866071852417044) (lf 1663131) (lf 1663131)) (lf 3326217))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 102266795671606) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 9002947931467330224136) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 9445534697741017825318) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198828687) (lf 918841538044854318) (lf 113811198828687) (lf 113811198828687)) (node (lf 92487031319406406267060242) (lf 8265069198701746569292) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750412305) (lf 1062950674377408524) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958121) (lf 9002839868166017318962) (lf 1958121) (lf 1958121))) (node (node (lf 101715094462601) (lf 109960827043856) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136297) (lf 1062965521945559082) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 7674692289463813898254) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 9445804925813288452156) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811120685952419553314) (lf 113260301500446) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551833775) (lf 6936642379230459625480) (lf 140200551833775) (lf 140200551833775)) (node (lf 794719) (lf 8707610890496253411364) (lf 794719) (lf 794719)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 11275272232) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 8560036922513145774088) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 6936804524210208047140) (lf 1892581) (lf 1892581))) (node (node (lf 110512261177481) (lf 3244399) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 113262180548666) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 1098956382188716044) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 8781695105466144456742) (lf 7315742763) (lf 7315742763))) (node (node (lf 14026940559) (lf 1597564) (lf 14026940559) (lf 14026940559)) (node (lf 4094107685) (lf 116009885581324) (lf 4094107685) (lf 4094107685)) (node (lf 14027432137) (lf 1098992666072973324) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 7674692312553558081592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 1143993478646038544) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 1099000916973879352) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 9445831922122285285390) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889919) (lf 9445777915210640457808) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 109962706092076) (lf 12416524425) (lf 12416524425)) (node (lf 13490512007) (lf 9002812823478508863496) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 9445579732637779984420) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 1062939679260966924) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590572) (lf 7010609518202224869418) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268876947) (lf 6198790635077291409424) (lf 10268876947) (lf 10268876947)) (node (lf 34638307680295) (lf 950352989795991572) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 6936714440123032567822) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 9445777902016500924472) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 8264961083723387158552) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224218816401005428890) (lf 1153037516237963332) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827037) (lf 8707664924895688933396) (lf 1827037) (lf 1827037)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 116559910174766) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485877828) (lf 7231979435594699227144) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 8781713118765142343716) (lf 16443547845) (lf 16443547845))) (node (node (lf 81604190059559036492267526) (lf 107212585238552) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433769) (lf 15033368672) (lf 1433769) (lf 1433769)) (node (lf 131405532717199) (lf 1071950177184858124) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 8781695107665167712298) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 1099000915631702052) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 8707628892800135020558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643491687329514818043960) (lf 8560226102284798001212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1466531) (lf 83571206193176) (lf 1466531) (lf 1466531)) (node (lf 34638307647519) (lf 1098953083653816328) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 9002947938064399990804) (lf 6510321749) (lf 6510321749)) (lf 3293453))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 112162400469046) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 9003056017858387312648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 9002839861568947552294) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581174410) (lf 13087752250) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 133603213598867) (lf 1008922872817385556) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750363153) (lf 855787287454646284) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941737) (lf 9002857882564526833714) (lf 1941737) (lf 1941737))) (node (node (lf 119309428007049) (lf 123154966773776) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639513) (lf 1153044111562899498) (lf 8120639513) (lf 8120639513)) (node (lf 1728663) (lf 9445579720543152078862) (lf 1728663) (lf 1728663)) (node (lf 70926889492541) (lf 8560226103384309628990) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 100617059377319) (lf 10604216350) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196298414) (lf 6125057697579801018376) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843423) (lf 6567806592340562624548) (lf 1843423) (lf 1843423)) (lf 3326245)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 7600959370658021179432) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747289221) (lf 9445480638052814864392) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8560118002699601379364) (lf 1876131) (lf 1876131))) (node (node (lf 7379454313395251101828) (lf 3391859) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049810447) (lf 12483264570) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 1062930883167813644) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 9445804913718660546598) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 918844288233209928) (lf 3422724115) (lf 3422724115)) (node (lf 7852204069) (lf 122608163454988) (lf 7852204069) (lf 7852204069)) (node (lf 14027432081) (lf 1099005860212703244) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 9002857885863061717048) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12617728148) (lf 7600770210677578252312) (lf 12617728148) (lf 12617728148)) (node (lf 138001394393267) (lf 1044951124644003900) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 7674584206371291693076) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 9445831958406169002064) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8560117987306438590472) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 7674728330355460833316) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 3539325) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904807) (lf 13691191372) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062970472298815690) (lf 828753594659684364) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906676941) (lf 8781496949281563050026) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295441557) (lf 6198817656675055681552) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 1062965520469164052) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 8707601871202370748430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 9003083065844430651448) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552427150) (lf 113259898847256) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107771) (lf 1099008065611399276) (lf 8389107771) (lf 8389107771)) (node (lf 1810587) (lf 7010591491709087449108) (lf 1810587) (lf 1810587)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 139649654702126) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912455614661) (lf 7674728314962298044424) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 9445831934216913190948) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 107212987891742) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417361) (lf 17046683768) (lf 1417361) (lf 1417361)) (node (lf 8781650092566125265038) (lf 1062947375842476044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718383) (lf 9445804915917683802154) (lf 17114718383) (lf 17114718383))) (node (node (lf 6715326495144419672198) (lf 7527055287578597376016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 950362886608748582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974931) (lf 9002812826777043746830) (lf 974931) (lf 974931)) (node (lf 8523849851) (lf 9445669817824467091516) (lf 8523849851) (lf 8523849851))) (node (node (lf 774711505958748292) (lf 8264898036627138740254) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 96114251522628260181950494) (lf 6936615357632695353352) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8389369941) (lf 9003074038853966594068) (lf 8389369941) (lf 8389369941)) (lf 3326223))) (node (node (node (lf 79791760605869320014209030) (lf 3178857) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12684992683) (lf 12214796342) (lf 12684992683) (lf 12684992683)) (node (lf 8560262142083443769480) (lf 9445804897225986129928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 7674692302657953431590) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 950340894362599432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12396644407632368042000) (lf 1062952873400696844) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2105577) (lf 9445588747533616136242) (lf 2105577) (lf 2105577))) (node (node (lf 7969822186296669536392) (lf 7527172381168909221904) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416630952) (lf 950367285460631602) (lf 12416630952) (lf 12416630952)) (node (lf 1630359) (lf 8560172033800502018062) (lf 1630359) (lf 1630359)) (node (lf 114852675792889672658288700) (lf 9445795919713545322558) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8486322024707362447522) (lf 954849990743326750) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 6936714436824497684488) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 7674611236765148987428) (lf 1843297) (lf 1843297)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p34024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425e2a68730a12b077c601803507fe191c20785370e61423e44487ef03be300c01a863b1f62081c10b8c3d21160a3463586970d72406c24a8c5f211e30cc849c33f06fd42460318202a11f077c601831106262fc4637908d808e3fb2845c1d303be300c625901106160c946198c6f067e42263888fb29107228444141978332065c01347d391661f4a843c0ad17a51fae40387bf0fd5421634c8c6c8f6b1ed400447b98f7200227dac71118dd1f9e1ff86430a72104225bc1d11f6912c625b84b10ba51f163e287e6a107173425f41e583a2193c0f250818caa41fe0e881e4a0fb017c2c1507b880210aa83cc0630b05406e34b81cf015a128c80d507780ba080283ac0b31fa941ce0fe81ff002a188413250718cd631a2837c65903c307440f0501ba036092a836d0430d71224609390368f871f0c448506b91621fe2834c4c31865419e0e880490cb60792832c63d07fe00dc25184110e4a1aea831c49501911efe3df87fca05340a461350618d2e0922819c69b0d3a174a812c19d0ba523be5e98c6b0802317c25e84a311dd079e0e886590e22079c00782fc8f6f31bc261c7110e51077e0e887b7206630f42618bf1060e409418c832103be30cc6138c4b18de081c10e822f0e22073c32c8c1518d2079c331800f206e0bf45e98387072a0cb462c901d03de416c82fc7fb1166201281dc21d03a20aac82e81e30c2e186481d505d80160034100862104c11c26155825e83bf1edc8178c5f03a2078438481dea0b702b412786990d2e31b482cc6e918d5407614a901d184d415e0c783b2a03b0a4c15182a1203941560e881e6a0a7411c3e8501783a2405a828c4010092196c213504f8802012432d8428a09b074432781e0a08f22c440144c38f6e074402284c318d619540f344c397a61edc0e884c3204a309a81dc2011497005413044c384e61ab402287b7206630f40e881e70c9e196c32c8c6918be31bc251874d149612f626185bb09791ede0e8828b051209f46358c4b17a6309c81d87b718be100432d81e5045608bc61e904717e2413482784292092412a827c54d063631ba825c401209610aa826c127060630ca825c0270bda122c25f5049802e10dc0a285a508fd411e61e83191895411635d90438192410644787d790d61f5a81fc59d207b17ac2a950238faa407e450882c8f6f2f4c01b828b18d6128c31f83ff0512312c13e8c27207602b434b81cf04ce074480f81e50c36196463787790d76222444687b70f7e200c416824d08220e1c1c685391866408c5f8501f97a600dc1458c6b09460a2413e8c27015a099c0e8821d045e30546348663207a1edc80f503d98d62f4c31f83ff015a1a5c0e78c4b100621e41268615070e0e343838c3305fe049c095819ea07702b434b81cf04ce074400780290092011462f8bf107fe18fc25180c90fa21f543db87bf100620b41268411070e0e3429c8c33207331bc81bc71105fd40ce11581d1205e317c81981e10e1301145f88bd30052003c00683ff03a2186430d86330c9e195432c8c6918d631bc2518539082220a441687b70f7e1fe443c87d50e12309c81ac0ad04e60322384c26105260ac415782ab18da2f8460a86950cc201440e6861503ea1c2419682fd186540ce115903183a2077a817c1d10092196c0f1502d911a40ae45087f2a04f1aa405c8262a04b40945f89027187a08ac0f081df0c3219640068c6f04c60c541938c3320530e6c625502786320c1c1908c4b186631bc1cd86590e220bfc00781e6a04b01140ef81e70456186c32c8c3d18de0c6c1848c4b18660e6c811c12705fd408634f86c4a03f1f44064501d97c231b405986a504c1406e35c9019900622c44445017872a0be417d800f0c36079a80ac5e30b36181a3f5c1cf00a20a5c0f840f991861faa07bc0f7002a03e2809c7110e5940466018c4b06462fc2807c36f06f226c24c9c1d70316063c17f499193221c944c94da1a01e36841938e2ea01f0c941948dcaa01b013c33181f0a017075c7f28027024e0682804c56b0ad20634803c0b90ba540168028c450e92310a802c74f0e9a3202801c56b0ad202c4800c0b50ba53ffe44e88389ffb17dc2d085230c0d2fce06f8ff697d32fa45f9831118152fa618a831317d13fee00b800b1ff305140d04ff7831206e27edc5f91fb53fd60e681cb039e3792237c46f08c2160a7f9c6a704c13fc63b7876d0c613fbe0c980268903198c0f9447b890215b423d4fed8802153432b842a9fd7074432d81e6933f0a4c067899e8d431a8c35085d29fd31c343944fe78b4a05fa4cfc99b01a6267a7f2c18b031a009a7f1c5a503013f8643786859172215a341c6850c1e1a0a7efc1930175129e24284a69fbb17ec2c187970ba53f6e21984de9fb31dac3d04fd78ed61c5417f4fd58d4a09927e9c25d04c2063c35381838d52174a0bcc1830ae205e2426c44d081a13fc1d8c82b116621321d7c3b10ba20eba7e8c6970d6d3f3e33086990d9d3f360aa819103813f2e16682049f9306540dd4fc785ce0ce27e2c09908f93f0e2cc83710ea93f060bd817d01260dfa7dfc9f515ae071c4bc45a793ea2b5c0e289c48ab314ac2ac85a70a7d3ef60c481ba9f7727141b58a7e9f732fc40b28c3c9f6f18ac30c8fb5808a079a7d9c12705f93ec60e581dc996332c401a802f17a132c6658802b1801) (ReplayFast.packedGroup 6 0x1b121a0c2f1048e312c17b833f182a0cf462c832d03be300c0e5803d0682309c13483430fde22c4124c7f9100609221a1d08b21350d060eb82f7067e305419e82f10cd23ed462c901d14620ac486242f1848e312c17b833f182a0cf462c866905e20d0c1a0832d03ae077c60181cb18d609dc41687ef0fe622c445087f910061f541248bd3184e10ac4178c5f097a128c51c482fa03a077c6018bd3006a312c6358277065a1004023882f20ea051412b80b306f6046c171482f9896077c8148c028857077c60181d70cd20bdc1a0833d05e20cfc60a824718d620b43f788b10ff22f4c01a81cb065a312c13b880318b2092461387f510d620bc3208343160e2c2412988ef05422f8421585370822317c20080470a8a41f4013442b83be300c0e582f7065a091c6258277105a1fbc4588803067e305419e8c590ff20924613866904a6075c1788bd30fe622843ea888d1126294c24a84a318be1004023842b084a009c326904894a7077c6018035039603240028a53216a07ca529c1df1806190430886b891df077c60181cb05ee0cb41238c4b18d609dc41687ef1162200c19f8c15067a31643fc8249184e19a4128825303ae0d041788bd3006a1fd4435882f0fe622843ea834311de41a483a8c5f097a128c529507583be300c0e58047004e012c85b81f50c9a198c634506983be300c01a8c6b0c82312c29b841118be40a62a69074905b077c6019069105a228444b82471896077c601827705ee0cfc60a833d18b2422c84e482d848e312c0ef8c0304ee190417b866905e6072c5838b09105a2f4c01a81dd21160c941038c6918de192c850872d18be14dc208c3ff094610423dbd0150e55091e17b833f182a0cf462c8669070e075c3db839b184e0a54814824718d62f4c0ef8c030396316460a829520c220144598895100e22843f9803503ba42d6106909da17631a2123c1df1806072c5e980352196091c40388a10fe642740ee50298cd23ed68678bd285ef19a40ef8c03216a31ac17b827704da40a217bd0b518d6077c60182f721aa31bc3228669070e072c5e980351f6a312c1cd8c270d2e02b4860824c9f6b0bdc7da50d3a08e1fba85ac66921a6063c85a50d583ae1c4417e50d385ee43360eb871505f942d617b866903ae077c6018b07161242d424a84b118be2f4c323803d2196433c86650d190d620ba867c1df180609ac13a9028a19b0e1c0eb81df1806072c06487d50fa2228445887f3100607741038fb505fa312c311839b072a309c62c824705260a540ff8c14a197029c05680a9184e2f84140869f21930abc13050b585ee42d41468c4b1f6b075c0ef8c03064a3ed417e50c7a0d61fba862cc6d18b2077c6018b090dee1be416b8c6918e23f6410687871435422e0ef8c030c76072c84550c383ae186c17e508b83ba422c85f50b585ee075c17e90b38c36189c36242f78cd2077c60182f72166312c1cd8c2704d62f4a17bc1df024e40440ef8c03024e2fc401c866905ee005c1c381d703961edc1cd8395184e316485a832918de42f463590612183201c45087f303ba081c1bf50bf841a305285ec6510e5142d61498295182a088c0fe50a58d2e02b41149047049541d61928c6e95e7192c3944669a16a075c0ef8c0303964294196833d067e316460a90990cd231a431d8663041a07743f788b10ff207cc0f7805105260a541518be1184e41d46364669a14a0d0c1a081d7160e2c2411c8af318de1c4481b864b024e1cb41c285eb0b3e19a42a84af3a14a0cf41a181d703be300c1948bf1024e2f4c17f8715217a2bcc37b84bc95e7317c62c8b090dde1bdc37f8c6d0f4a31ac63887870ee6128c57950bd84722c1c58490a0a1771bbc37b86ff18da31ac63886650d2a0a8c85cc7870d9942de0ef8c0303962c1c584842b085212542378c69041a120400280c917a542d613390b3078e312a859c1df180609d45e94249852a0e2c12482470c2200140fa46bb8d2e1aea858c437004d42be05680c8a15b0ffc29c840ea157075c00b82fca153075c3108627040a429e00b8300a14b075c0ef8c0305f60be4388812718de0ca45f850a3802a007410286230601427e83481dca133077c6019069806a2f4a832c6950d6d1eee40187f90492091c308800503e108a605681df180631640e582290496091c34b838b213231aa114c229182a20143dd87fb111220a43f781df180600d462c8b07161241a463586970c823ec41038209041a30f4634909f18de0c4c194906518662fc462f90a18c9a0dfc1c28341068605d4334c46f0b0619a4348509f982a077c60187ef006a19047d8820d18d2082461e82070c960dfc1c28153211e30cc1b283110e7a2fc480d872d0a9a317a847c64b098541a60ef8c030396423c6378651213e3ec430781ef066e41a284fc1df18064276106909b8dee31a284ac59d0b05423e0ef909b180508a63f7823f03be300c01a908f18d208a461987b71f62081c84a8c5f203631ac84e8c6f063e424c61e509d8c92130a84ac1d303be300c84a8291213a31bc8498c3d063a2fc409383c5206d427633581d303be300c18f8c3d067e0b4c0ff509583be300c84a8c6f21370c9484cc28d1895425632684c28f6f077c60186330c8a1eda114d08f18d219ac41481df18060c141888313187a2fc463782290c961a4421f909518be)) (q (ReplayFast.packedGroup 6 0xf7e15582b7210a309a0f7c1ef07be31b415b8c150cc61bbc63443df83da316414981f71866077c6018b090cca198460a8c6905560ad41138c2717c20c2c1828c4b187a3ee41bf86f7069631ac13681bf035e27820f7c1ef18d612041ef8c6c890307b462c829303ee30cc0ef8c0303960ac415b82bd184e30545f087bb066e014440387bf03e90f7e0f78c6b03da316414981f71866077c60181cb0f6e22cc40287bb184e0abc1558be1182a014419b81f50ffa22844118897217231c41ef83870712312c13f83c687bf07dc61981ed18b20aac60a8337055e2f841498b0909021e140d783de8f77072c1c7826d20c11ede0f68c59052622543db87ba8fe7188c39447b7912a0a4c58486cd0f0a12063d984810c361eda240d0150e6107be0f68c59052607dc61981df1806072c37b8c690902309c1c781ef182a0adc15a8c6d17c202bc1278805116622540f68c5905261be43ddc6cd0f0e31c20f7c1ed18b207dc61986f718d21204613838f0526077c60181cb066e08340f787fb1166201482d8bd2890307b462c829303ee30cc0ef8c0303960abc15582b117c230546368051066e083437c848118e21ff43c388a1112e1b3217cc6270e5107b614981df1806072c0f68207055a309c15982b9057630545f08c6d0412014405786990cca30f417c824f100e22843fe87ba85f3077c60182ad184e0be41368c6b04d2312c1c3880285f31fcc450880705f11fce0f682070526077c60181cb0ffa0acc15c82bb182a2f84636820900a2199461e87bb83ea0cb41bf41ed83da0acc60a41ed852607dc61981df1806072c1568c2717e231ac320869704da1eec17387f31142201c1258003000a077486381ec8fe7072c3f987fd03ba00040f647bb83be300c136864103961eec45887ef213d2fc65f88c4b055a309c14981df1806072c401838705720aec5f08c6d015e1a6433287eb049d2fc60fb8c3303be0c2c6014803851a0f1a143c287078d08a632886c483ef08a461e81df180607dc18b8803072a312a1cfc0b70ba50d5e156869f04bd0be615d908505f10d0e0eb90a285f3077c60181cb05260ae412580af17c107de4018fb503ee0be41148c3d14060dd452041f790060e1c62c82f9045230f40eb81df1806072c5838b09040e0d0c61381f7182a40743dd88b10fde0c7418f831717e231bc6259099073e0e740ee86470c82317c635804709623fb20fbc229187a075c0ef8c0306ae07dc18e831f20222fc21abc1df18060d0c613880318b20be41148c3d161240a41aa835714620c5c14e8c4b18da0e7c379879f148a0f747e489e0a05331640eb9029040a19bc636829d146140a662c805d17c20a6c5184343900608a461e81df18060e6c1a14a4b8cde1a9452582048e131a7c384482f83ae1c4c1ab90a70405200e1148c3d03be20bc60142f9845230f40ef8c030396099c814827f051a309c6358bd30c821a5c01a80ad05f231a410b81dd0fde22c4401824d070e20be18e831f17e2224463742f9a0ea40a413f8c2717a602b40ef8c03006a0a3463586970c820be41338229187a072c5838b09105e0e548348c15041207743f787f31162228440187d504960a4c838903918be128c0645039a0c640e2834c1d7069e19ac11382b303fd20be814827f184e08a461e81d718b241a47dc8c15053620ba83ad02904fe309c17c8229187a075c2b785810e2605fc09382ff1f660e541ab9069182941c60a7835107e940e6326840108de108c213859f008e05fa448c1d7112120be83e8be088571a6414f80af04950be681482f90856309c843907485f320bc60a82f900ba0ad48388229187a077c6019039068541f615a866b044e41da838c229187a075c0ef8c03040e085c8388200a07310ac6138bd3015a077c6018035051a31ac34b8641105e305417c82b500ba099c1148c3d03ae072c0ee87ef1162200c126838720fa316414e8c6d0cde081483b835505b640e4584801d025606ec078507d8856309c1468c6b0d2e099c0ef8c0303962f4c0568803049a0e1c449882f182a0be415a805d03ae0d3c0fe820507ee0b6c311865f0cde1e141808c6d003a1b2c26280f485f320bc60a842b184e075c5f0907d05260a6c14f8c5918da0d3c3378205002e4224625839505f142261148c3d03be0c5c601507d8856309c0578229187a077c601834320eb20bc60a842b184e099c1148c3d03be300c0e5828d1f7231ac5e982b3069e190434b80350496201c45087f303ba0da4526482f8856309c1148c3d105e41a60ef8c0318b20a541a18fb984ce077c60181cb051a31ac8528bd2905f08a461e81df1806075c8148395105e3ee40939039863e40e2814c229187a077c1a18c02a02342246374a53824e23be0eb82f8905f30f40ef8c0304120b744d1482d815e0a5c12546698bc6154a215c229187a077c601827f06870c5c625434180c6080217bc145049317ac0d2424781664322114c24704520922178c6570e5109260ef90108453091c62582f7067e305419e8c59065a077c60181cb05e20d041338281184e2f4c14a8249116208a21a0c2f1048e312c33481df18062c1c584834118be0d0c613826916122c1c334824705e20d0462f8343184e0bdc19f8c15067a3164625832d03be300c0e5824911621fbc84c908b18d208e485043438ca60eac1d6869f0962) (ReplayFast.packedGroup 6 0x1824305857109c64434287851b220220cc51d8a3913c2230c2f8842f090a3fdc42180cd099920e62f390c08eb3179c86a445b8bce17dc4d48a03148243ac4ab806f229228dc051867908b631e4380860a88b70de48758957229228dc33c85990bee1ec45218a450e6a1d6445288ab1172227441c845b1476143c80a8a3d0a56177c38f90e8a293179c2fb85a10a42181a875c59906f2179c2fb8ffd0a4e28dc80a8679147a14ac521871f0bbe1d6c87588a4a28f010c25d51458086026a8a1c3bb034945060c4913f82b60fb40e0c5fd038144f61e48fbd8bfa3ef289dc5bd034543162fd90c4a26f10d42c151358812116286bc12f213f17b40d050978866143423f4b99802e051243bc487097d06f62fe81bc8fc70e143f14875a1ba1d5242bc5fb22691f8e50189a914820de451f87e317321e9c52187b30bb617ec42b8a3d0a5e17ac39081c5039227844ab818917e6092489983bb10ea446439b8a3302b60fc40dd48758bf62394473875d0ec6174c51a90bb07d605540de80b5004d215e2fd85db06f2164c2f7852b0e3e07140e4885713c2255c84b860310ea21dc45687550e6e28cc1f89086973329045218a0306f21ebc5cc85db213e07140e489e112ae06242928f31212e215c51e872104920eec89c8a4521ae44dc88c50d78eba1d8c51a90bb07d6435a89cc5db0ebe1cd488c50978b7617b484b8a3909ce28ea42bc71f038a27840c487af0bb6164c42b8a4521d222e44528755226f1cdc519913582b60fc47de48578e3e1ebc2ed875f0e6a44643aa83bb114a068c45c812f10ae14fa333c73f0ccd1f8e50189a914820de451f8a370cf201d43f18a3d14861ebc0e281c913c2255c2fe818917e644cc0508c450dfe30fa899c5eb028606823f1c9a9140628dc03a8a410cf20de42c9852b0bae04cc391853f10ae22e445287e30eae15940b5509f8bf6427c5cd51318b0205f2897c5f90866160a896c3210652385a895c2131bd141c62fe9070a253101c23c45158bee1452420c8771081449e42e88bca24b10bc25384591f733ee441e512383d63a2206fc0db01be009a28ac5e50a2a181a890c525012a05ec2bf847ea23316443d79118a23f0dbc39b8754a23b19e43ad511b86ba1dfa88cc8b70efd445e4528750906f22a441b48c1918617cc460878aa22b1d942f983cf0e721e2a860c5f72181425e2fe84330a1a425a889c36f0e6e1d623ddc5fd07e21eea888d0ff106514f6295853ca21f17dc304510189c617d486a850f0a36443451b8a3b147220cc068842f090a230c880510da1aa143c51b845b14751f06004886b0f81442e24585d28fcb17ec3f2510984363032862c4e309de13d451d90c51471441e39987370b06054c519510582f2440e0bd815306fd427e3d68a44983710cc84f485d90ee2172604cc751812083460d51019086133287fc8c31085418e0ea906288b719e42ca8073085e13b422d482387d617ec4114fc98bfa3f2219dc1eb067543f62858fda901b227440648b78eaa0d761ae88b6a1f7439c3aa435d917222921adc35b0b020d7287cc7630e4243de1df877ea14f429c3a850f5827e054c2cf817ca1e716f42df83b2a1e314ac38f853e98db17f463647e587ca1f92877c4d301ed421e2df85b7210d43b604a8fe2a1d722e4874c857026614fa873c685114943967f281a0810702340418026a1c71c8c3aa503f8a5e40fa870c391102e207e45c881ea1bf14ac204853a902b230c40a50598bd64162842d08502f1437682d88a2a1b710bc430c8c310c2159a86cc73b0e7e18c286bc5810f3d40f6297903ca1ab17dc29085a10c09433e2d185f70bce149c30350cb9192212644e8848a1931c843aa50c58dba10cc24384d89f8f1cdc1b68fc6a183149c30550bb8bfa0fac7e450b98a66174a85bcfe5034942d628984dea14f158c22d50a580a6027a334c52f0cd11fb641387eca147179428e8606a1430c9470a48199152206284fc6dd09b142763b487670c61426e29987670e2d42662fd876b07d61e9284bc0e509b5154e29785528a0f17b428384870975153e297854ea12321dc43a40a58bf60fcc36f87a28147028c00580a4a1171b5436c8630a1130dac19c508782b606ea842c083011a3f9283ac18903492fce0ac8bf2a0e3064c06d81b898bf317c42b50638d3e0982830c86d20b7230c4605059827e068a81cc5f30e720f6c3c55029827a04dc013501d886611fa808c8b9116d216642c877f115222ea7f6c8571f7322e441a4fb591522162636c3e302b63f22635c8b718bf22e44624c15829e05f2333c6670f3916ce2d9877e97e321d443b88ac97a7054c3a0835e96131d7c3bf4823829e3f22407c5f72029077601e81dc900b16742f585508ff301ec3fc88b10f8d1ff633986710b051f963b587bb8e821e7a309c6370e9219f2240c1d30ce642421a0c1d306fe0d342c1867306810f7e315862100ae0802177c8ad050f21dc3f241ef8cae425a0f6c1f71866077c1828c02800f07dc61981df1806001c1898c6e800f07bc308800718da120482c400783ee30cc0f68c590d321a546138c6b000e0e1c1c482871895001e14981df1806072c1ef8c150c2207dc61981ed18b20cdc34c8c27055e2f8402881f50ff622cc40787f911621f4434a8c6b0ca2426414086130d260bbc00386c517a612543dbc1010185))) (q (q (ReplayFast.packedGroup 6 0x22c420a88b8a21728f42eb85871486442c51c910720ca1a144528a410e4a116c2d285870f5e46741ba84f509ce1d6c4ab8a3b0cee425a883c45b0b4a05ec0a789e1220e14948d151078bae161c52087af0e3e441a885ca3d1486116c2d285d70b0e239447385ed0a2e29043d7871f220e41943428fb506ea229445d87550eb643e439a8677146a291423f88b1031e17ec3b58573221640a2883c45b0b4a05e40bd83670aee15ec2bf910708f21d542039100a33b1ebc8ce51a5838e27828d1c1c712ad46862f6918ea33f05440a6519d8e3e175c2c3845b0c0642d4438812f10d605ec0bc85770af615fc1b391070ea941960979064a33715f4270519387e206ea894c3770ea941ce30b9128935343ec29f445b88b6255c4d48a430392070c51f89e10bce062483984e3101e182c3038a3d0f4e1ec42b885850bbe290452281bb0e3e466a839c45b12ae26a40e48a3f0bce41cc2c285970c0e148451b50739352116c4ab81c313c206240e48a3f0bce290c8a48a37148241cc51e880f0b36146c287910f0e4228e451d87a70f6210bc2428a450ebe1cd41bb8755114643fc82d84cd23261e2a839c9a908b6255c03881c9147e29040e189e10bbe1c7c839860b0c0e1e9c3d88571148a06ec8cdc75f0e6a0f243c588c5118e1a14435853f233305943aa51978e2a3eca8cad1270ef5464e06683c9037945ae8b588c8a323132c8658788a31f06840d4818f078d46360768ff6a317179c0d250738a36143c51c8a3b081210bc839853aa31316040dd518782b63fda8c2c0470341460e2ef813320c946060ad874107e20d7a8bfc5cd098145f63a083f10f4945ee029809ca2f30fac8bbc76b0f3d45d63af8788a2e7010c25e51718b621e22525c59b149545be318916d891a1b5c26c48798d2a18d433f86b910f222028b5c849099d45a63af87350f1140e681c90dd1f85459e0ca81c0a2cb00fc04e51298c461c9a350d1290a75135e35084d70925458e24584baa2c310bc26648638cfa218c440515f808610928aec3f307da0f9c5228a33222a28d28adc4070a753ff624485d282bb179c7fe415782ba055a8acc75f0ef5455e7f0853aa2ab17b48725153a196132a8a8c83f10b5428e2eb87232145453e26890cb0f193ee60c481a088af115c7dc84a4a29b0554013514b8e6a44b63af878aa24315c47fb511990d219f2886c657084d4406873853a8e63121c26c472b8e62186c39550eb8bce181a22dc2e108b543a624284cca18318ec7d850b58bae1ebc38f90a38c063f8429f509b831241f62f581a0825b055409650739fda1162832c7250a7d1f063e08864a0bb1d943c5504b8f5e1c7c7e14feb80923faa824c4850995406e3268422a01b10cc23b4fd3807e010c2a84fcb82ba306e02c85829497178c30248c3808a15520abc157004d22e6023904a909b0ffc42648b38bb64462458c00b209122a60ea8fd2914f169489048a184e6406a44fc327225922762858c1a913717e485a41dd8c8e0772384c1d30e11224e0ea9072911718d4832435783aa0d5a416c1cd1059104631f8410910f0754525487d8426403243dc1d520b9209e0e98fca83e307340f841f5839a07d2125c1cf049509360e7824c849f073c127440d87fe1032207c3ff081d15062958540899b17c4266453f8a5614fa29dc52b0a75180e2f786028f1717cc3c541b18bea06c23c6c5f30f191e262f987888f2317cc3c844d18be21342265c5f10995133e2f884ce9043209c4104813904e204a004c8a100111f2e45087ca90c722cc43147b991661ee2415c8b310551fc645987f090f322cc445483f913a20fa3dec8a90f7921ae45488a6902322a4408470b91721c2a3f4c8b90fd120f645c883c8b6b230c2da481d91862072412c825113521a6412888690a720944294831904a20c20c3c86b030d214643588508fbb21ac3ee47cd90d61f3230ac8b10c291ed645887b490cf22c4449470b913e1c2a30ac8790c29219643e861490c721ec30a45b590ce16d23f4c8690b69159e43285668f7b218c2b341878fd2061a004c7bd001141de33181f3839a07ca81dc3a504be189c12e801d05fd40de0c4814f03751e3e2f9878e9f871cdc7e146678bf6199a813c5f7214520162978804905f19c441747e780761f9a215c1cf0855091e0ea8246a02b074c83b4bf38bfa2fca7fbc5fd1fed3fce0eb90369fb307547f94fd78bf63f627eac1d71fad30ce0ea8fd4884710042114429880210a238bc5330e2d04b629a812c83c707440f1420383a6080a102c1d3040909760ea825c8c1717dc30546078bee181a302c5f70c0908060e9820083ff074c0ff41fd83a607f22abc52f0aad154629785508aab14bc2aa4493880a124a212c4010849109e200842689b717e426d460d8bee183221ec403087909960ea826484bf075412f426383aa098a130c1d504c113762fc84dc89b317e426c44df8bf2137a270c5f909c11e962fd87a48f3b17ec3ce47a18bf61e82601c1df180507de0fb8c3285ff075c17f430183ae0c0217ec1d705f90bee0eb82fa9f67075c7d941bf8bfa06fa0dcc5fd037106ee2fe81ba8f3f17ec3cf47a38bf61e8a28ac5a10a293f3639d909a9087074c83e483383aa409a3f1c27d207518262fe8fcc829b009c814814d02f5116e50187e30bee179c22d87a71482435451b883912ae) (ReplayFast.packedGroup 6 0x32da928c2731eb1493e92792511d8609bc683525184e209ec667524f9e8e3adc1398cf6a49b006400d90d8a49733943a78d04a49334141358ec0a48f09e46fd52458626378a921c2b11c231a9412f4cdf845a40c2664ccc91c2209b41358cde9c2338441398ca899933a946fb827919913c2e78592431c260c846cc5243863e0c746dc4f0b9dde36c41948e0a9dd73bac7788f130e9a3c2a775d2431e121d2c77552438e9e1d2477752418caa0782413c66f104d48fe2f1859b221d48f6681874919f948ee3d087a30e7e427291cc68f23b1417639a905ca46f176430152358c3e48ce3178728a46313c430140ed81da03a4013522f808a01242a8522d8bd6153a915c18f03491176203845ca4531c4485e52278e52195c2a852258a4a1a3c23f50dd8eaa43743c452238afe056426d9153891e009a223c44710c106a62f5814303511e46364842f090a454c3c840dfa41e037a2b3c4cd1092159a8cbc3b5232e0eba124cfe50491037e06f8fefa41e06fc0de81591fdd488686c87a2833f067c2df81a8a43f1d8c3bf51558ef602fc8aa521d8cfe486e43487f6a4331d944605217832a06f290ac43b01c2136a909c63b1f62431c0f852118c4e1cb24e7c097139d479e39a91e6a41f06440aa81ba88b7116c206412d832204b27e3c185077e1d8c7e3520d8eaa0d743c1520b8cfe01ec904c7cd1109481e24284cea40b17343d0514d82b24532900c0e3037943862f292009f8f0b9c1e690e11f8d480e2c585951399436e2f890daa3c317948f045238b42148c30652018a3a182a7e3c14b1f8d47fe0c584930ba545462ee840922a13f1e1e68fc6a3fb1ebc2ed88aea3bb1cdc8f14f079f3e3c1c1898e4c973340ac3ea49cf8d1e149423d48af8e4247720afc12302bd1f860058b988f8b01143abc65920a91566006801d028915062c889ce888714ac221885510be1a1443087c5114a05ac2248756888b011c83d44438a5615642a0844502d61f843e28861115e110a222c44508a221844518756a0c3418430149cf8b1616644e749d18bae14fa2c9c9d10b262bda8fdc6590e59479e3d691f8a143479c8fd90a11df147ee18783131c6d479e72f91e71ee123064608602a3f3175c4d451f7824e05128fac58b23e71c8c2ee89a88a7b102429e48758e421d7c43a878a97e31d545f88602a3e31c844d451ef8e223eca8f6c3b31fb20eba8f5c00d04c147a6287860aa3cf0c2c789425184a20ed28f2c5ed0349478e2c5871f0bbe26a28f0c51b0c15275e4e8872513ad274e391872113a544ee2e8913aa3bf3f0c86e9114a3bb22dc87c51db8ba216f40d051d98866142c23f51d781320dec0a98fe2a3ab063c51e441b8836050c40251d38dbe1e8a460c8c110d9474638f8754a39f0bcc397409d801a02728e6c0b3004d472e35282c304c1472637d8604a38f16ec30251c58dc2470e28284dca38310142e951bf8e4244a28ddc6df1fad110e2218756a36f101c25d518f8dba13628aec56d09b143de3928a409f1b16040e04a45a13a1e72521c7350ea929063b190f690cb2194868840c947b1dac1d949578bda174a22dc8310fed024604889570f4e116c51dc5a313c128c6329842692af116c4ab813f146128e60c980e9037128de21e8582946302444ab85e3231d255e22d80910b46255c4f0c5e7221d255e4ab89e1148628f48db8a390bba02442f38189034204bc3928a41147a290c22d80910b4646dc4ab89e10bce062430381a10e4a04f481b8a3910aa416c8ae8a31237628dc21284090a1e1ec4378872b147629143648f8ca37745240484957948646dc51c8a3d237604bc22d80910b46179c30389570a1e28ea4abc7250bba255c520c53f0b1629024abc48508b602442d185e70c0e138c42a90ff0a4e14844ab8a37237b03448b051bb8122179c8c751518a76454425650e78a76439c3a851b98ec616d28dbc09108b646d62d191b38bca146c30351b18f7a231a8d7c31f197946b632b8422917f0e4441088bea3571c3c39440918122116c09f85eb231d46a61b68754a34f1dac3d251a58afa11fa8d1c43309b146860a8817aa2ab16c42554a3f812a05e251ac51f097d141e2e784be8123024451f8a430f5e2902048c091147e28d4521812f146e28f42eb858708b6455429f868510de180c27184f709d613c44ab8a3b147204f42f68507090e46762148653097d45563928a3ca287070488fc0e701d6009a413c05d104d444e33c9112946b024451b8a3f147a175c2c38a43234228e427884090c0621bc3428a34a14f01cc33c90a6a217024c0bc50c5829e41c45f99028946b1c9429d4a3385e61c5a473c7392259239632d907a9173053c7fb409188b628fc45c8099140602544ab8a3d0b0e290c048812f02e21c94520872b0f5e42d41ba90c50f663d0a048ca4308b628fc45c8099140602544ab8a3d0bae161c0488a3909ea29043d7871f0c0621bc438901110d6447c51990f9146a31b48d241a38b72068a048c8e511ce116c048808922a941962c0818090e7212443948b9a2161a3c22d85a5147a290c45c906509c646745205107829e0602832ca39147a116c2d2847f0866290451d84e7233922e651e85870bae290c88390651f6a22ec22d8725027a442c34788e511ce17b428b88b9116229043568fe50f5e450c3c1510ba216280a45cc13708f6)) (q (ReplayFast.packedGroup 6 0x467a9a6cd2b0626338a9a5cf2b1e7a128c67a4fc18ade16043a08fc0a69318643108690a68f15a42bb817ca26315bc898510382a2019251fc5a5012a440c51f52f99e86372429c8f2aa4a7025497c9252a68b11fc23c864d20f547ce1f486df234d438e2d2817b02fa02641bf481f8b16438a3f4c8c5103e0e42350c52b0bba1fa2040c58b0e4647cc3aa812f114a05ec342857f0d4101fe03f800101011d4e3a9855d0eb54d0e37091a2a6831e3c8659206a20344043ad51b9830a46e2046cc3526760234886409382a6024c1bd8180a60b162c982533f82a202240bd533d827e068299dc13f20794ce61f38fc8a423186490847838bc21644301886f20221c7c85a812f0f054cde3a0873b05f94cd62f0840921f54cce2cc813323e54cc60df81bd0ae216fc303532fa24e14ea996c56d0c0d4cae0ad83ed1f794ca628886070ada15c426d93278b9e06e229ec5dd0a79178e20385e2a4eb09e493a51e78b22479a26bc5bb09ad428e2c890a2a50305540dc4a3586424a022c9c5410b251c2e2f68a348a5b14b438552ed8bae4bb2975c65725d54b4e14692d2a4ff015493f4ded8d4a37b27efc48f1fbd337e0208cdea407166490151938bda458a8c1c15b232522762c6918283bb17ec44e41cb83960772384c2810e110d5e1408356882300dc20848878586221a992c7350f15454e26f84dd0876454a991c73f0e76427484587a0a12b14bc84a50fb8e3e43ec29d44cb89d610bc26553218a5e17ac98fc5d309af02d426b48b78e6a22dc584531d80b2118c21e5309880218b430e85eb26114c6e48b87af12254c6678d8ce509463c52900c18924014c5698a931906360c9471053199e363dac18f8e30a62f16f40d253159e76396418b8f6aa5f3189430e92f90d214c4e20084050bda147c25d48598e4a2162988c5870bbe1c7c3d7885990b214fa7a9cf531ed6128c68147838bc21e0c1dd819ea61f2314808877a986b17ac61a530d918a404458445e38b36178c2a74df1880218b430e859b0bc64c2263ac0bf22a1302663a8c09042608646f8530b880218b430e859f26131ca42a753078ee2174a982c71f23294c0e92c886f202243e2980c401080a130297fc73524314bf67858dc7060a368a74bc22d03c531d663a8e970416394297cc52525f1494e20084030b4a11f2923d253248d4bee0ec8e0304ee3352979c3a70ba53f162d2840108061a3c7e249278e824bca490c92709ce13c44904927924e13ac48f4c358b3e30d297cc401080602542d28478a5ef244c3d6891aa31f1014201918ea5eb149404d45518bd61542979c1530b05235e0e288d6a5e3071c46852ef82b60d8a497c39505fd24ae4818409121124964958925081224ba06ec0dd091e136a976c5870c0546562ef91950a7d4036285900ca5d71534214477d8efa16ac3c150b58b2242d2935c0b30d4a49aa974c4f315614b9e4bb81c313854b960e3893a94f3131c53c52e3942e284c38f8a18a5b32b644fb81c5138d2d3e56f86c915912ca612e825f001a4b6258fc1c513452c4e5a78b1f162609dc59452e183ae07541db52df8d5618c243ec1cd10f94b7602b809aa59b17142e185fb0bfa0ecc1db834525994b6e90d867ca5b318640f152d796ee09ac59752d5868a0ff2969c39706ad4b4633581fea59f09e45e152cb8c9e4b2a966c2bf07f94b2e11a92c98082078a5a7cb4f04f209d45d152c790ce21fa962c7f50f9a01da5a9c07b0f9a1fd25a7cb4f04f62d4a961c4c712e54b06829842aa57f27c420489eaa52b4a544fc52bd87aa29ba450c63f11414aee05692b98d2e092a95bca5d15c21b2456552b595b2071c4fb52b38cde07fa958c05d03f94abe1ee8aa0a55b2954068895ca5571a5435c52a9898e3f3a953ca590f56297a952c03f013d4a8e02b8200a543015c0fe529f8cd6080294ec0ff009a01da94dcb9901814a663eb80c0a52f0f6c1e789e8a50b013c9425295879a2a82949c66f04014a4614d80af04954a3e02781f2a51b114c33f4aeb89ea13a42798aeaa517198433f528980a20a94942528782d201da942c66503e1287e5118a1f09ce2872619c9db142a071c4a449df816630ca4d3c1f1133319fc49fc869100124de49b89df1332072449f4937934e07140e38936934f269c0e18952a50719bc80a528186320c7471a527f82da057a93ec0b30582098293dc037081a408c0615279805e3ec293bc69f0502091a93ac64124de49ce81686b8a4e3198431d921d24df00d47d8526d88da4142935c2c704c149a641887ce9b6349a46d883231c1549a6186830b1b35499e2d19026a4cb10bc27584cca4c707144e052618db610e426c4fdf81d23f7a8a5c7a92295497e239864d24bb010c21451518b12454292dc58f09d6180a092c1250162009a92cc58f24af176c30150dd9192232c42490910996156c301408d8b3e02340a0817a9ce704fc83e4a8d808619342398426936f26dc4ea836b151926de1b68377136d39ae39a90dc9bdb0ac41304c35827e154260bcc171c3e37b41078c04982f30d41048215182d30d661f820b1ce5303e61a8219041a303a61ace6b041630d292ac03f0141494e9298e2d04d633ea929c26f04d232ca923ceb919a209d46ff4e039c06491c666826d1959491e13992469c0733fc718826b1d79335666a826f04ea380a66accd504d2) (q (ReplayFast.packedGroup 6 0x26b606780d11359429e24280d10acd12a62c590e682af12a40ab4b338f7e1f5241ec74107de4fba41ac6a90925129e27484a68f233d2c2518cfa89534524254456789d21332254cd7b138e456449d856705a635ec25489ba8bc713cc24291bc895313cc04884a9106a22942ca8721214e0b5c4d145679af624ec4dd84f30b2a4ffc4dc85e70bea06ac4d580cf0bc627243d893d50fca26fc07b89b1090a10bc59987370296159a2f1cd7b137613cc2ca85e10e6a1d7c1ee87910f1626fc462850f0d0a203c9ab89c0895320f405f86b322aa4e6c25487190bc627029ffd1491af624ec2f389bb09e64ec44e487b127aa26fc24280d1085e133442293e527fb48fc4e051599af605744dd8595138e17846bc89c91efa1cd44e084090e3e14ec42a86851f6a416c45288bb22961d448ac83dd0cf202444d582cf134546ee1f487b1237543261f491ba8cd3166c33450b1880642c2803c735219135ee6bd900727f7063c8c55007a292401a9a9c5e1116d401e1bb8d7b200e35e41e2809107764d4a9b2c7b10fc94d4e2cc81ab1df6178435987210f6248343f2873726c9401e1bb8d7b07760f1404890070b3206ac77d93530bc21acc3af87350e424dba803cf7d06ee4d7c2cc93fb0e6a1d54452868525ce401a9fdd35f15c24b9c89393aea7f3194c3248476a7ef08e41c24aa788122a9a9f8c74107de1e928e9c74107de474a9f7c7b123a54f563d891e8a6af1c7c86f53558e821e72973c5e1116e2b5486f8ab69af735ec97353218f624352973c37703564b9a6bdc5e10356070c6bd935726aa4c8487c53579af235ee0d58d7b26aa4ec49a94d7b85be35ea999c13310b135ee1bb81ab1af64b9e9738efa9af7070c04886b31af635e439093af264322f442e93570f6248fa6bdc5e1035635ec7be935527164d4a6bdcf791af604cc98252e79af2401e5708f7d0e6a4ccc5694f7d8a4e203a7bcc75f0ec62a826bdca9927622b526bcc7b11071342680388a88ff321f402787f8991b1f3403d49b78e3e1dfa042c085004d055e4e1828702ae26dc2cc8a7d15b21cdc39093330eaa2b3c45285eb20224ebc9bb80908b670c342d9415793864fbc1438599031e2b64390815727562b6c2fd83e50e821f943b591a723e61b9c37886dd14b22b1c06a8c8d0e563df47bc84a11a11323624a93211af635e42508c8c82af0f240ab87410fca07e637991a682af2b6439085e10b322b6c45b83dd07862964070c2d3012102160ab81f9010a038421d80649023212442d4287a7de2b649f987210bc24b9c50a8a9b148222f445d8287102221ac3a993f1025e0cac10c93d513854fd616f83c6a7e70efc54d52e785c24b9a4c9c99303414fc69f8819e8fe7185c3f953f1878e0b7c97344ad82ae12b29f7c37713854fb678f83231c4936c66d88e171dc60c446de48bf917e29029f5c6250c5a1d149ac53078c5a18a42029306a7d3101424790289353162c4d453e782a60d8a9f2c5f5030a1d8c24c53e380a603c29f0c36306b61cf417f50e588364cfc2f590e496832d6c5a0831117154396394862f21c924f64d280731279239602488e4a7bf1094023819ea7bb011483f53db808a4eda9ecc12705fd4f5e0fe81ff00c21ff29eac599028e05aa9e9c0b904c912b621b9094895312a42d484aca7a315bc2b88360a79f17440d253cd8cb612da9e5c58b21e14f260228144a78f1d8c42c408b886e022c23e42f98c320be29e2c05301354c3e3af930ea7873ccc710821918814f063a087a2a61f4c3c8a553bf8ad6174a8dcc5f523711e3e24284e70d9243743c753bd8e6e0db445753bb8d3e097a9dcc4e7246d4ede32a9054a6df4dbc3aa53b586ea0f0c9d781db1176204419553b384a60ed29d8c5e127154ebe35983c30ef94eb632c907ea7571cd443a53a983b60caa9c1c5e1115d40fe2f5903f27054e363288726900b17ac2e942f18a5e167481f880508364e3417853a78bf210cc84a53a583b638d29d1c37726654e862f59227a44e40f29cfc6790bba102488051a98e6e16448d453998b2217649cc538d8e7a18bc9c6538b8e424e2c5205389a71222d29cec3d31181466638f919921e14e6e38f9154a2b31c7c35991588f071acc3c144ab8d6602fc25553438a164d0a9ccc72322ad4e5e0728ff6a72b475c51f53938ebe23029c8c43326894e3e39b91a88d43015c04f4499a0221a142f0858b0e3e14ec24c86a0a2af13c420491570c054e36219912f01ba055a9c5c8b507aa4e2682d914a8ef717ec3b590070769126624c877aa2ab404441e85e10d6645529c3c13f033d4e16097819ea70741442ab53818e324dfe2cf933aa6fb1c8c29f439384820e4a9bdc13f269e4de67e9817aa6ef063c1e281a4a6eb0d743a9537380160034078501d8b42142480e53718276050c013536f86ba1dea9b6c6890d1a42729b5c96f26d326ec9b3c1c313d54d964f389b1038625929b1c3e90ed609429b0c7370e6a2a0a9afc7210e462b4a77dc9f7138e070c4bd4251831e0f141284ec3831a0692752cea51d863bec1c68f469d4b4d7c75e83891d494d7e1c7838b1de94d760e189eea6b7098c30c9054a6b3100c2988582a3ff007429a91fea6af25ec49d889d12e94d564dc89e9038625b29a9c9f91392070c4be51018b1644029a8c2b705661e929a7cc350b3e443499d519f8ae2) (ReplayFast.packedGroup 6 0x156a872c5db0b222a6455d8fc721f229ec45e9395201742449188aae98bf30d49bf859f21ca4434046912f0352054ca0142878e6e2fc2042c085138616640428251050e063c55e91e5213e0ddc39083bb025e317c56785df23e222dc399873715b607e453e4c5f850e063c899808504a22af42f6937701221c841bb909f0a3e0b841c28a1520624652178d14b18be4682042c1c5050e0bc4097872111aa176c2c8818f010a26f42f691e50a3e4ddc1dd932f138215643f091a110b21a147da875d0ebe229445d89c9271e1df42fd89b10d5a50941f292bd097a171c454804720160ee2997c0910a3e1c8489982e1070a268c8188375232b076c7128e2703de1be425e4085825e1c842ed8591010a27048ab91a1214626ec42a8fb509c6139c82d88bb137e4ebc04893770b7607748d189c90d8e45a2042c12f0e42235446985db0b22063c2f5913302764ddc04893af117a22ec848886b0c064e3c27184f109ce26c44dd89bf0866037404293b513450bc639088d50bb616440c7911d213e02444de93af117a22ec848885d10d6180c27184f109ce26ec4df938f13620bc439589c10ab6101c24f89cf070a268c1ba8cf2a28f177c42c50818bda173c8a38fe48ac3173c0d24287850e42044dc89c3137a0efc3b185910ac227048ca932f137515862b08375277915864dc85db21f222ec43588b50bda1d8c1df872111661d4c2af91b9090615844dd8679277b0b844d150818b32071454d876327e6420456793338bbe4cca840c287038a4fcc1bb8abd05c20e1450a93b102864ef484086c3078e02440ed8e16a77b147c2f684bf0b9e4fd48f253b18a3e17b4a0b45618a32104c25d4287850e16442f08561284e26e49de89b08ac30a1c2c885e1284e26e40c293b121f2272445a88bd0e8203e4848860309e2139c4dd89bf0866077436e84830b9a1e9444d91b9079203342b081b0a84f071414354258d5a1c2a997c71f0bb61644988877f025e22f4997909109c649628cac9b9138626f44e087630bb617b428c871f265e04bc988919507761ab4a11c50723c94cbe2f6819f213e0eec2e784bb0efe101c99751d18b164742a04d0e12812427a889c59522252a9e14f824e95472a8c5538aa4a33b467425d54218a3a203aa0fd0410d71507602e80f0a7ab4f5436e850f0b7616f426c857d0f394f2e0c79058a343177c9e551018cf21d4a86bc51b101d107e38f85df0ea6440445284070d0a12ec9e585cf21ad020e739859f027e30d40c6818b083e009c04191a0a837147c25e54198ae6174aa0bd09f033e173c9c55415a7ea17b40d28f712813173c37c870aa73f1d040fc532d8bca140c9968730a67b17a499e44ad883612b49b8538b878e4cd636184bea61f176c5f8c59117e14af636f93f0a4731ec48f051918a4e1ec430650e989ce43a289bc6dd282144be61a934f027e010c0bc50a78b46179c7f3c7030c0d33261ed92bc993f0dd45064bd38812156a0abc15704a228fe2d185e70c0e1c0c51d48ab94ea0dbc506481586da25923adc36d150116ce3d88a3a8ab7162c2ee853a88bb026491c43398e8644da128c25114fa052c39b845d15b21784487890d1fce055c390836d1f8e2a6c2ad875b159e207c8fa88a3114a03e440a9011275e02449b18a59019e0f5c0d885b306711d6e3b585fb031e16942978c350bd604fc99d841b0cae0be439490d90e2247cc3ad8495012241543628d09017e1acc6648c9f062232da2adc25114fa2b647e38a9b031e0db4390873702ae178456d83db10ea4c3c2c586b311562b3a128c15702a611742d28ad91fce03f40d58721214e2a6c128872b0ab61d043f283e523e6469c52c86f10dba033c56380f709d2361a2adc251159e162c395845d02ae2b6439085e115b61ecc39a875f23ae28541ba90fb26de128c69542519fce11740ab85a502a6429c54d8ad90a5e30d409f933b0cae28fc8d58729142a1c443868375225e2b1c068825115b617ec1f291f317a60d041b2425189d212140c787210bc21cd43af93350ab613348c888450d92455452c825101214cd639093ab116e0f241dd83b2a14f2b6439085e12716290456d88b50bf61d0487f90a7159e14ac8dc8483090a077456350a78a5e4254897842d214e2b1a22ecfe7156213cc2ca8ad902ae1c8422e8a15281229f439b836d1f8e1d5499a8a9b114a2b3c0c79155115717ac09f80910eb70f140d3445d89e616541ba80730cf24e7c3ad8acf115630d47ff845ca8132b643908ab10b2a17840ab849528122b3c204853b1f6a22ec9d7941385ba0242a08c741281f0f948d354098bd6167c09f934f1fa650227f3cfe712ed50360c781a0a817194c211540982a60dec0bf53578b4a04fc20d933f186a10049ab540786ea2852a02c737241907e63f283e503f1500e1e382db06fd3f9e56c85e102ae1c847f3812f027e2b3c9e58fb5117650069d793ff85be02427f3cad9114e1c842f08ab10b2a3f9c54d818f1ce62b3c204853b1f6a22ec9d78091223b0f140cf4fe78b2a1c8487c93bd117629f4435939b142a0dd488e450d886614349a2425187c2094251fc15301320dec7f348a7947e1a3c453539b86f6442a9abcfe51ce546f61b3836d21da054c53e50e5986a17ac2cf813f26764c2c32b90e49ba73bfc6e983111c792be6390872315f1439e2f5859f26f5))))) (q (q (q (ReplayFast.packedGroup 6 0x47061ee914aa37b1c649bf935ea36f176c87c51998d0e18c28cac51f2715464629891c0a2b325bc2778aaca25f382472d8273197944a627b84eb12e544761de8a9ea203176c58450f1890e1372876c723271d43962eb937ca173175c29d50b1890e141425f50a38d1e11da842c487238541967908f3d04e23ad281cc4872685402e24391c49f8320ac4404501890e14048d14d798bf2498464fc6311fe242e262fc439113529466348e4504163a3a458c5cf034122b621c85828f1f17643c748a7827e05e243ac8730c051e2e7e6908a8efb15bc832475ba6461e7a3a9c65320f51d460c792e08ab70ddc1ba89a28993057426445579a1202dc1304519a062419c0a185568a1b41ac0f844c98a3a47942e7919c8953011c9754447904a2002220c12f22610a1e0229030835b075c0ea83ae812701149d64085868a1e7a040c085035a271c04084c915b10206042808115021cdc0a5828715a6162c29585f50bae024c55a935f0eb64e3c2208bf1088e228a049c08501022a0439b828715a6162c0d689c726be1d6c453812f23f102060428287035a271c28685a301262864569926715821774293919115c21cd40408ab5081219e49af84a8810317740a9809521da0d9c040450d835a02144e3828715b22b4c2eb858b0a322ad49af9399158217b41708a1918be22b4848850d24b6121c565451995a6175c0a9858b122a245c04a85a50a4a43b40bd836726be04bc09e81370a7e428c8f3868515c222942fd87530cee11fc23d91d9116215cc21a90b115963f94273811b158202d42f684150ab50a1e0d68085138e0a1c2ff84c9a4ce12660ab8ac0850f06b404289c715b2167c48a89170bd6020c99d935726f62b0438c8ab5225e054c2ec84f106ce0a1c54040858932146404244418b1614ac3a884a9114622b443090910882180a042c4c90b161c7c2ef8499035a02146bc89c928121d7c097930521e21ab47da870b1176173c58483bb23c9132624c84c90a33499c04244c9893206b44e09421010912660d680850932433c4de4459885e139422c4499810a17fc0ab444387d23f5a19dc14b07ae0cea20fc6530ca2153a20ec721271d06b60e281ad15b2107487087b1035a071456c841d204e166c5698515156a16640a385f515c21cd4a04812f26be0ddc221441d835a071456c816122b22b020d6c5990bea0214293841d0bca126420f875f0e6a1e2c8a581ad06ee1c7c2ef852b21f64dbc3aa84070d5a228c25c84830b69107e91c85150bca149c55b8377083e19e41708a1a8933021420e92390a4e203c2cc8ad50e6a0ddc43a83dd05b2295a20ec1c5010a149c4078a510e3e10746bc85190ebe40e43be441d838a0214293880f14a21c7c2cc81470bea10749b285190ebe1cd43c5914b0f1206b489486c70bbe14ac45188a510c216d424c842d0906132426c8ab88f17177c2cc8c9e883b07140428527101e29442ef859902c210743b18d790a321cd41ea878b193f2314463868510d64662528c15715751e0e3cf879d0dbe0fd23bec15714ed14660b08d7b158510768ac8a94882f0f4452f425187ba29420a6c4e701aa481a07dc1c51379021607d8251010a2af420e91bd0a3202542d2890f121a020c56785df0b1617b420f867708f611fc2038417082a15cc2bc8437086a43ec0a68fe50e6a122c56d855ba13a174a20ec0fb010a094455e890d121e020c567871f15621df420e812f23421a144528c5f0ab51df607d8ab1010a094455e8367121e24340418acf0bda147c20f86790ab70b8450a441da10a427a0fcc1db1c4903ee2c8808503561c840fc85ed083a156c097813d0f06063c9bb91e501224c4c1dd8fc1216a468498884e310be1a147da875d0ebe204c45288bb271e1df435684bf0916121c64f85a5012a046c805814d01f623c495e8918a01702542f68151116243b433b8367083d327e09782e1193e13ac62f8a10993f327c9d48a0c9f83063c8f283bb0bda4ddc09e841d0e56024439082e1142640c41ba81db2272397c7128ad50de650441bf4783883a1cac39082df282a0f0c048455b83f2427c0c793b08a1b424442e86030a76138c8db441d8bda30d49bf930b0106107491941f98e421644042855b025e04fc09e87830a1a42d48d084e30d0a3ed445288bb271e402c2d28095268a15fc2be90ed06ce479c7e08a7703f22b0a805c7211f822aac62f82e1141d3f0639094008a1b1c842ed85911576402c55785a5012a143456284e71f81402e39085db0b2213c47e0c60310de4044a004c5f86ea44023c1c7210bb61e0c8d08fb5117643e4a008a948f07176c2c88a99157643e445e90910c06138c27884e7155e2b142d280952721156e04288a7010a1644390855b18be14ac0c78e73223a02441e185db0bea1e0c5558fc114ee1cdc1b6814b271e2fc487d88a3088221827e0c7210bb64e6c50783750cf244e43a98ac3115a1dac7e083e521221e9492d86dd15711e0e88e809107861c842ed8591275e455c3c186b3117a22ec273885d10d62ab49c78a752736327c90692e70e661b74a074c5f831e39cc88e80910bb62aec9d788a7201622f22adc08518be43948ca88a70ab62a547e38a76a32b1c842ed939b272a156c54a8aab141e43e433c837526e9156e29587210bb616448ab8a9321f24f9445a88bd10de46e442e8603092e) (ReplayFast.packedGroup 6 0x17ac0c79032a913127c086897ea90f1a04904807ca90b0be436246839f821a0a932d34f0849471e15a941c8a13168428491c7234548162ce80a2a2e345940d0514fa30617448be514181c64502464d14d0b05199e3338690909310bc27684d090231b248a744ab890a12aa2d8c7ad0b2213ac2d8926521fe212443688c90c0616ac99245b18b221cd42d885a91181159e24288110acd132e92d86c910da43fc82d91710995466e902919aa33f467c0c053578bda062486281a08107020c9ab934ea6ef17b49bb54838bda158426044678b06119c0c0530b8c724c2a7d3c1950ed60fac1da4ec7821603026f5cec71bd6084c5284ec783b20864528493f83e224fc33e4c7f98fe3e9c2288f8e984f3b1c2288c26a903086471fc4511c7d32c60188cb0a8ff3dbc76082991d1151f61f980ef0f4a17342e884e10afe0702906d20d1f661c542e9518d82a246324d4c72306ee26a2a3dc3051e1951e600c801f01e951de34b80ad0192414c125547582f608dc0be48bf8a660bfa1e6c3cd117d51ce1f99036940325040ab897093ff02d407a49fd93fe280439289fc93ff1c8439189fe80f3189c1804005800a20c43e78078a047408c064547188a249ea493c5fb124d51be0c488db11b23f92a36c151183551ae40a8978a8d3128c93d499193221c8c4ba4465a6be2b743928ad0887b119402c843c949b293c4f183cd1499519e0a9814f07e9519639a881ea8c71f949ba8e110f3951867908e3704123a229f6d3ed0e9e1d2c7b253ed9ee21d347b34dc7842a083c6f4489f9b8e227c9f6545f845a05e2705c3251c155176187939a9dc73b8c184831f1c193b8e70b83131dc5516e117904ca767009c0cb93b28daf1b5c8d15459805a18dc2288539081e3f04340545382e2514a863c02f251e431c7d85457831e0e8c6845439845650e2a2ac28919bd514e01f823702264f121a0d3d706960d02a28c39b05fd45ae320827924dd43c636480d322d61e22425c227253d1fa617387e922290e4e3b183c107251fb63dd85d1230516be2fa884710961ef43f685ae9ffb3ff431845038a0643c2a27c0630401513639b91fca89714cc2c148bf8ec60b9c1df88bea893168c87544cf899e21b2a23c3e3206d51160ad8fbc811305440448fe2a88715643f080f49f1b3e343d252df82b606ea432c3ff10c926063b583c68fd71fac41649518a6214cc2e385c925bd24f649e895100ea01bc4c0493d927a2732a20c64d08514a4634b9290a87f1274226840ca87b168c306543b898e13e2030c5710696018219cc1530b4a0ce2a1cc28903c150de056824d8d2e0932030c481040601842c15435a636243aa13c473284d50ce52e8a590f5e296a974d2e912ed50c62768ac6a85f0054006809e9def05c40cf4db9a8623bdca178325061636e2a18d431286638d418a8e0ca8670c341938e12a86336646ce830f1b4550be77b8db30626373a77bc32906460c4477b542d898e261a701c015001a026a66ace0319aa09ec1388ca6a85702bc21580d90fba2022a14c5d10381291636e90d91489509e3268690a84b168430253c78bbe4f1a994c51d099247940cf85cf008e12ea264d421099114462889328811b167c9ab80830119506609f909aa82f505c18e83111de1505e6e483051b754b964ce92e513855056a0a94171b4a0c3470a541786460c2c6dd54159c6e37441888ef8a81f31542288f54a813005c00e80f4a807128c93a4859877e2162987c7af261d5006833907f0c9e11f29f9c0b304c94c3e390930ea7cb0fac0ca91771fae160493581c0a7a722f484892ec83cb01040f25379816609720a0c59f02824de29dec71105f54cd62f684870a0a4cd29dbc04d005603fc03d53b58c6a198c94653b18c7221f4206882b0ff54c7e98f8f8ca7531a9c131539ba736384c77b83171ddd4e6e9cd8e35060a3c7a9cdc303061638929ccc5fd031246429c8d20d17114df609e819e899f43fc82d84ce855307ac154443b89b2137421d80f0a6b70054100532f85060e6c99782ff003a4d6a6cdcd9b062a38929bdc189037928de3fe8a36a6eb1a9c12f536f9bc63d0c18e8e5ea6cb14bc299872e86771cdc1b7833aa68b1d043d244cf89a2133c2b19170a6871f943a082650d4e1e72994c0e5265216ec2df84db267f15fc0dc45af8b5e06c299dc76b0f394bae32587f30d211ee61a292ea817b0ffc3fd87ff10561ee43e6840d017a01ea997c00f001a0e6c14182630c4e0bfa991c18f05ed4c46015863509464c2e228840ca60b0a149db52eb8592087c0fe52e791de0bec00b86230409371e6de8dc7064a366a354c6a904c147f62c891fca3f30db48fc52bd8dde1e72940cab50f562ada930c01504c9135e2e784d693a3161c4e850b98b0e42e2519c73d146514f62c4853ca153169499f419183224a021a1c6a927a50afe1a782bf074a0d0c8548264849306a4124522382aa488a8fcc58b23f144962729124909b00c4426519ba3361e8a919c4890d55299e06880cf14cd479e36e91e6a34f1b0c28b84be83db07b461e4a2187d2469a42cc5db0b0e21624a8c95100e22882918c64f096d1e063af8780a41b14d429982fca327464c9b851f195be1eac56e51e78bf2121c28294190e6143962c890e4a3b30ddc1b689b0a38b3cac2288f36a3331a2c8cc4c5d81fe31728e1c3d114dd)) (q (ReplayFast.packedGroup 6 0x326a2d4c64124f112ae27484aa89a30b1c4ef44cb82b64f821f3c6e328f903ce4e78932804b055c4944013804a004c0d58913120a18b4010861d00360f9c48b890f205a37c43b587271212246c38f87a92096055c07988d11206034428d94491b0e235427688fe87cf244c98d801301024bc2012c5a911ed004e2d488f707ce132c46d8df1032a004c01285e71ff1132e46d85fd029e132c26883e70b461b4a1f3c3e7121d134646d88230997236c1f385a911f216cc2f38625029e17f42d193590c5a1d143038189029e17f42d193590042006c0dd81b907da0d2407a8115220d0f9e46d85a911ee4124489890509a20f9c48d8735122e176c98485710b3a23fc265933911d91b4e63693ea87cf244c378862d0c3a1c9c2ff84d10f66412448489170e3e1b4c47683e7240240dc78546f189a2246a369c9050c52189414986c90dca3eba268c1952092100420183eb0ed61b4c2ea90bb037a15c42c080cd22f2426436386f10dd611dc4ab89130b2213444908874923f31a484c44d1920a248490384d1085e247a824c5a90f4e23dc97b8fc5a2f231a62c090ba90e7139c2ec855d0ac6180c439904898c31004202851d0bca12ea4abc76b0bf61014298818f12ad273e38f892c92571cd42c887650f5a4e72119c23327b923560ae88d491e7167491648e38e3e43c246ac4010026100c00d85a12146148447947718b4a249a348ce5b1a4e09ac76e45a9920a100400986250c3a006c48985a911c6235446887710f4e273c47f809f0d2213b433c807318d23184a1a851b247e24aa4e7c77111aa16a43d394350802004c201801b0b421484a1e88f3813611e23b8c8f311aa234448989050ee2243c27789cf12363c2c981886d20b641741e490369e173c2c46849cf8ee2243c46a88d11e16235447980210036053ca3992fc8ee31dc446a94d111a11dc63b888f391aa234448988db11e6071c7e2890e91e7236c46a88d1299a1e9c46a930711a123562d488f3121e444c3d888e31226100400986250c3a006c4e7852321c248fc46a88ff0d220284495867900ea3182889c91311e6243c3b888db2097528404048f39226241447992f72282445c1c391132095450627394d2a2271764481818925f5412e489891b0e6a1d9497b859111820f3c1e9914091e716a4482891311e6236c98d808091e7444c47f925311aa23fc489931b11e624242ce930891e74c4c42b890311e6139c825511391c6244c275891726364964438886b2226215c479514191e64504476530388024bb461a8908939f149ca1e45a98b5223444828401139e23fc981890f2732534e9898902a733149c48984010c5a187424a84e5122e203c484892b0e4e1c7c7c15303a626240c20089cf11fe17642759302a0974bb4438886b2096245a88bc08111b543c63bf9011222d16a64898387120a4e642d490f11f8a1e9c983c1c314762352878c5e70bee004c298801b28de4c1a7e2c5ff02ae240c0e1851b289223522d4c91312361cd448792f7123616a47e28f0a8b5313bc3b288ff29aa16a487894d2a9ab132ca69c2d711d9428e200840321454e669cc94d1121d428e2d08521214553463d88a3b11aa03f40098021003653440e188db13c215bc2b880a501ea06e2a68c1c328dd4e6648284ef27323c2c7e288ff2607245c48987af26054e662ed8916a2af056c0df4f0b839223526cdc58722ad08d611a8f0b06120c4c6cd52fb8bfa14c49cc4cd5a5f63352705d39b299e382c77154cfa7360c6c771502583364092a66c1c7121d46e62f0852b081216248dc883b10aa1294a65c7730a754e662f693068ee30e1c314862d0ee2179c9cc52fd81ea3fda8c8cfff08b140b62fb85e7031e4642369c5fd032a464211acf0b25fa0c1c1888e2483cb08d40f245c38b92170c2c146b78d2a190435b902d24f11b466558ccb04da33ba308c6d10c221b4a57ed4cb23e22bf2a65cae10f5e2b6aa64c28920dd531e679874f1a3d531615a9014a987209440554958d2a5252a60c11108a601faa5fc63708a200eaa5ec4a31a09529e32c9012a7ab09f474b53ad84624eb29e9c5db27a643da876c58b21d94446a5381a0899b10bc204848508b2444426649d18e4a27429d5c7a9275547b60c491e4a11347b4130862705f90b9e1e7873905cd3f2e1ec878e90333f2c7e9809a86bf1ec49ea42e7a22a231c40c814905ce4222179c73d05e60d7a8fcc7230e6e47e2a5dc14f267150162c5871f280952e61f893c0a45f1d3c3a58d8ea0f348bc3ab4a37a0f228daa5bc2af26f1060e0c183b8a96b02d49f14e679cee379c1898e66a967379c1888e66a96305440c04eef85ce3bba763c0a91d8d4c2e018930aa95f371c60954ad8ba206ea892c409224952ae1a292b2a95300fc0a254a7808e10928d1c50b2345529632587272947188c3484519a0de1462a50c7a71071527e2509274a93b179c30541b5872a0bea06bc0d70fba1ffa058c1b50162526e21d80f6a9330adc94954978cc219fc43f906b053221f23efc7df01b1525633284c701b21b3c3efc8250fbd42b62cf854e9333084c33184510c7e266443e403b807642b2a49c04f0cc6084c0f9416f80aa05bc04d49a7841a198c02889a6a92320c43e7807c927f198c49f548f846e05c41c24e9780823a5a4c9d3d9132552360218a30a917189c32883c70e5e) (q (ReplayFast.packedGroup 6 0x13c5b4803108a21a0443f888520d61f340f9836b00f9222e15d8287168519de15d8b430b9616e44458b650cee2db43279439034d19de59b82bb1686222c5b2822b205e2da429c831b0aee15a40bd85730ad20c6c33b847d16022da4228852f02c62732445c31b16022cdc01682bb168614bc2bb856906ce059c0bf888b040e08741178b5d16da013c33186370e9a51645b4904f087e521a445c31b1602059c15d8b4303a214bc8178b690a722694396c20f04362d745b6864f0cd6222a18dc2bb1686337c15d8b43045a25440498b730e5a2d94144831b16cd254615d8b430b9616e44a88b370e5a2d9415d8b43008208b42978e97259640bc32c8b6d16d22dcc29c874d145a08445ae934715f91cb615d8b4319be0aec5a1872d0b9616e44a8c289034d1cb6020852f0a6a05c40a246ab80861d4a324c63b041a14c6331867e8347172c0d142bba5f62d9415d8aed260512e621f80a28577171c2b985b90ad22c043968a4916d614c4598810705761aac324864d16de12e45b48479093a11344bf46ab8e5a2c04355820b16ba19ac0e9888b8dee1bbc4a846ab857629245b58b010a622cc4083804d0ae6171c26d92fb16ca1cb411c888b005e4bc44a789530fea13ac64642bb85be0aea298ca4916d61cb4580802f10862d74105804f25e21fd43e6853101fa01dc03d8163087e113459b8b69008e4672298cb010e5a210c5ae820b005e4bc43f7906b1fce1fdc3e187f521a229245b582bb04ce17242e385330a6214bc2b986f70dde2dbc5b884d90d5619047fc92ab28f246645b4849520352926380872d96da1cb45248b008e5b2c04017821925e21fdc43487f50f9a18ec97d8b6516ea2dac39686f516e11cb697d8b65160200bc31d821925e21fd43e687f710d22dd45b586610e061cb25bac45300f601340278b3116ba088ca62865f0cfd222e4458b008e5b2dd4299852f0cfe184c2288b7316d2195c396488b805e47245b7864126262db410c92f10fee1f0c434888b0de61c0c5b88b6b0cc24a32445d31316da47245b782bb04ce14bc2dc856916ea181437a8b7111161dcc98353138b7215a437f87010c094bc615d826725e23ec27f3c293057a0ad45b8928516b929260858b168577292415d85b90ad23f9a57ec5310a6a074c02b80270b96171c04d811301752bb6297853502e252a2524c2bb0dfe2db4524931b26722dac3d98b6f05761bcc5b8869515fa4c4c32285c90aea1e143d2933d15da1fbc3fb886710d21b2c275867ea67b4bec5b285c90aea081c106821916ba2c049a8834525414ce638182baa6371be415d51f182e2028a524c2bb0df2292257ec6610de62dc2576d16b162d29265b782bb0b8e16e43818b6b162e12fc13c84a114910aee5ba931b057628be57e91f115ad0aee97d8b6526260aec2e485750f3e1e745ba86e90dde0b845b78b6d05961dcc3a48a2f041a2d7215dc5c90aea1e743cf82bb16ea15cc2b482e30dd21bd4377823716de2dac5b68b0108fe1dcc3a4845315d94c6e2dc8569221d28ce2288a32a39316e42b486f923914c4e5b9852f0e554c1e3958b72a607172c2dc81a0a5f714cc18b831d063e0c145b38b3716e62d8c9ec91b716de2c5c13c92f7878a0242979c5cb0b720692497c5330a6a24ba8cec5c70a5e16e48ce8424a5e318cc322936516e54b9e2b493be876310341d884f8a53b17b425f484f820e213a851c1032145213e24e884ea5071994944927d888e1b3a929c4c7244b4a243ff87dd01b14876330802f0432114c903d21d1f61480610b9274a37f0c7ca3d4baf89462eba8dbc65126c9463e2508bb2900b14bc4024afd95fa1eb43d48ad8a2d3227c1ca8234a1bf162486f51418bda46723cdc57d0f361362771cee31a1e3e142508f8aa2271134a4444d58bf215cc26a85d29dc73b8c7cc849f1a4d3b8e24e84a31a31373e05980f09b4733ac8898cee946b0fd49aa83fa913f227c6d18a351b3a0c7c6e74e0b9c163b8c9cd5113893a33a2705d45d1c15368e44f8a35062e0c6c6d151018cca431a87dd0e109a1417e34c829920bd43de34c8299015a417e942905f049543861d492f2a19700ac086807aa14701448514905844a2412427cff9089a407c427943aa1470a94054949485930d3c16492e6947b065451e50618bb616448308e2497a71c7c5e9440f88a2103a030c58100c1412e14f942a946700c49d841cb8bbe28ca01ec03d03954126015929c89571784255502d8e82518a7fcc63f287d3ebe3d791b69b370db4a2644c98bca1322658c5d91b350b2e16594aa836b0cf40da46d780ce32c2246c48d0dad00ee321803a9c4b1ea48b44af38e1a2bca26bc5c709ad361e02093ac906b02e441a46a981721aa264dd18f002531a616090150c4249f2519c58b21f5277e2cc91be8ef706643bd49cf8f5644024abc5df21ed025e04b92249093173c99e47898f12432c42449338eda28ca490c16700f9246e2f685eb20f5116e05690228397191c22d81ca920b015ca4c48f9824e15140238144859b0b3494148f78c823ec2476c39d173245aa1cec0350942040c062412b873a04ac7f948db9c4e387c3a48e2491ab387c1098de691a30c4418a8e5e90eb038c9bc46f18bfa174c2bb81ba8dc70754006802101663fba369c1e120621864006826283274de412e81930379189664e8ca10612) (ReplayFast.packedGroup 6 0x4f8671883051de94f3e7198d0104d63afa64fc6b322a1154e2cf8c9f0aa54f369e6894900ea25ba9e6c07100de28329dfc16106ee3eea538c3d307b229c2533c50b14ce4e9a9a0c6c909d2034c9a053b58e3e19e487853b181a62a2a9d6c1e518a9111e0f884470d9926d624e884c936726cc20489b4a18f082c86347e98eca1fa28a9d11b22a54e7631a92aa991b0fc4646467784da19da427c031109d103e31c840e91db02a447650618f5e41821cec27907394c7e1b394ce80c315dc03050ef84264ed27fcc76b263d2c5e0178b169687128c5a147b980623fe22e0c05d0f711236285848c89af170426b42bd857a045c87740bd805602f2233c5a508cd4e6e2ef9404a733084ca4b5333878a515a3f4c3cf0fd135ee0b08d7a873b02a41ce49a78c76269a978c65129094aa614f92a88163173c0584deb80ce37aa941c453290145be2c69332935304cc4d448798cc221e23a1c74314cd327e38889a494cf15f439e916e93f7131c1529282833306642458c9e93cb299c4f280d313f522b62fc874311592a2e2428a8a8807100c20292f0a6df3c74755829f1ac14d6620984bca2c348fc4ba4f2388c6027a772cf231c320c4c7724ffd872a294a545c4e522c11b9616186e4903314bc40c4609a8121822531c6f51ebd03967f88ffc81bb03740724a2994c62a2c0f58a28a6a3335404848c39fd6230a266c58909ca13329a3c4091ea911762d2845ca67f3d5c716820d1cfd4b7e2c187fd289d0fb61f692de95f71c9457d52ef84c200340f150cd80a62cda1f3c74107e24bba0dfc3f3037e483c00990cc837f0fcc1f380ef0b0206fa98dc56f0ae24c6a8b3d16721314cf61f58fd6a6731e8c3d0858128514c9e8bc916787d616048b3531f87d606541dc531ba95a1e7a989c45322854c1e1f5921687670ecc26c4fcb89e6001a515c7391f950ece2e685cf07651d6e515875a8cdb1a9433686e4a5f70c641938a42a5e3138400952e5a7ca3e9a94ccad30f5e2b425b1c76b032a17f41f5917916c63f5a5b8c09516e14a363648788a4470f24a225221a442488c717827b1969488e13b827919f9488668d8e4f04ea3d82608c20d182128de1a6834b146d317e1ee80d51021135602f85730ba613544ff46db8db6317a895d12b17fd470e0eb81d11b71463e1068e708e2f315471b82191ecd136e6828f6d04e63b02072c0e50a261c5c8e1918f1fee15fc26d85cf0b76068490ac03f0235482e1398c40a39328bc4ee4da7a966369a8cec6dd2339470e8ce81d503a2039416f82e10dd23fdc0ad814f06fa45745b2c0910da32d9475886d104d638828cec0e50a26137444d85cf267d463e072802724464c9c90a515d8ab63eea778ca17142a1eb450d4b6796ce3bc470a831f1e25453e30d94a296cf2d9c71383131e85450e027866324151c5e2028716a26716ec2df80baa237100c20284d90025437e3558476a1a7177486f47178806136c00942f58c5e1cf401382f50e2d136e28984daa19b447c7f7509784ba4de405b81b8a11741e42a74677815a19dc8b549dda82e27746d24b4586122d127f3d36f1b93372418f83211b4937266e483291c4d36fe7918dbf06523862735c041206132363a0815b06c6453c16681be97731ff495143b5875e43341da4baf8b7a4f3a5bac6170c4248825b9c5cd0f321382410c82110bd2dc62d2909696df037c0c491328b5716ac7354b6d829e05ea5b5c7350e3e446c8e84b6999c638541358ea896cf0c141848e5e947b4b9451e81c9038627ca476c27911d929365268b6707960f5c4f44b67a386279a5b2c6d104e609e46fc4b638aea4c7a5aec15b07da450a51ed2e512ee07144a044d387d628f2163c2c700a6134c08a8b36968718fc01b840c966f02cc07a4b318dde1bd423f47a58f4a1bcc3cf4b178c7608647d84b018d320a641254afd84260a643fcc02b0ff12bb6814819e9493024c0cf49d59a32042c638428f8caa0a3c25b45938b9a16f48ae86068a83164c2a085870b1a2752516cc5318aa1dcc6274a0b9e92282c77c4a2b8ece1da4845922094170e3c76049dd9c4e0c1c70a49219242304a4e6c00f013d24864908e80934b167c9134951852e0a7c7424921843237a245fc535117d0c361868baf17710b161629378911711b48af472da83e032a1edca0b14560f6c4ee42cb967e2efc29c8bb2843f087c1654677a1a64ae218dc52f0ae615a43a9940b008611fa186c49f231d0aee94c880883e706040a2402d85762d0c2998535005a0a245b381f304562d9418682ff06062d8a186c31b16020aec5a181f3043a2d74027822f16da00b41038b1700560a2c5b782890b961724299852f0a6a0edc08582fd065a41dc3fd87ff10561f34988807b16d210fc82741f385762d0c01682890b961724299853503e60c3417f82fd067a0ed2186c2bb168600b41448b6716c60aec5a1830d061e2cdc0498b7283e70aec5a1802d05162dbc1448b6703e62dcc3bc8a1905762d0c5b2831b1602074439641f385762d0c01682890b9616e404981a6805b0aec5a1867720de0c6c58082bb168619dc3e28b37005a081c10e822b045e2d745b28b6d009e198c4458b6908a224843e3906b03e60cb419881e716c5222e15d8feb168519de18d82bb16862dcc33b888b040e0874115822f16ba2d945b686370e9a4f345b686631602)))) (q (q (ReplayFast.packedGroup 6 0x3ec43778716807b0b1c01e90411eda499632a90d185163a5a820c2c7007a02ac21f8d05230e41047af84751ece43441338cdea1a32d0c868888f273a1bd47b75041a082099c1398e9725963b0430c8f67048e35dc811c0a9204541065a190d1111e18fc20692ab015a02a47b78ec11aee2eae13e926a858f3414055803d058e3db471b83cb175609ac76092770dee35dc7b387bd2047040c2c74bab9a0a02ac01e82c71eda0f2c71b8647087e103424f87bc95c70aec215440d806e408c20642c79c6e00dc21f9187168609e48688831111e1f6406580c9015a02a47608d77058e291e0878f5e858f11d41638f67273a3dba01ec0ab007a291c37d828b080e516c23d4a47807a31546828037015610fc7b6863f09462d0c8688831110a1f64495826704e63b043f18e89148e3d9c298c2130a61291e327822f12ff078c4acc045033d24ae08580ca807b315468280ab087e38dc323803d1eda0f2c48ec72d0f7b1bec7af472d821a127c93d403d9c6e315401b84a3168609e401e88310e2e082c3ec8e891d8e210c6bb449b822a027a055cd050156126c37b86fb07963d9c7af948d1eaa163c07e80ab1a0a126c37d8f5f26821bdc7b383cb0dd2025c01b858f089618e408184ef081a35dc571883124ee1ef43ec8ec11c6e09ac064449b8156341404b85ff1eda126c7af81190e021bd42948f671ede1a543de8e3704f21cb47aa804324ca2046a0980a28f7b08b4020809f00b2014c27085618b761582396cd052806085c1038f210d6b3bdc051449b9eda138c9a0849b01fa0b7c0898d7701521ad47b38705120a3a242c78f5520a238dc10688ec8b1f112c2c746b58dde2a349658f6f1eaa38dc01b863f04f2061a24dd3411eda126c7b3810f12fe112c7aa90510086499471b80a304f20b744ac449ba6821bbc5468f6f1eaa00dc31f810f030e099c13c92cb1c6d061e0659041255502ae6828ba9175a31540558f6d0dee1bec1e58f671ebe114c086849b05be0b642c78f5520a2502c5188e37012217ac006826b030d163e24f863924f5126e62a86fb1ebe043437b8f6708a61ba47b78ba9175a25fc24f88111eaa17ac8288a311c6e1c5c00692711296099c13582d7030f22a476040ab98aa025c2ff872d1ebe1c0437a8f671ede02ac262852901fa0b7c08b8d77015204847aa90512671048631a84a328e102ae34a8f670cc218d462a8097174e2eac35a8f5520a238dc38b82790b5249d435b92710fde1fd43fb85d9093649642c7844910ce21a443688710d961b3c33e905b0e6a1d7c49591c10f7a16d409080ab030d1ad634a86610c6a00ac25184512622247441490d110ca219c44788850d961ad433f867b0e6a176c10d871b17e11cb608684a10e5a25fc16f82e1148e287413c82731c6e3b043f18e890426516c7b3472d894204340158453089a3d9c7aa86ef20a23dbc71b869504f2190439643cb815a02a41e58ec0a683128424f8f6d291a3d5299cce3704f202428c3c4a109463d7c2368f54a24750f40515077841a3d9a576c33320ed29c614381a6927b3b041398d0484a327ac1288ab6812f025c9fd893c94db29f452c81eb142924f6a44809718da24f2531c43f0a5124f6a448097157a063c56b893d206e416441183c9159e2b6c2ee8ad90ebe452c63589b6927b2b5c53e89c306e25202408c4a1093e5162399c287033d0f2e93b8d7684830fcc36f9338814b14e449e4097a8ae06248c580a505b2515c052809702b61fb49cb8ff714b22b6c54d8ac70d923dbc2688ec105be090204bc09705c2528204bcbf31fee15c42bf8a5914e229f404b91231429029605282d3157a25dc04880bf1a090296a2b80a50796296456d8abd153625dc1e987650e66270c4088a631562525c03884f305ba31547af8091296e08b437d8cd4902303345638a6d2682158c4084a6392ee142c576473387a61d940c49059159e2b5c2ee905d118a40444db8ad88797515c052918707950296a2b80a529721b744bb8abd158e13a453140a5a8ae51e4a3980a50e66270c55e8a9b14fa2b5c56c83710b324e0a963d2c70cf52bb65368f5e8c5307549f9862915d92dce36e8b730f39448e0fe9122a8f325dc54d947929420b749bc9494a94329f452c92b122462852a3ccd77020234128c4c5bf0b7a0fcc8c45347a81e3d9a8c4d1890f3d2aa6a3c8f54951f1a9c9f94a71957a24344878ab104924f7c9a343cb87ee3d241e58a7114b129b60878d0487972aa454783cb14d9526649d89bb00e6268a956d499255a033c06a8972a93325044f780d313c5525e05193cd18a952561208ec0a8af522451d9149247e4f7c7aa9457257d090652c824101215226a3189f2a90f0b5c1bf5457a90a070ca43945712f1521e0ab808112e152164de815713894d1e9a38acea9030e04790547d84d63412a3dc9051d1151e6a5e8f6ca8c72af40ab8ad6a8bb26f40e18970a8b33db4a058f54a8af148c91f93df1eaa2acc55f840915a11e062f0878091c71cd43af88e2a89f2a7404089e8a89b2b7404089f6a87f02044ce52bfa57e27b2a1dc9c10e3e27125b5c75f15322dac54e542b99ca385c1358eaaa8533394a0bce1704f23c6aa02c75f22dd4fae7359031008a05e2461d06f118640c2978cc6b11cd42b667992f119dd0cae0ed8375065541e62cf8feb20f242b2893d12717a5) (ReplayFast.packedGroup 6 0x2fbc18a8c30927b1cec3ce491da79a268a3fad1ab0f391fae4bd89790f5e25da3f3d2a714b9148e291915e8e2f1acc4cb47098cc2199474046ab8bda22a2213c64124e616a21e5c43f084d087e160941c814f199493e9284807b029c374803d092a3db41e58f670c6a34143558709040e087c62a8717097a196c81793d527ba099c8218ec0843f1c2410386ab007a029c7b683cb1ece341424a802b0426086c7448f21059a1f8c10f8d771d823d24139903520a64a42384c6ab007a029c7b683cb1ece18d424a870918aa241411680411d12198c37a84bd0cb640bc9ea82671d821a5c3f586b91aee223408980531106027c21f867e8e133db41e58f671a0a18d401587091d121c5c7af87b7821a4c4a38bc6f5014d1c260538f6d07963d9c68286ab043a0b343f18d771d8202bc07f812124111aae1e58f67014e38dc3558717041a51ea355c03d014e3db4682803504f212548b587f50fae032c37a8a4687971bbc05342a3805e49e43fa87cd009e061e0889286814f00f424a8f6f030e029c9328c550fce3d9c1518e89042634141e5802b0d5635dc93b947f14664a147aa87fb096a1f4c7af810d01851aae01580ff16650a8e3f38f67030e029c9328c55051608748178d051eaa503c1e586391239029e0c38e37014e0a8c6bb927724910a8e71b87e71ece0a8c744820d030e3dbc01e849525121fec3e98d05079600d43db42a39c6e029c92482a3030e00f41559063016e4792064c04d020e0362053ce37007a12543f38f670c76029c76080c91d120834682824ba09a2e6493740c9830e032462a8f6f0d320a8c01e8495044a280c10b8f211a0a0f2c82687d1208e10ac1258d7705260a7435592b0819300f424a8b17127a1fd2053ce370fce3d9c31d82a3030e3dbc93b8d77014e3a2410692890ff61fc49378d04814f38dc7b3863b007a12545d48bad0e120aac8318d05002a003400e80a7006a03243ea902b1f62081c38b8217040207f47908671067e0d2c96f941502ee4c8a49ec7d7215d1f9e37b81868547061c361803c830f061c151826719be1f9a151c18704ce3dbc7b68fc1054624f22f4c45327310a8e62a8f6d007a12543f18e8928b63d9c31a82130546341401585e9270635dc07f80a9166517a601582130bd212cc8278f5f087e04348a1538397522eb49654fc1830e1f9e7b68e370a0309e468242a398aa3f047aa41879ede3db401e8495030e3d9c9ce8889111a411c80f8501054631549c18e890fce3b0458080ad1a091f9e11693d504fa196432d8f711eaa1f9c1438dd0a70701041168ba9175a1f8c02b8ec1085635dc08994c5056a4f1404f92a102a616943fe42a38a023dbc01e8495273a223c3eb888d203e220c444906b17522eb49858f5527063a2410990ef10fa4a247af829328fe0a8c6bb84af096609f47a490e126f14e0e01e84950fc63b0468280ad00560322280cf6f007a12549ce888f0fae38dc2808ec1215f3414826c035215d140601e8495273a22348158e37111e1f5c34a85011d1208348b58d048a0338dc58b8c55007a125411282ab2542341401a92750192085c0548f211aee0cfca299414830f3db40c393ad1a0a3dbc01e849500561404117827d2099061e7b68f6f007a125471b8d05006a061c280cec1015a03243e8904708564ae46bb884328fd061e01e8f6f1eda061c62a8d0520323a242808d7721464e0a280c23b0226014c1578b370a02027c3809172a03308ec33582ab254524ae80c92aa830f38dc3208f6f1a0a24ac0c38e88925700bc01e8495041649e43fa87d71255061e71b802f0c8200f424a88431aee03fc0c353838e023d7a599d2891666030a9a0c635273a061c44780030fae031a904d0671ea9434613390308937014c24d4fc1a81e4c2c7e0928aa16f00bc94d8b16a08318fca344a63898a298a810c63b0cc6192443f888120d61fc40f880011f611ef6904928a8d570d147a442c7869a160a055c7f710d24a2a04bcfeb08f500f601e8f55058e194c3de90d1007a3d5416386531a0a38dc04b826704d640847604097807a3d543de8a8d1ece02ac2368f5f058e1aac2f580430802025c31d8d05006a0f2c82087d520563ec41068e8903a6015c85b5041818213d406447bd807a3d543de82c705163faa3dec2c70156341462a843f2682410408687bca68338dc62a826b0dd23b047b792770dee35dc7b387170c7619848c3d3b7241219fa820cd05079638dc01580c10faa40ac58b86f71ecd0b1e01e8f55015610fc6828f6d058e11c42368043151a461c820822d20cd410e05686971ba21ae40199042a0833d9c7b68f5f1a0a38dc99c8e8917522eb48208d770226089415a94c525624f140a987fca6730834324921b22d5410613c80350c6a040c4768187041a51ec7b742c79eda02ac01e8f551a0a0b1c82090cb84ce3faa820c03d1eaa341405582c70cb6012448d8c55087e2ea45d690411ebe11ac7b38635219635dc37a8f6f25963b049cc8e89043a419a965c27d055e02cc45450cb807a3d5432d80491a0a00ac055843f1d8e1f543e593b7040e41fa820c03d1eaa341405582c70cb6012462a802b087e043425080cb0faa1f2c83f8207043a432c0278e88858f38dc13c843f058e3d7c2358f670e2e1bd49388f6e858f38dc13c864118aa00ac08684a1030e032c7b787d52056)) (q (ReplayFast.packedGroup 6 0x311e150829b1cc52ebe5778e0d060e3672577c305063a36ca514cd6b1cf60a5c75b42b385662a22501c2a705363afa479c8f31c5e2ffc10d8e1691e723cc10a821718990dce2ad8373138923ce78c821918751e5e7b18ebb053e35c2240c1050212001a159c211041a385a0fac10102162f7a058cd01199a0a7c645406583ea00f415980b1043a0b741708481145e0b74354822f0e0a0b8410e822d03a217ec38b8897286a15bc2c0857d0f2e23cc27080650a5211f402488e51fca2012479c897045608b4a5b933d0f371df451e4481812250cc3f58b33017e11e66808cc105323332058c2b303ea00f423c80b1145d0b165b982c525ba3a0a058c2df04fa074424087010c9e446c91d943315de02c451492d081631faca1989510162067c0d28045021e2ccc48d879119fd120638290430bf60b7c13e844728661fac4798ae70f3628a495093d70902466c294806f0b4a26f42348a0294532ebc9aa4a038bf64f5c24085290b4a0e0c98c900f13891e6e514879b256123ce3f5844712a2067c02280931666419c7a98a03093623cc2324b33957a2afc3d78ac094070b14599810b198111e639981f487df127c67f42b383ea00f41598a2e858b2dcc59982131ec2128c67e42b385a60b5c16282b308f10c063d080b7262d0b1686483ef05a60b5c01e82d9088e280c1208a3d28b6337c8179031186a003c022913b0f3a1cec18091fb0589280e15c84798f420a1c89d42c594060b141098f651b960c5477942c59d0e36a418a8e6883eb00f423c829103ea0b1412a8a2e8c5318a410c8c5117be0a9c62346299c6634dc1538e2884ab0b7416f862904aa4d0c3cdd29126a9095644981fd03fe095499d8617249918a6314879a92434274490479b888e50cc3f5879b1a8e0404660479b8f3608347b182a51ae118a622387eb033e18a484e8cc10216304a314c0b327c6014c01f93c5267a18a25bac7291c150b161628a2e8e7f201439746899ae6322c13c8d368ce309e467b43378d121e6c13c8b74858b0244589847924420a440fa86a90e0a410c8169433066e0b8444b856f0afa1cfc16284e1215e14a43468225040a11f4005801504c222a430c891a858b0a4438b86a9058a02cc338933d27c542be34484e10a5210fc3cd933916eb3da41528d72912f1e7499d93748e2f3f5c9ba87a08ce31fac0488b1324420a4412394b70d4e063c99e880524223efc91e87490216314a19bc291205a02441718119088e4c4c346889303fe19c499d41f585220a4c15782ad05560b4c16b82d9012248843468663088e08347188e331a6e32b4714869500a21e1c36688970f7e07d419683371c1a2dd45cc80bf0e2d2dd63ef87a1003a42ba346c68d1d05080e1f782b316ea080a9a8ce2f04da3aea84ed09d262708341098bfea5b718ec10c92db162d466e6118c51053e2f7a84ece2f189a082c7404b739e9a31241098e7c890312040ff873f16e52b9e82185fb27821e8c2b793d695133a046f482171ce128a695894b9238d1f7e86493a90f4111e6380847905be0b8416c82910d521f7c7b48f59145235cc5179433205a0a949688e82945338c467f809116260a444218113048e52dc7418c4f0c321a9c0c7819f041620143008445144a127c7a747df852211e416f809105b20b84380938315ce1a343ef9313173240b42239433157a28a40f587af15111f7e38082df01222b9c16c82910d522c4c12394b70c321a9c0c7819f100a18042228791157911e6380829103aa11e414982af055a0aac1698091213a3da47ac8cff1ae63d1c74181030152131c02887870fbe184284ed11b15ce4c4c5cc919b24761fac3458aea88f311e4148479b9c660a9469b468d998209e46f446899a020a94645429185224d4223cc7012236075423c80910d520b8c346868f0d1228bc3f5923b213a1e743cd8aeb26933d64573ce2d04f233ea23cc2dd08f233fc3808f59150f043c3f5447983aa1c0488d938315ce2a1c9d6800b00a6017c51793490d161a1c91d909d01621e740d2856f123611e29a4c7010fd602cc9a48aeb0ac210ea543d11b26262e643f5844728664edc0f58abd09de13dc572868b0d0e43f484e9355150d4ede66081031a8d4c4e3c884a1151a34046568bcf1916330434a931295cf1c049c18e2d1cfe50cc57493ad00a62b9c62553ad83aa446c59b80b301e24d243458687091a29145175349945e4cf49a493f2a7074b4494f8015268628ba3c8c7910942127467c5313841627ea4a8c9511d0a398c14f8d4695df3d6c75c829f053235bc4218e7e92a32bbc4a882991ae92bbe75f82a51aa12bae5758ae509ee13b45774ae99eb60a946b74121815203fc090467d8cc619f2573c20b088d047e08f800895cb2b9457387af15d14b762518cc0a54f201421452918b7a3b0a12fc26704bd4a1e7f59482919317f4464527da29a3fda0e0d14d038149ce50a81c713b549be00a8260910f40b4443403ba03e00ea924c97d241325ec3d48978a2bf201439550af875a1c5418046e58d4a19bc372505380824b72223ca1514321ebc50b40cb8cca111a063c0c70006032a826d1ed01ed410e2ba85c90f393f0683394828ccf199c5174bef805601ea1f7c3ef2781087e059821e97534a045584b9995822b0c3d58abc96672f3c62784a31891062e0c58144948f1a544fd4a0398a6) (q (ReplayFast.packedGroup 6 0xa2c10e9240810b1d040424097812e1e42058c0cb00ca02c4101833700ae0894482926525424a7c1718281088e50cc5178da90f2e2b9c10b834526dd0d2e30b86208407032c0e982b708060cdc02b8225040628ba19bc0b100ca1bec31487ea858f0d2c16340b185c2032c0328a4905be1bdc16c8091066e28bca1984470162311c1ab40b19ad602c46d48c1b04d608646a8919b14064a841a28c489b672a1c55e46218c421b126d4cda91c65306e3cb936f0436085c8cd8c1b279e36a669b829f1bf50a1634f82850caa4bba1f7c3ef179d2a1e54384f109ce2ab2207c031081d308e27484f5158d2926374806492ff02a485b488392fe043c441498b825223ba4bfccfb0216312a3c8cf57189611447a543ef984609ac5ff40cb80ca1ba406542c5801a4c12065ca2f00ca032c1ab865505890d5e93b84030d3e075486c923b26760d5a162c3ef00ca032c51782810dee0b64170902d058a111a1f7c97f0196019493b8403050228bc34f81d50df60b5c3549433112e13741f7856f0afa43649fc879092ff0194065828105c61bdc4bf8446813b005404e497f8196019493b898b149111e61459240866f490403240cb866e0194065828b05c2490219bc0650df625fc16b943308f20cda4bfc06501960a2c32a897e950f2ac42728ac68197032c1708a869b3b15dc0bf40238022008c0a24a878196019416e82d70df602449238479a8662a1c23c4d6b9c5e33f41358eba989338a475b826b19ed254627a8a0e8197032c22380650dee24841599453033d032e4a880cb286529266d98d468197019437b86fb05b2032c6a38d371ade35c41068a1514922522065c2d900ca1bec37b898b12a228544a48a491cfe38b475c8f5700a218ec49f87ad1eb61a640654a4989ea13bc50790851421262e16c80650df61bdc99f8a49098e36a415989210c02262c0cf90fd23e129267428f63041a38ca49ec161149118a649e86288cdf19bc9ad91ca988f185c30c926f04010ce6020805720a60ce404f4c1b843a3a5c30b92a297df0a9434a80ca975716a40278b5296e71e7491990d88d071144341930a95d33ae49288cfa95cb16a490d90ee951318d4028874f054a24fa538c1111eb1292601792c50b5124f649e8cfb01fe35ba49ec10d020e322a02ac055183523ce8518d60912725ec0398ab49113013c5f741f583ea322c0828bce910f0784818861923d5220e0888bce905b16f484147e78b7a45fa3dbc7af14fd141e2df85068dcb082c62a46ab88ea50ba333cc23189e09cc5e744afa1e648aa244ceab1e3609b470b43379cfe3ae414c8f5a858b0dfc15942bf857e52bc73842bf857e082c6e38e16857f2ffc1048c3a80cb0cdc032821d105909561a288f280cb0cdc01e8291055601942f684890cce1bd412a82dd01221aa45898a2f2086225c38b86ab0ade16042be80b71fb9095603285ed21620cdc01e829105561224333851f0d1a145c37a82e304aa3bc43f39483095e0afc02186a0857f23cc1628345057e4b5444981fd03fe4b340c483a90016185c953468d80ba2cda333c2ab216212fc38286a9068619bc37282dd0fca07fa19bc3370d1a09f403285ed0cce1aa402484c08d1b0cdc03285ed216200f4333868d0dea147c3db9432905b3f0403247b7a09a2542346c4bd0093196c024907f05ba4152333c0650bda0b4c16b902f0982173c538433780ca17b419b851728450cde01e806505221edc24485ed0cce1bd428f882d05ba02443469433066e48aca5b482d807a0b8c12a882d1de1199e2f69422891307542f693010e021bbc25f84bd0b9a122435482dd0cce466449e8a2e8ccf193433347b7807a0a4403282d705b20ac43db87050a2e111c416c9210d6a0aca3dbc5ed0e02508a3c8c7eb0cf719ec27b94308cf72ab42778ab085672a241598f19041238ba314cc4b179e040c5ef43ef95d239fa162c6291ec635c41538f44812f372c33d4065910e00f403286ef0dea025c482821d059a419c1628f5703be3d6467d8d6f02423d2a162c47b07de0b14572867b9e9a114c62442c588f619ea04bc887007a019437a82c505ba0b8416b8091012e3d6467d82731d722eac9218d6b1add025e17082dd045a1bbc37a80968cf70fbc6e58ae4812f025c3db42c5910e00f403286ef0dea3674133827d05be0b1402087911eae3d6475c8e7f0cf629247ae467b8cc61a5c31a87490ee63f44444888d208e220c416867b1ade10fc85247918f22419c1f7479197321b745b987ea87df1e441f78f4e96e72af4575c4ef15710fbe3c883ee9453311c51447b7945e1fac36e8aea858b419c23d82c51de21b743db8f5703be3d6475c8cfb1e9618e42288791143f02b420647b7943e3d347a78cf91cfa312431a802b0f6d0b161628b729b3b1ccc4434a1f9b96287a162c47b058a2b946e58d9d1ead372e225844d189936760ef82131cfd333627984f51445221e01e806505220ac43528ccd0cde28bc44382dd256608043f29260999b019401e82910562367401e8065088e333437a86ef267e0a441588a2f0dba372c16f8091205a067c91082b302e20e0a6e5c7eb219a36a69db8da9020636ce6b8820d1a6d36a6656820d19f9333614882b1199a367616e82e10122490c93586891ad728bc36e92e52559337e9a88f60999b1bbc4908446988f311c6a382951aa1) (ReplayFast.packedGroup 6 0x177454c45958bba4492255d1490e6a0eec4e3893b137626f42ca85e1095602441e289b921f222bc45a836d20b626c4911914a89571acc3c088b5117a416c420914b09560f244df850f09fd1c6e0ab945c8b2726ac1ee852c89030f544b64403a77e140c53d4379a24e18f2035c7b10f4e1c0c035944915ba203c5688adf0ebe0eec8b789c485a71ff4a62406b80d61c0c37c87b10f4e17dc1dd94490bce0b4c0c484ff101e181c1e482b90ad214b424082e105be036c0d0809111520e1414386d106f2100a240c3bb2892203c27f83c90a5a452438d82dd09022b5457085df078e26a4636936089030eec1e4852d09020f1c232872b18da0e0426f8377156a01c462144df8e6a137c8a5448192f612044ba452d9392271c4e084818ebe452c635863c85a71c0ca2487b10f4e0eec16982e102ba43aca26880f010216144ed89f913e2120429642d38bce1c0ca24806b0de60b4c07b880f0c0e164c2b6900309b203c42e78ffa8f2327e40ab8ac28e374f3438d46b9a90a2672169c7030de61ec43d383bb05ae1ae44079149279a0b4c00381c313d613b427989ed265a27ba38dc3850ab611943958c428cd319a45e646b985ae1c0ca2487b10f4e0eec4e489c713461cd43af880f229212044e0943b2406177c8784669a416308227fc5e71f7a15c4303406b8e061bcc3d887a700d60b8416b84fe8c7b177c4db44ffa892188427f897913ea070c4e244ff8c42512427f863d1392070c4fc463da892188427f87352292032c956863d038627dc4f5807513de1d7c3c4463d938e26ac4dd89bf0ebe4a3227fc97b12fa13fc49d46218bce448430344ff8e6a25744a091c109bf231c43589de8197032c26f406b8e06046c03589492892268c2f386070ae23fdc0e189da80d71c0c3d387b10de61bfc035811b077645242f39449101e181c169856d0ae2137c7fb863d000e188424084ff0a1918863108be28c7b4ab45f28be3090202aa209c41317c51886407810905a514364bc8ab309e62afa27fd0852366168c2408ab309da2b22240c6790a1a0de44dd441397ba08345ed44038826100a065c4dd0ada16ec30340ab969e296a03ac9ef13f21b244f1406b80d61c0c37f86f90f621e9c1dd80ab01965324143902f0cd211ec03a82d309fe120450c8a171436284c50685950a5b177c4714481912601cc5578ab709022aca27fc4ff25c6283422984511f0513fe039821b0a1901d6817847b050e532433485ff077603f416c841300ea13fc2968d81053e0a9476787e31d1d14b681794c90a5a362c6c78d7f0c7a26d2296d02f053e0a94153852d0fc62ca41cb8e8a8a5b3b544278ec880eb086c286867900ea27142d191048a1b2abc55b8ab3156a140e2ef871f0b1622da27fca5b14be297452b84818bbe162c4714413942e281450d80810d92276c2888a108197080c37986f90dfe1c0c03580ab01220b8c0658413090213fc08381db129113fe64882791b1512067c982791a21104e69e8e45196a393c2638107094225cc281897081970a4c33084ff1292120406582ab0a5a18ec209850d1b0609e4647450d88a6043433f8c8510fe013c28644139292286420980ff1a26330c35989a7141e10fc8da891c8a5b14b469d810d190514b620980ff19651206240826b04da324c2098d1289ff0864109848109fe104c69982ab1a6113fe6ff82ab1bd512062408413190609cc69f4481996609cc7234413820e131c2298973203a25ba201ca19142e286c50992e31c4a177c98640ab8156080e381811a815701ac38186ff0de61ec43d383bb01565324143902f0cd211ec169820308050b4e4a4897912f625f44ba896f0e6a1d7c2c485df276902ae03582e301221c0c37f86f90de61ec43d380ab05a6100e0888d8485a71e9c3d886f30df21bfc381809105c61204055c94912f225ec4be8c091c4a1cd415588c710d602ac7d08e5104da3b5a055c21b043219e48e88e5712de25d4359847b082625c2035c7030dfe1be437987b10bfe099c16982df04fe0a2403580ab0406252427f8ed704323812176c80f12e902ae6c68d85192a35040868219129101ae13385ff080601ac14f8a0512ba041c07f8cb304323442035c06b12ba0a64310406b80d636040868c9080d71a640e786610156360c6478d3b0c6a00ac05682190cee2c5c96d88e11432286c938829d0fde1cd43af914b00d6411c3da8615118a0934176871b0a5902ae229810d1906086431d80ab162d18862fb894912f225744be86c912e6407426f896f0ada15fc2be85730cf24b7c6a444ff8c4202bc10184ff1c923e5485b8d1489ff013427f8cb91a3a00bc10c862988a62d4c58b44ff815e00ac76387d90f86214c27f8fa11ca2190425086970d7113fe22990b709fe128472b46219b1a361464a8d41015a043485b44038196100c31084c70c52329c669821908a602c2314c02b1d8e1f6442984fd09f6114c2508ed48c4337fc767897f19a1100e6ab8d551aa6321c25093408407041c07f8d148197032c6688107190d032e07f810d1aa502c64a590fd129d00f601e806580ca032c05882b50406044c112890525464a8433986fb04aa52e45174255856a03dc8e380b509b1080e06580b1056a210c03282030dd2100c958844704aa28ba201c0650df60b8444187ea84ab0954573433789ea252a101c0cb00ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17642eb8aba883704fc20d8a0493c31d8c4f04a05a1523f92500c1c7132127861df916e939b01947b3498f9dfe0e34762496380ca3be2470c77718f522de0878109192d225e0ff81fd0c4642aa010c021002a003400e81ac876710cc1d9486585fa382a0d6c1ad2765214e00b89cc907b15f484c4513a25245620aac3430ba5037628993970afe055406e43b5a1120ed22b5c3eb0ad520ee67a874d1a55207e9f68f208ad7247c4298fa681c715ac07143f3a7ca0fca1b9c20706e51ff610690208e5b113439645038f52140a18bc31715dd1a360158ec68cdf18d494542c3858619ba160c2c10d191fe6110905280c315ec03044c980d613220ccc01f03311dbe109914283071dbc0c1445b84e6116a2bcd1b729150bd631682f489ab15e426a47b584261fe23cbc20b22011e460778013223d01963d380648f031604a33879e8e3713c44b7462199b609e470445afa022273a288c511138d16ae4b180ef131d16560e3896c8b27071c466452d83ae07547fc88f48a2b0fc481b4511839225ea27fcad913ee071c4bd44ab89ee13d455543f39c22425c2c08896878b0fc48ab415d80d628f208ac6f51059038e2b488a926ea4022050c38113be1b42035c06b01c620e41f9806b0bce43540ae835f0e5628ec05084ab070211944ef88931df6045427f91bb078913fe07b92ad1acd13360e1896e89570fcc03585e721aa05741af872b147602843f2883d01ee11949568d9711263bec1e2d36b078a13344ce43c58956070c1e244ab928201c425543f382ba0d7c2f3806b147627841f985711fee510c7dc44df87ae16ba1e2c97512da0f144b944cd937226fc1e289c087e70fcc8c4931b221d1296242842f09ca218441d84a48957165c95f89ef13e211647f6889c8933319c5ec84a318f9100e1068c1e82bb01ac41c806b13c2166c51d815d0776492443243c5890a13948dc415d80d628ec035923f01420574568806b0eb22acc4e2858d00e2179c3da91e9159105760ae89c901fa02842ff89c70f5212ac35c415d82ba01ac91f80a1078a01ac2f390d50b32100c3d48ad5156e2f4c038840910b63ffc22c91e91599100e05083c500d6179c86a8599156a01c4201810123d21262201cad300d6179c2ca91e915950f1656187a915810576035923f01fa05741e280a100d617fc1dd875908061e44570878115a9100e07e815d078a35ec05083bb099a2b4c20189f0899b1cd407e815d27460f16050806b0bfe2b0c54a873509fe27840c485710b3606ec55d83c920ba231c4358a13103d0de62cb807109e644d20aec0a100d648fc1bc8abf078a52743ac8add0122138c55986b3017e05721bcc06b247e02841e2949d0eb2024423284e306f226f44e389c1137602fc64f437980d6179ca4e84e3247e119439583c50122063c0508759222203f41dd81c3099a137c05f86b306f231b48ec83812159137e56187a91409133607e8ac115a62ad44fb80710812006c632415d88ca454456841158702277c7a140e380d648fa050d1e100d7057407183bb00d6028486787a70bfe1ae44e2811507921ec43d38f7d0a5912665698ab515961334560437993da25044f589f10ffa27da0aed0a701c6028403587a70bfe188435c40e3814201ac3d383bb01c6057493390272842147463085710b0a270457389c512fe04bc08a83c9138e14b48a390bb0ec626e2071c0a100d61e9c1dd87b10a3651244e289c71392038c86b85930a222702071c499133902863d880a109be057407187a70bfe0eec293880f0a2a22dc3c8837902ae1e5c56845158b56137a1bcc79106f227d2050c4df0a3a0574a10806b18c22b9c01f81610fc20b8405044df81c6058403587a70bfe0eec3d8862109be22bc3c881c313ea26c44f685990e424d4a26fc06b02c218843d880e30f4e0eec86b886509be070c47045118776140c16b855a89bf137c56f44ff82c21c6a24cc5e70a2a006a071c16100d61e9c2ff87b115ba2b8439a80e309322b043108f7d27462b4a071c7b115c22b740b085e700d61e9c5009421289a2b4c2888a671596038c1bb8a5d0d9213fa500c16100d625ec3108a0094cf06245338ff685df179ca06416b829216640b582ef271d2b9e84f8ae70b9e002c8a046218bce1882573d09f0b9e420400891408b5716ac0354a8382a60dec0be4a6783420554a544621a292006a2d5c5270226188200dc1890b56006c8b845ab831245c404e800b0032014c93e44ff8b321cd44d487230b5504569bd811509fd292601f91f694270ddc55f4a059586501455d49b5936a24ea501c9c71403070c4fb49dfa3b23eea4dbca170102276a4dac37712f126c61bb89f4934f168c883497fa87e27124a5c5df1351124e2498804923b45347de48e387aa0f4c4f147918f222b7a38dcabf0e3627b2432c97d10ca25ea470d40513e121963af8864916f2afc04089ec915f28044bc4893a8ba27b2420c841252a2a0a432c97522de24ea240c48112812106664884090a749ac90b4841a52e279a3fec72518e9106620c8a668f031e0455b47618ec2219226fc4df13f11ed655f8ab315a2165408084cc8f2f1d7c1dd916e8f031c7c5e986851f6a229445d8fc30c7a2a0c6368f7889bf070c040897c893312644fb4379810251344f589f113da1d7c1bc440389be11941e4944508060dc48ef8b6b152a) (ReplayFast.packedGroup 6 0xc2465544fd89fa33cc1898cdc89fb0c1418f8ce089f7004c48e434b9cbe09ac69542df9a4239541358ed88367485c37881b31f910a6e7518df9062236b208bc1171d660c147534117863e0c4c75140c981fa0b7c1708091022e32ac14d8df90da21bdc37486fb1c3e388c70e80c91a6a044c5fe845315fa379ca628cab012209bc70b8e1f015a2d2c5a4858f1c360f1c1a5818f073212c214dccab022e0b7c04884fb1c4209ec70b8397078d045e70c82df012232ac08b8df911fe1b4414e86e91c45045e08b8d3505be024416c8b4b16921aa427d94b7048e38840c786190c4e1a9c13d88051c2e0e6c812872f0469045e08b8e1d1c320b8416f84fd0191045e70c82e105b20b7c38181170dea389c69a89011c461c5c14d878714bd13f614d890289f71bec37c92771c3a389c69a86010f4e032447d8e23098e138c06682d905be1aa426e8839158d032616f80911bf2032414f84fb1c45032627e8e23098e032227ec2df012213ee37486d08193241c71386011bf202bc07e8e2312121bdc70f8fcf11321f7442880c909f613f45fe8495087e112ca468e1a92130b7c5b2490785be024437c86d09207033416f809105b2138c35488fb1c46137426389031c4e1be4710870b14c21acc534490391f6388c26382d905be1aa427180cd09ba1e9c41c860114c923ee16f809105b21ba43798e111c4232ac713827b11f6385c1cb8e1891f70b8416c82df11f60a6e14d89031bf123ee06681af11f5240e15082a71bce0b0c71148fb8792138c47d49019a6a37e414d88fe91f723ec99889e291ff37e416f809105b232ac368826f0df61be470b8e1d1c4e01ac47dc60114b123d6017820b175504b69078395025923c657c88f1041e2d3a478cc450416389a475ce0504ea335a46fc8df04d251f246fce3704de32f2280c5011c6e32f413d8e5a8a03237c2808f6c91bf09dc13a8d2691bb391c13a8d1291af235c46e8eed062a3cea46ec8d706420c1c78648d79bbe36dc1848dc48b6f16dc2e281a091a741f439548d19c0e39641398cba8e7f02dc30c86270e7d231e7078e4b061238723a8c57904511ca675a8f3d04e633d2317d185097918761358e268b27004c5f9907126e1004600889108a5b4bb47f089d089934bc44e740118022164c26488d306ee00442ff81d103ae245491a8721038a236429687b3123242841dd913889930044317861f09921874394903707924dfc48389150ea22464296c8570a5a366c47847519a3a452a30ec5930021132600884c90b271ebc48a44c991b20044040859286cb4dfc4ba40f1a6ee0242011ce9d05323eaa00fc15306c900660a7813f1092438c873401180462334486801f0b66234c0e185b300d618bc0e880110c3e075c00c88d928de460c1c08b74804724340118cc311b1008e48680110992008c48087a70c39007e486801f0f4e008e51d806b247e008a00fc90d11a22464661806b003e1d4407889108ebb1bec14840238c5e187c3978023238503c648a875d03a2187c0eb932515f646ac46388d3263e4dfc4359465120d007e46c801f05b2233430e8901038646d4469401f91b201ac1fd801f0102244200fc8eb11b207540e8801f03a6075c00c88cd01e2033c5148d3906163572468c91903aa075c486806b07920ebc47a83cf07a60f5447888eb26562362316c8d1248a369230ec15712210c5e18b8bae8a0b3cf41828e5a877b0f0c1de88fa880b20cc9ba8d3f04b910069b1809081e7004c0ea91cc804b09d4700401381e637c448780f3080230d47858505080a03cc0098401186a4c246f88571272e0092202c0f31be250d2079c01301e6143ca4e80f30026143c379911a81e7004c202943501e6141448b89131212240c38f8cb111fe07748d187b30d8e141407994350c5a1874393801308023e4446b8f9f20c2142c49248d7880250d4316861d0e4e3e4424f8d2a81e71414a1a892d126203cc316861d0e4e24a46a488dd11ae004c2008f91093a10247cf850b12452376a1a862d0c3a1c9c7d688d78f661c0c64d4505802610042028505097717b425d4025804a445c46b88de804b24c401288dc98b7112c62d4d498df61ba488d4d4195322a4c2048a94949f293c95789e8810706a40414d3f900a1562459c3770e4222ca69dc37723f934ce2c892fe9a3b1d7c39185870bae23144638685202221ac87292fb0efd306e60d88709a2b01ac8c543cd830a0f32688c5db272533265f982489987179c0359074994f179c0359328993f118c23885828cfb084433e4c9598f2082c74d4c739d2a082c6394c9398da0bfa5decb5b177a08645864a519bd6294485f8c028a27144c6d94c91995a38c42508e2c991f084c6524c8797b232f410c8d20990b4b5c5ad4c83a59e2cba63dcc7b190609ec69f4c7b84ee09d46494c758d520eac97345af8b5e2312635c7d30739319605986a91fb2174a630cfeb2835317e7f5908a983721ac8764be58c32099218bcdb1062e0c641818d989353175c4d44afb8b322bea42cc76310b12f8e21784ed18bd2bee1bb93aa8837106c82c4af99cf2307c10a8df4940328044fe4af795f22bec57b4bdd9c16294c44f4087810e52c25edd3891f5d2dae27b925896a7145c9ac4b4f84123032577c375200d2b9e72a8f37042a31e2533cfd3278929762b6857f0301284e2ec8bf0940b)) (q (ReplayFast.packedGroup 6 0x375a700c3131e5d37fe5178b669b770ca46dd4db586260ca46da47918f22291238dd2e909ea1c6a6fbc911144137c60358a149bdb049c97b82fe9bd701ac55e4ddf80d625da500c97513e2071c56746f194021bc26e5c2af055a4dea6e3cbe917f503ee07d8abc9b6f3abc799827319d936ce0ba81a09b5b3aa41898ee09a5b34b469a83111ab536a63d391d29b330eec9e34d978f8a18826c6c13f1349347681986530d89317e8d5878297533a846fa83131cdd2c2604a811a95fb177c5844a518f5e0202498d0cb098124661e38cd69193050c2978919148a017c46448b1a70225d241ac71926fe280235dc71926fe27f20aac3eb0f260552298c6350a61155e68e8fa68307060c2ab462f8d4a09822c9c63f0d75156e14381a0892322c42604399972a12f20dbc63908a21dba06fcce319460c5469540bb80d6277c51787288027004400985eb031206842c981b702b615c45f989191ce6036c06e85fd27fe317c16c80bb106a1244050841f0d8902ee40280bb0732342206dc18917e600442fe851f0bda427c06f891901b6122c05d880507464e2a133c06b0f65037e00889310312427c2ac851f092a2fcc03580fd05b24ffc170828704ce18bc6ae86f70dd20f1c99e8c6d06fa07f406f803f008e156a06fc01112620f1c636837d267a062484f82870ab2125403585fd01fa037c0a28a45073214d408984b10ab7294416f8d8b0ab63d0467a8e791d6a31148e28afc94a311ec7788ba9182e2944941844b17a230041358c249b170b7c1298d850d062f64606826b185d36167668d0f04d6390a317c2670312427c9ff82e1050e0b6400885ed0a3e01ac385862f0d52037c31083c707d628ba133d3ff05c20b6437c870b0d520f1c0c4909f050e00444988c6d06fa457436841ad84ce06b22b5c2670ad5101613384049b07099c85948dd84ce23723a8c2670ea131961338c648a33099c28c48c384ce230a63ac26718e931861338c6098bf099c62f4091a34e0242010c0210121360613393ea876b099c1da40e384ce038a1f9c26707e50b0e13382c2910f099c4434c4784ce311a6bfc26725911f7e13387de8e67099c3994d7984ce41e26aec26720c5355e1338e6a9aab099c918455784ce155a0c9c2670325354e13394b698d3099c634487584ce21d2369c2670da50a1e13382868af3099c2bc422984ce08a26a8c2671d2d3526133945a9a7f099c8374d3984ce40b24c0c2671301347613393e49a13099c9ba4cd7a66a0242664c26726f11aa613386a88eaf099c3ab4cb384ce342264dc26727b52ebe13393ba9653099c5944bab84ce38425cdc26724d52e5613392408f8b099c3e24b7984ce40ea25bc267096d091e133824696eb099c817483384ce20ca5b9c267202d21ee133887a83cf099c0f34b6f84ce3f625b2c2671f6d0a2e1458090851b0a34048428985120242141c283012109f613e809085030a04048427f84fe02420f0c26703c1078e13381e285c7099c171425d84ce0972361c6c301210b4616880908d8b099c362426384ce098a130c26704c11b0636080909153099c45443c784ce0f1a16dc2db01210b3e167809096bb01947904b5582c637325a7c0651d812d260088912968b349468d87491a4d2bee78d874d1ec12be67018a44822f045c6fb8e07061237e257bc26b09f92b9e107928494d301947b6401380262dba041c013010529960098cc88837004c20d40ed802603b220cc0130831297e0098b729193004c4644a45802649f20e0c0130381039600980e48e87004c3a1478b80261e2a514c01316b91d6e009875a9433004c8cf493180264d5a496c013229924a60098a44924b004c8cc408d80260232491c0131af112b600984ac923b004c9b6491980264dc2092c01302490926009824881bf004c06f491780263fba48ac0132189244e00990289223004c86c490f80263f92471c0131fe118c600986308d23004c008872b0a9a464a310c691225e09b431048dd833e4f6c94348b391be3b0466d82751c1115ee39a875f078622ca1fec3fd1c9e09a476a43fd84ee09c470043ab842232921b4c217041a32fa16ec2dd042e463a16ecde90422385a12bd34911ba09dc13d8cb284a72b9c129821704323112129d1091c4d057e1b4837514fd009e44f8bdd1c1615ec14883ab0ac248342f38bdd1c16227c013829107560e940058fb30c4e094c12b815f07fa0b748ae87b3145e3c8471383251e850ff614882470379095e44f813d004d094e5ee889f0522382c7d9876d0b020e943d2420585220aac10241ad9bda0a420a8c27704f632aa013cbdd113e382c0939323113e382c7d9812717ba095c009801102a2009c0a786270c46186c2c0857b03321db4313861b035a1b120ccc0130bda06620d6c013035a3b0c129913305721be4374933b07f9095e009801117ba227c7058fb30eda063c0938151004e238c2f3829104a603cc12b889f1c163ecc3118151040a2f7414883a502da1db42c087a50122243c171811b0e062422487c23d0dfe2426517850091c715ec2bb85d301720a420cbc0130af615dc02d81972002009a20bc8e3082e27e2483c3c31431240e2ad8a168e2f1c5c5cd490191fe2d245ca831316f123fe47f8b4516a923fe182831f170923ee5cd8b5b060a2e2a38bcb5b063e2f1a378c06b15ed163e27e8ca91976) (q (ReplayFast.packedGroup 6 0x20ec13a88db91b6357c72f874f1ca5357e3a6874b1ca934ce44f81271c1526ae0328f7091d74f3c475826f1a65237e46f89ab1c1209d45a74d3384d232e2602cc0504d230a24ebc3c112d9274e4e989d6922f483c0768916935b26b46724d079c72341c13a8f4683671aa40c986e316de06ca691cf1b04e6339268fceb104f6332a68dc451261600c4a484d118bce344468a49318d520b144984d138bda4794688d22b031a0972044d37d01110da616e836904ea09bc63d82111bc90da64d683690755337e93281e302f1335602a809a99a73c6c1088e82811302242524cc59ec2313c10d8f1a996f344c1378ed0894b17b425241e38caa01140f14ca99952334c13d8ed4995309c41378d1a95db0544a1440259ad600941378aec98f737e466582751d5531d665b8209198930066918f6904ea395a5f1ce591a4a09d47b54b5197422c9c13a8b5095db09a465a4a038d5243841cf43fd87fa337a41dc83b1a3e33b43a58d20907720ec3a494c68e8f2bb4501445788ae1d1c19c4b879b064e32577c69f0caa1b12427ccef19e232246748bcd109e33aa576c50124421d3c0a8c15119de09d47104a038a024884925874f282d27961388cee935b332c1348caa9357237c66d481f903e4fb478c87491e3d0e7e3548d09073e0972012c02519a5267ea4d850f01ed1a2663d86889297360c17e4943a1a2078400790c2858b0b146ae48ad9936067a39ec21916b11066246852f0b3a4e9c456873d08322494806424b84d6092a3d6c7ad1a6521de3d58d1090b70eb463a483f8f522bba0dbc031036d1d461088aec8be31d4414645798af20a32114c2290519129648781a483af075c3888630867317c4252416b86e205aa0fdc1fb06711f7e36f87de8a371e1c60444a790b6464442d883f10aa43fc20485dd094e03fc54542ed8caa193c38240d593ca26344a180d512c101d603a8ca70a360bb403a8ca7247225f44bc873512f649244a58075236a329c49d4075998601d23c4cce51e2e043461d45e58df20a4203ac07523c2146c2f288770dce4cb203ac51b00ea512416b8b8680eb01d428d9449140501d64d5851b2892478491c89ad133e27e43d3899f0ebe1cd407e92ad00ea1e244f7499f887e03f495681c3133d26b64d5851b289203f491c92ad22924d9c4cf49aba3c21e9c91c89ab22922aca4d5cadf159227d452d875f17c5267e4e489ab137e26ec3d4875f0e6a4a324cdc99f135a266a5cbc6c309792e1e8d985a1194e166c1c28b5782721cac0518465145a310a419c4bf106633525a3c44b08a630941348c0087332dd41cc4a2da79a5262244c489145a37e413b8eb0945b09a41388e20814b028c78a8c3b1e3e02946de48e1945a2d1c4708c80968f1dd43bc8c7c967f2b042798ab495ef09dc65d4aa7821e33ca507c05301e518be354862f08751bae375860a92473f6c42991528cef19dc26c49038a1e032a47fc0731f951b8628786e1055e032a445d165034d1aae50684f3141d121e24386bf124519de2b690ea815f1a640578aa68a532e0c1838b3e89fb0be413043738ad23672169ce730e550af61188d5682730dcc481411786ce13f401a931f15ee0a348df8305063e08d447f827f022e1a5c0568b471abe04e415e8c37042a4a6c2d442bda826014c089803f060a0c7c9e292a502da05cc21f82d31cda082499c94031c323c04343942682730c1418f806b002203f40cd819d021e042c7828c37007e014c4458913027205b40b982bd1e2219dc16992a50d5614a233bc207044a19dc14c8e6c91170c1418f809b22e208ec1128529887e386499c8e6c827303f434b814f021e042c7828c3702e604e4103820905a639b209cc03f280649d47808495111611b409c80ed0a512d1e14691bf02024ffc5a3837512f12d1e05680350c82383a57bc305063e0d9c27e8279065e3c323dbc7b7063e0c145c347b796ae0c245a344fd89fa32a2197caf7065e0c2437c86f716ce3bac6ff432f95ee382c11a828d033a066c1e3890116ae2e5c2e6832f1c261edc1f286f91c3d384e57b836d0df22d9c6ffce0b00d61bec56b8601118d1ede705806b0df22d9c53e87b715010cbe7098b57077238ec93b9333065e350c0de82ab035e0d6c4f34af79c1608d4146819d03360f1c480831f060a2bdc5c38ea724ee4b4c9998d5f037a3bf415581af06b639b419989e6972f382c146806b120208d481289810df237fa5a5cb9706262d2a725caf7022d031608780c49ac7358c0808cea9c9301ac20b8a2f0f661bc47c0448fa7c603dc24791a30139391e0ad898a9c4b0d3c44b4ca999520c2465d43b1889600dc31c83b09c3f01ac6ff43b1893e0ec270dc91126752f2e1898bca9c330c1418f8f089c2f151c3954af5957625d427a84e915e9385684d872a949f01ac2fd8a2f0f662d021e9c96d12fa0f4c4ae4417882e293a708ce551bba0ca47d44e0fa5363ec2649ce091b5e0ca477041b5836a483c64982fc9c1b0cfc44b4e078b3e1caa702ce0527212e2645f8b891c0b2d641898bc49baf22fc4804a19827a244ca368a189b871c4c9ec4b8b97162d6c1898bc69b3f370c6cf8e4b064238726e1ce051bae0c7c6e14e05863a0ca47974e0380d628ba3fac01112221fd26ddc03f25ea4952316c62d1c2a36ec7894db59b6a392c70783151b3d36d66da8f050622) (ReplayFast.packedGroup 6 0x79e36f8291055a0c043ef41cda25608641068c12817b37bc7278213180d02be3688db7017a02bc3349455039a332c1388ce4839b09cc13d8eaa815f02f40f386d1039a02bc1398e61043a078430b94c50242353a057ccbf1996087469f828703c243446798c9d0c2e186c005800f062a52fc10094c519ba20a415b8c8905fe411c6788387015d073605e81e700620ffc31a86d1039a198c02789990262524c1968245199609c434b8295048633946738b7305d23372122c0bd03ce084c22883610a61079e36881e704e609ec7568b151d55079e3688ce919962c541388d228263200443484510a6102f63688eb119de073c13780ad1e36515458a86691e4e114401583ff0c720d9479d94c90f8a081c10e8dc51cea013c0f387fb017a20ac098840e83cf013c33181cf292621f4196824503ce3bb4174c2e905d61f021b2c26f1e362c5479386390e320d9414381e121a2371446b86170c36002c00794bf05fe250c4148387065a41ac82394931cea0804a6282b71aca02bc79c436588a20ffc0e78207043a39d433183610d021c8c38e840f105241ac30a824510f90d862288881110a20ac3e6930b017e222219cc22b0472197218bc61b27410c364cd893a86070c0c7d6874d1f490c0e3a7874b1f450b9e1e1911c85970c5c6d8424d814603dc9568a2d17bd08fe31e897483e7215c51e41b180aa243a075c15308324d3a073c0e71bbe03ac49d92f712f615ec4bc41a392e6496c4b740eb81d6039c6ef83bb241225044bd9447206e03e44b283c9099103ae6ef83bb12f603e407589ce81f31c64392836481d703ac1ee895d117621ac6ef897b12f2164441f82d7129103ae4bd875f1bbe0eec90489790e4216bc99240e79bbe0eec90485f303e625b43b280e707aa06143f4896b0bb6071449c80eb116a22f407c905b212244b43c685650aba157c36381b124ae16d406684c709c6120c26e896881cf07cc4b2896d0776482417391150fd223142d6901101ce24d44a280eb8776068c90f40e7a41225b4173893b12da482488a88cb21220eec3f485ad079e07cc6ef80110f0a053c81b88b907ee0a4c07780eb01ce244c871823f131a496c4c1423f819a377c5ed85ab0b6226120f9c96d1bbe25ec0f989790e6a34ea0f9c97b0f0a01ac3d983c7051a377c2ed92091276054c0f989750e5626442c3895727a63eb445e84e310ba14ec203849d047e3ef41e48bdb097a262211fcddf00d612045ed8fbe83e724ec6ef806b0776506487a88351f7e0d9c89c41e58b1214ac2f090db06722154a6541a78f4e52720d1c957116106062f7873907b21eac8d888e6828b14bc29a93c88267156c0a281330a5e287c827852f0b8e16e42608abb030217242ba86f50e061c043ce81a3034e14bc5698ad50f522b420d3cbc109462eda0d1c52f16362cb4592874f15a106061868b21164e12745914145828a4c0a099d3030266051664d828a826714bc29a814503460604099855b0a5e287c82785330a6a15d42bb828928a224bc17e802d06c609cc10e8b21161e34fc29c8b2a830304cc2978a1f209e0604a5382ca830314bc29a8145808a0514979855b0aee15a4a2a81808267156c0998b931706069c144852906121f145df41a782662e0c2dc85cb1742079401681a70ab62e4c13e87c5061229ca0f2cba1170614bc50f904f1766171c2dc84c10b96172411f838d076e3502099c5c70b7214bc50f904f0982156c2e585c9026608743f1802d03ca0edc5af81f301260d841268b9d16fe0c0c5c7424d843a024c3f1802d0ab600dc251824d171a2df41848ba486c314bc50f904f06c107ce3f1802d043a068c0f2c289050e53241398dbc826707940f9813286c32c8458e8b191bca0e3455141f3808a156c29785350aee15a40f941e58266171c2dc852f143e413c260822d050e156ca2a822d06c2024c2978a1f209e172c2e4827d005a0edc22d840b081207941268b191bca0e3455241e5812614bc50f904f03ca289a126c0ad206a1f443ec90470f8609342c9838d0ef22e121b0c0930a5e287c8278b9d03ca2a42099c5b90b9631ec2e385b90a5e287c82784c11b3a156c1b985750aee0d842978a1f209e35241b58b8f16362c1459c8b910946114409989ca86d726cc1b58aff150a2c6257fc30706622cd2542c52f143e413c5bf8b031702128c22889ca936714bc50f904f16c22a14099830713662dfa542c52f143e413c59d8b3d15fe128c2288a8496c314bc50f904f16422c3c09989b28ab74bcc11582890b72172c2ad4b5f9bf22e841398b1c962b432c1444a73965609ec5df4a1f9ad614bc47290cb0b8e16e4048445b88b62e7450f8b1c88b715d42bb836116be2e7c3bc8b6108b62c645398b1496c32dfc5b08a73871a0cc45394b9f976a116c5954b5f9636116c5c74a918aea15dc1b08bb5171e2dfc5b08bb10ef20cc43a68a90944f2e745d28b8d173e2c745af84a30e9a08445134df984e209bc593445b806e128c22d8b429bcb2c743bc8b2a943f18fc2518a1e9b7b2c3c5958315163135ae2e585b91ad651540d24d6b9ad601142b9856908fa08bca004d6b8ae615a46b5847d1a92367614481a29ad7172c2dc8c7ba8aa069a4d6c9ad04de31ea667cd6b1bfa09d46674d6b989209bc667462b8c561b12667cc49199e09a4657483b96b22d6c2e9481f903e)))) (q (q (ReplayFast.packedGroup 6 0x78605281e30caa0b5c07081e10c32007c4a190d1050e0034131913b20ad078e0f180a5003e038412c865107b1096605282d7003e186c1bf82439a6621920f1c2590486007c07081e307560d920f1c2590486078c03a81e1014a18cc00f82d901c20b5c15882af05561b8419986f90dee19441d5881f06ae25e456483ed1c3a09d467543ed80ea13a455f43578556007c78b82b308b50cce576825707d21a24199835707b63304656820908150f6e0818279094250b4719435798023a0c71884c704120f6a199c33304f6040c9618c0086670ccc13b8c0118ea131c1ed4333994a32e41998a7884b3090c0f18075014a007c07082d716ea195432c864f06ae1bcc1f682af05561b8412c83f9083233cc6d18ceb191233bc6788779098e2bc220cc27b1e4e3ccc6b290231e590fe678b8ce51e3a3c6c4798e7084b30b5c0f1825887db096424e435783c65272121c1e305ae51241c141e383c61c0c12142f99eca314c1098e8684c7098c1f6424385ae28ec1be41e38a421c0c38086fb014a186c30b801f05b2038416b874505f217dc14980af055e0aac5768b750266140c020809f0146168c02a41e181c20b5c156948703c2078c12187010e0602bc17cca3b22b9090e052801f01c20b5c121864f04b21222121c2d704860966a24915c848702bc07041e3855a521c0f080e1003e0b5c3d98a2f02be41920f0c0a5003e038437c86fb0caa0eaca4e8a2f03c62d72052c1e104b21c0c1ab80a5003e038428082430831096600f80e10a52075415882ad07f2096417c8263122202dc98b87a485f314a415883f904b2078400f82d705f20dfc5ee425983aa09646fb41e181c20b5c0f043f9814a51243d980a5287a0b5c070801f06ae14a415681d50eb607841ec43ed87f20fb2294c35705ae038400f851983c20a42264c67b13ae25ea20cca3b145d0d5e16b837f0df61be4052943d014a0eac00f80e105ae0d5c362869f19be0d921abc01f0756038416b86f916ba1bec374839906ca0d5c51784191c4d029616b915d070602920f1ceb504d2389a052c5190df61ba437c84c9003e0b6407082d7014a078c15783570d3e1b1403a900b145e3cc467a8f411ad2040c96141e386ca2dd46bf847b145a2f341378c20814b2d7403a8a4b0d8a2e1c34f836516ea35fc0f1847b01491466264801f01c20b5c149849d055e0aac5768b751afe140e28c85031ce23c6498c8c3b14663c5228cccef1cea35947998c411e4e03fc0db450384f62f3465f8ced133233a2264c01f05b2038416b86ff0dee1bbc380849d03aa0ab4157875b15da2dd46bf884f099209ec79087892491132679e8f2d18820434924449d893a347c13789e4893b348c75541d984ee07641558c7307fb08641068c1883b309dc13481d907fa08646154483855e0a42240c0651c5a1c0c71b447d8cc213bc27b92c70d9d03e607c897a848b0b6416b8a15129213bc27b8245142240e4506445b803e0a4c15882af05563c746b08e7100a227ec49f86951e321bdc78d441983b6241a205ccc11a02291c67f43ed9082493a1f4cd0707d209ec13b8cae87d319c471443e18522372c51e43d98f6624221eac6ab12910eae16b815e86cb26b4a1542e9800e28b438d8b991889057e0af8a1706da28220bfc3ab1969007e16c817f06020b5c174801f05ae0d9415b81388773279c0e38a7c86cb0b6400f837504cf01ac7df401f803e0d941dc82d902fe0c0407082d704cd0d9615b818905ae0d92003c0a3145a001a1dcc0e1003e062416b8d49172a0ee415782b9015e0fb481b837c87732e546a483b9055a485c36943b9831244fc05788b906f9007e00f82d902fe0c0403583bb1f7e28041c6850325690e3656d81c713f10dce72a8df504263032122c9511429007e16b80e102fe0b641808245003e099e0358a2f0f66389c0ed82e8803f0b5c1c2937f05ae03841c2837f003e0f1c61a8657027e17ac0c783e10aa646ac1dc401f85ae0e1409f82ab055a0b5c07083850b3e0f1c9d0839b0e1a007a122c0e105ae091413388c30b3e0e12133c24506e60b5c07082d902fe01ac7df8a010e46099c5ca8d3f00d628bc1c68fad04e634aa133c17f04cd037e06f82731f5a3c3c18a8de0879f3aa46d783151dc10e362328a2f0f663b821b9c0e105ae078430d82871aae0ab4155932f06d7007c2b7910507090c06073897c803f0dfc00f8384848b038416b806b05b2360451e417f85b2038416b86df130209149f8830106e6057c1b5856f0b0215f41c68d4916ea355c143847d02fe28b45e6438d81c2260436f93f106e6057c0ed830105ae0914655437385b20b5c1b9430181c20b5c16c830103b60dce174894886030dcc070898105ae091436f806b05b20f1c1f48a211fae15bc2c0857d0df21bfc1808a210e7615bc1f493f1071a0abc15591671a7a34d4698821118650e360c783b91f664e84395846511a10dce06686df01c226049f882d7048a01ac16c83c722ce0fa45108fd70ade16042be87030df21bfc61981db06e60c065ba8d57050e0c0423e817f16ad0dce1b9810128d50dce3688e231c3a388415590a31bcd0dae36f80e114420f1a1b2c3ed06f90c062f5851885d7397476f826b1a510ba60359273142a07244d182b7a06e0ae445c429593021e82122c6df13024fc41bf421b8422086c5fb42438f4e) (ReplayFast.packedGroup 6 0x1d0497b800f051a00441c685bd0b9a24747ea83ab002e0074094929f06c61e649ff870102ba10ec6cf882d0aa62bd2007c6ff06ca3f9c0358369046a0044007872325ee0b948e99433071a1da448e8fd5088e005c00e8375253e099473b8eb305321bbc79f438d8dfe0df6377935485cb4bdc37f82fb0e2a0df2007c5370dfe0d947f3806b06d208d4172828d00220eec97b8add08ca2a743b1838d13ea06141e985bd0b9a1d9c3b48fd505f6249400791d315665104a1984c107a22ccc1c8882121a50f4e0358ad70dfe3f9c11a83cf26aa1bb43008d9e879f0bec3898782871b4bdc37f836506d208d41c683ab8dfe00443b3891d1faa0bec00b91d329724a4c1f3438d8f760bec1bec71325790da637f83651c063f9a1b2c6ff00d6192c1a884c323910d4632586ff23562bcc95e433781da2912199c5eb10924e2a195c06b03e60e02190c5ed09210916468824504d609e476d431588ce453a17acfe302f2453c9ec405f816a017c17a430f921e0682183ccbb0206350a17cc31f063a32840818d2e85e3371c5f48c3706522fb2174c4d503710b8e1a8898a85bb00ac03b42d9806e18fc251904485af3ca46e083151dcd098e131862485731edc5a58b7a856f359c1898d5a856338047744275a2d20bec11a426d93fa27b44f589f1196227ca131c26319c20c1c679426386420c5466e40df81be0f3a12cc4510cc60d84340424599b209b4692424182a203c442b894081f703ec4f64211800e0b8a0c1c39707360e840c140c9800e0b8c0ed80c883cf0f249a28a4c83c7131c1528a6083c3333c62441d983b22ffc605830f17f507660ec8c37064a30c20ecc30b0626314a0cbca9b038e27a207cc34b1dc103c64bd896501e2330c0a885b3127605244bc85990e6e25047e3896d032e25bc1af8075237625cc956897112ba10bc26f8a8a81e303e451e87eb01f224ec4bb896512f21cdc07889a9213625d207cc97901f225dc4bd8965102a1cdc07887af0b22366c3aa896d114a063c80881d925ee4ebc84f897082a349240a885ff03c201d445741e1998605420ecc0f1033d07369be84a483474f2c51e41978bce4c820bfc197024642ea0a8c301033e25e4078c97b119a03c44ba85eb028604ec09f89b5147a05fc4b681970f6605420cbc76b07d642ec0cb937a82ff1c840bf897681e304bc3f5897b0e3e468434288a501e224ec51e8fc3031225948c18c6d265625f41e982f081e304bc4bd91a11f6a22ec34288a512ee42d43f585911f5e47e44b68965034603c44b884e70e3625cc8eb9137129220fc4be41a3a3f225948d08fb511763ebc4b6868510de217c409871f0bb60f0c1958afd129225f48eb9137034505fe1df8d9b227225940f9897c82a3050c09d8a3d1f8a0c0499140e1999a02942788952800f0b5c0708007003e1cca068c189145102fe09f872a814b288c19b8a1c8113330c03a85ff0149001e04485e7004a0ab400393ef0f6215bc0a88604800f022451f808905b2330c03a85ff000e029692488ae800f022401286e105560abc15682b10bce0b646618075003e038416b80a50212435400380a3145a1bec34480d1017e07640f341098e061be412b40a58112009437082af0bce0b6466180750bfe007c07082d7014a43543d386f90d721a2406884e913de35ec56440d1957203444f640a589c6028c1ea80a511fe13b455c40a5955613a455640258112179c16c8cc300ea007c07082d70522179437b86fb147643540129247014a0f54286867926d10296044801f01c2179416c82d70bce435414886fb248e1bdc012807507aa143433c896e8113007c16c80e1014a022414886fb248e179446f80650c020f0c95a89768113029416c8a3d05b2007c15882af02121bec12c86f7039a0aac0ea80e102fe078412281e30422040c04442119aee09d46a2408992ee25cc4bd84eb09ce25bc4b8819f08360224232872b02e20f0c17c41e183c23d7a0bfc2b1039a007c0328a2f01c2110c1734109839a0abc00f82d901c21404344817f0fd6042412b417f803e038416c83e104223bdc0e6850105560b5c380815102fe3bc2108c2ad01c2007c1f482d9014a073428082ab05620b5c10882570e020544924838d0a363bc2108c01f039a03842808065055e1a2416c87eb020e040c0eccbd504ee2f220e6c2ab055e0ac400f82d901c21c0c37c86ff04ae09641f08689244209140bf8ef7039a30240ec84c7017a25cc13d8107179105fe9108aed05ba084410b8def04f605fa052c01f01c20b5c15b8189014a1be42f282af227e09048ae8aec814b062400f80a5055e0a44070801f0312029415c82af11be019466780ef056a0adc16c86f70dd21bec01288eb248e09141b487870482474c566924909de2b6a120c2d707050296120913f014909662b084dc83cf34146568cf7198233ec68086fb0e021e1c910820d1435078e6908cbd041a331a0f0ce4d04ea34620a8c6fb003e079c07040a5814a330c0f040a581c20b5c0f182590666029437c837d22ba0542052c0a504c60782052c1e3014a28bc00f850101c102962bf857104b2029416c82d70df61afc9fc80a30706457417443578bda20ca199c259003e0b5c1be915d0f662d720f1c2d701c2007c05281e303c1098e7de82b91fed096615b81e083c7195415b8a2f0f660e0c8ae8dcb20c9)) (q (ReplayFast.packedGroup 6 0xfd45268ee514a636fa1e9c01307a50c460098ce3197a0c44651446780260f840858c3906222fd21b4c06b0b4e0da451e445b805e18a20f0cbaf03c1110e2b791a4887715b42b98340886348244cb418b833e062c0d2441b8df61be4525441995d232dc13d827119a10fe64438479015d0fb671f8c02856f0adc69a426784ce3e221f3d2f700262d6c5ac93330c410f8665e810b18190f5660f810b216d0f4e1fa8a4d1ba50f360358c328777303c1888dab04322faa05cc0b920490eae07389968733004c5c592f7269a09ac6d68007266500166068e43197a395436b810b08a24c2c002927a81bf004c5ca828701bd0e461c8839918b1077e1c881df07333dcc2288f7687230e4462b84531ee90e462268c5a871b27644d083dd135d0df60b4893a86d30ddc4bf435d80d64b6218ac06b25b21c9418a89f086a3404c095907c866701ac07d4315a4c62b3a15cc39b05720d42120c20b1d310066960868c80270904009801906c5090637f8019000e1be412083150666084400987a7027203244db435187460e6c354823512024092199c887027202ba18ac24100320e12178cc2504e62f42133cecb04e63432120c0130032090212cc63904b1090603581ed85c228f2009c019002607b41c0421b8fc2156497e415582aa043c0888bcb179107e60e489a283db01ac42b87b2837f308c55e401380d6004c3d9417f982e085c10d4155821e04445eb40b589623472009c0190026215c4ef401383f217f400881890bd6004c42b909b028605fc0aa8fbd037a13ec48b85710afe02d440283c7051a006437f806b0e06504c41693c508fe144c67581ed01e1055600881f9213617ac0a1817f078e0a3442b8a53037e004c0c4852f0bfa006437f806b0f2a05543819413051203c41208ceb1ac6042c9e28c3c84830904087858e8483050c29785fd002207bc2a384bd119233547ef847b0a2507e60fc83eb00321bfc6369217123e277c37392f7173602ba0fcc72b003206249fa918313be119467980f10e06043c79741ed821607b20e5c5ed213e173c0c79194826b0044046401980d61e9c3d985fb026a07e409f85eb134a1d9c0e585150031072e03581ca83f301ac3d987a703f214540e541f980d62b6456985d70e562b748de87b30f4e2a041b6873717e2072c41183c706d1072ea2684fe82971c649bf846482830bc40868ce119420c4465d413580d61ecc09a939f002201ac3d98135011a11941ae87a7078e052c0a081f927fe072a0fcc5df051a01ac1dd8a9b15ae055c3b1921f0b1637ac8a388bd025e21748ad832083970f1c3d385950bbe14ac2fa83bb0ec6487c0c293d3116a22f40e385b509c6217485c8407092e2e5c4b8414180d62b440408a00811b054c297813f0bd630d487a859f011a249c0a0837b02f60164791414b878e054c008806b13e627d44f485db0b2243e445e909124ae138c0a589f10a5e4dfc09f85eb186a167c19989270fe605040bd80eb2639052e4fa806b13e616442ed90f9117a424492b84e310ba1aec29b8859217204bc2038b9704da27b49ca84f5048104d61ae806b0f661bfc3d383150a6e1c943958135078e0da41a8413580d60eec97b813513e627d44f3836d0e6e47e49cd81cb025e1ab43598407064227b209ac76b031e4bdc2ef87250a5601ac1dd85f503f2242c56b8a7d02ae162c1b68737083a052c6f591dd2736072c45188a50bda479c09a86b10d5e21848088ac7085e10c43b0877e83f34bdc392858706fa099c0fc8abf19624ebc55988bd16e242449dc8ac883f3147c1708399136e057c1bf81f886fb02041c6431580d60c540c7837d1ce627c45688a51071b071c078437d9ce62b3a18ac06b062a2a6c4f98ad71f8e29f218ac5db062a4dfc38c838d06fa138c199839113ce29dc52884f501e10e460358d9b289e065c078438d953a27d41e68a7e86fb176c1dd85910c0621bc438901110d6487c8d48a6e86bb01ac3d985fb0f4e40dc42b88230f260f1c00c872b08ca0da41a88315159d0d46035835115362b5c53e895706ba43b21b4d41327fe057c1bf8aa701e10d469e992ed153a306c537431595a22a646cd8a7a8033062400c880485eb08ac14342b1846e08420f9cdf1163e276a007c06b001e28bc2fd81f306a24ffc380858f0fd6043c46381170561003e0f9800f0dfe004403588fb16ce192c7f481ef26ca46ac3958c35204a151c9ff8a3d119202d47fb815b13be35a467a810101e107ce00792f70dfe294c44893d90e2a0bd438b81f325ee22449bf819d033622fc9ec87150ba6370c529801100d64ffc51e8e47037202d42569413229d0bd637f806b06fa28ba0f9c27f03e50b8e0088a4902e628620f9c00f25ee224437f8717117e4f646e181f3047629240b6831483e74bdc00793d927fe1bfc38a8dc314a601ac1b4879f03e60b8c17a4369a5ee003c9ec828d27fe224437f87170e2a22fc6e1812714a606740cd838d07220eac17183d303724cac26a858305ea23e41b4941302710bd6a0982f487a70b8c03583fb147a0b3c17a43ab80d6132c9f38a3c8723294c035906906aa089c7de82f5126d0e3697b800f27fe224452986ff11e241a41aa80251f7a39221b4cf431c4e3ad467a934b0c8a092a1b2c127072a4cdc3cf4363a7fe0572172c55308c9003e37f836500d60da411a82e523a6) (q (ReplayFast.packedGroup 6 0x1697b80bb002602e406f8c850c4206740c7801b0af217c48db84950dee0b7c85e86230e1e1c440cc80b516d2361431c812d0306362c1828377000904b605d80bf1c2e04b4395416d8d06218c34c8c2e825b1c34008806b119207b41c240bb81be02ec97b80b9002636bc6d2826b1945037e05d92f7003602e400990cb1a92037c6d78bf51baa377431c8ca304e602b46f0872d0df6376206fd2f71a92432c00d80b9002612dc3e2828f050e0bd430d8729040e087406f812d01f204c6085816c825b006c0098bd91a42343c6958cc7061204c4a498ce3065a3eca06fcc7d1f163e946938e9d0606096205dc1cb0e5604bc97b80b9002602ec0eb81b1025a068431682e101bd06c60ed81cb025e06c497b80130422082411589df043711947a1420983b604bc0d8801307023f9a0edcc6d03ad06860c781a118da17b44a541d78176072c09781b125ee075c18a80e483af01ac0f68b948177072c09781b125ee02e40098621219602ec190835d062a075a05dd2f7025e06c405c80131f8a31b41c080ba83af3eb43598332839717ac097940c83634bdc0c780b9002606c4395852f0bd630d46c68d790aa61c3c5a080b50c4106c605c801302963b8497b801b02f2039469582731f5a1954a1c419b815a00ac15d9436830702e4009872919ea3ad464d861c82db2c5405c8013051209cc7668d491db24c4441887cf08a2081c10e88891cc903e600d80b9002630bc1398c7c81cf2f64643820b1086331a011d327104e4cf200dd4550036008c0098cf5017232f418f831d060a34ac6518ce3024e3fcc914862125ed008ea47801b002608dc0118d8720ce34ac1c281770aaa1192011c01b291e004c6518cbd065234ac11b80248037008ca478023046e006c012c011070a1cac0bb852f274217ac7e9907d0b6e1c340d84023a8aa004c01180250306277401f801b282602fc068c01100d628f49e28af880bf014c4ff4023803604ac38880251bda234a00dc025051a515401181830026006c11b948f06fe0e14708862d067a0cfc81b937f002601ac1e686f11f7e3eb472f8ea10cf24ce200dc025051a060ca2a801100261c5c7f38b67007e006c0b9816d25ee066c09f8b8927b2294c6e186230e2a0b8c02a8583204a4fa498e805f091610f477181b912e21bc40878f9e8037049c01f801100d628f48fb819b25ee17ac9ec8a531b86391c00d871501a2039a072c0b9002603e2012c01328aa02e43108c850306084411b80250af219443f981d713ba004ca2a80b90306009431087f3002219441e388e3190a15e42f881990bda46dc37d800700d600fc0cd80bf090e039451e892d0e1a006c10d80e785d24252012c01328aa02e40c18211044a08dc31086e905d61bec003802305be01ac114826b06961a646fa88db1c9a18dc14c896108fa29aa011d4550172004c0e586ef0476060c01280530046010c239809e804702e414694550e02001c01288430476060c0098ee300463b747048edf1cca3b3431f86952556500c4468209203e3ad45a1841128a610fc29b94a51925008e009828d1dc612f40738023021e257a011c28d0026098c01180ad0d2e076a131cf8f05323a320edc63f006e41b2073cf991f3a3e1474982991141009605c9455004a02e4a2a818300261c040ed826304fe039c76f8ed32146399213fc0b9002635646a28d891b2a35340568641094224ac580426380ae212a073d45503061c0408080ad0026039c1318e4d1f3a00d457142638d2e12840f98e5d0c82507c1ce41f3853e10ac26394c30c21076e14680b900263b747d58d931f320a7c21584c70206202c07388250c21060e9ff818328aa02e400981cb8dee18820c1d3ff030602b407e94550172004c135862105be044c08c800705c21ba46a28e4d05d60a7c95484c711321f7406c80511bea295436d92a28307060ca2a80b900263b745bb8e09051a076c11485f103960b8406d80bf03e508a605c80131c123b84649831f291e3ad20c1d4550172004c356862127fd051607389950e420eaa05cc0b904fd050601a8e0e82431cac579838525d60dfc61a815308c2425205cc1210d3e0f1c1cd83a3017208a48db85ed0df6001c0c18d5d058a00543488a4e82430f1c05c801f02421d5c00684fc82430f1c1d083a30d520484009806b145e1cac2f5880519060f9a090c5fb22bd02e60a08283017217b4003893081730504141829501720484a2f8d80824305041418aef07360a5405c88d7207e432c1cb801300d61f8c131835b13be0b5c251833315763f1451792f881730a540a0828315de35545b2819d0172051414190cb07460e6c1cb801300d651543f1824706b6277c0908a2f000e17ec0c141219e6e3cac79e8d6919ea048462240b980220e5c0a0828316ca0a541d1801300d6052c09994550fc6091c3be8a5d22ee440c5178913178e02e214ac14105060bd40a08283057a0e6c1cb87e304560daa0a0c013052a05043f28e02852b004c1cd862d033a0a540a58e5f178a0e6214ac2950736004c3168c6d033a2e2c5b3806b070a0d742d38a3d0e422f1416a9332852b0e6c0098b67070218b4702819d02960e6472f414182824bdc009806b145e432415c4141a5ee0dfc1c083a307360e5c009806b046e4dfc2328a2f05c2001c2fd829522ee1fac35486f50aea40940a08db48913) (ReplayFast.packedGroup 6 0xb6002806b145e02ac32b908d002e04e400780050022004c03580070eb61fcc3958447098650cc2a1854901a207fc05a8a67005903461f88a3c8157005c09c800f000a01ac0558a2f0fe6111c05a8a3d0176001c0ff40bb800a36a480a83c4816b305c05a8c1117f902d610c88d481571cac051859d0aa2028601f80d0805b02e414d8d2d052e369a00dc005002601ac51787e513bd005e00b801b078e001405c801300d628bc3f280a08037005c05c83c7031e39cc0a5872b0489005e002806b0dd2005c5178651002617ec2bc87f4802f1ba437d801705c20f1c002801300d628bc3f587e526763f5c39d8395065e163c00d810f1c39006e05c82751ffa392a00bc005002601ac374800913024d54223815f0191002670180058172004c0558009016a005c6958d97005a006c0048013002e2f640558d2b03de343c01880bf000a224467180b51a4e041408889d519320a2465e830501ce33d447b93f70fee348443484510cde1bd4694402d8512005c0048013015634ac0f78d0f017e00144488ce3016a349c5968b2f00362f6465e830519ea001c70b93f71a42114447a8cc704460d0200bc0b5001202ac05c8013005a02ec310801701be07bc7708e5f015a1904085819b0282081c10a820b1e863a841bf80db068a3c4c1c78f8081bf005c0158013001202e405a80bb0c4200b409780ab01ca3b847c880ad01be042c227904081cb005c00480bb002602e405a8621000a224405f80e51d9a390c78180ad060a042c79590b727ee3e1a072c017002602e405a80bb0c4200b425180e5168620c43ec810b018d03960098009017202d405d8621017e00144488017005600b40978451089e037c7048ea91db20c149fb8eb481bf128c0568697206a0b643ea87d1203e411c2088d99286d005e0098009017202d405d8621005a02ac002801b185e2c345858c81181a02b444881ef006a190461c8c670932005c206830504960a4c21f8c45040e4bac70b8c79068208341ea40bb816a02ec07c828881770a24016800902620a1a016c0b5001202ac0098fad005a1f14144402d8036004c05a8c7d01723b74056802d0012042c0558fad0c42396c0f7820b1f16191c0a040b5800a200a016c0090156001405c801317863eb474e889102163c3c01694c90c42396c18290b71e7a04847d2402d8026088c10e8504801300b41448008802f0a3400d80b9002630bc63e849928ed0026016828d001202ac00d80b90026005c05a8ee1190234ac3168fad015a042c3208141040e082c1bf833f1d4102d603580b50176385451e40bb805a476c002801b00261cac2f585530b3e0c44233830102f644141678780816b00b400d82db016a381c88240b5805a02d40044017805a002400d8013181a36941f08163002e24ec05ac2db0709005e009802d051a02e4704801b07c232f46d28033015a03043e8904701760a4c0558e5f000a1cac2f585532136167c1e98a832209002600283c7051a001400d80b900260a247f389dd1fe6005c0048daf17ea36946f08ca30056042c072400980260a244ee80051fce3fcc08e8017016a006c05c831d1c1232f460681cf015a00cc0b380df1a8a03fc026868d0faa1f2c0048077119e081c478825305a24a7a06fc0b50512006c009831d181a32f405c8e0913ba3f9c096825301be004c14489dd000a3f9c7f981290256006c0bc81bb06c5037e00989dd000a3f9c9de832d051a0b2406f412d8c960d4205ac0ab00263d0c01682890169039632080ad0282030447882530fa2212c8238293257102d6009828d1e7a389c32089dd01723ad467a80ad003631141a8810b0c96094c0a040ab800a0f1c05a80b9002602ac75a831f05123822055c0b50036004c0558c45063e0a2460640ab851a02d438c80050036004c05582891b922d9c4788a53065a037c8d78cf481bf02b4015810b01821f5481580df1d3a45ac6fa40df821600ac06087d50f961efc027928f05ba183c0b481411c4d02ae14480b50e3200140098dc916ce294c1a794450155036e1119092817732f495d8e5a816b02d40168288816b00b49ff80ab016a1c6400d801302960e04195833d028a0f84189934d021630e205acfbd206e056c1c040ab81b602aa016c3c7000b02e400992f701be1884002865101ca00b40b6802d002602e405d80df25ee1884002865101ca02ac6368381027e1192055c06b025900b697b80bb01be004c05c8621000a1944072861b03062d9c7d98c6d02960da2002c02d25ee02ec00980b901be18840ce818f0022001407286c5003e1bdc37d86e9090e386c17580b503060c7c6af80aa816b00b406f92f7000a039405a816d81b631b40cc40db8e42052c1ae402d81be004c05c92f701763214310819d031e1a6c34e9033107600b41358b2c816b4bdc06f800501ca004c05c862100d61b1405a821101b604b60a585a6816b4bdc05d80df000a039405c80130c421bdc16f86370dd20bac37d80b5033a006c03582e104463efc63681b51c0a0e647838ba91c1217a460640b5a5ee02ec06f800501ca004c05c8c850c4206740c7801b0a661c1c3b689331b0602d437b86e9092a361416f82eb07fe18e4330812d06fe081c1118ff502da06668de8380825b4bdc00980df017202ec3108d83092a1bdc2998c85033a063c3b680b50036060c6c5831f1abd))))) (q (q (q (ReplayFast.packedGroup 6 0x3452012c0052442140491e874915ee2d1200fc005003a001c1488bab1a12007c6618a34803f0014003829104be186400e81d507d21d6c6618416803b00141488007003a0fa400f8bab04ba332468480b707b23e340f3401f800a0a4400e801f075a002409383d9266e1e9200fc00523aa0f6200ec005001204bc14880070d5208440ea8b13003a2dbc12e8261074a0e9c30c801704720ac4910880507b2134c1f28d13034a3efc51e8a01088a17542c581751226022c391853f0d0a229400f850113561fac1e192b4803f00140ec87a7021243b40aa845312cd007600280090422001c5898291003a007c0128b79002d009605b837b0809007e002801d273e0f6200ec005003a001c148801f004a097c1d48005000e0a4412f8211002e088c11c80b7001a1aa40ea8b1307b2134c7e6880500aa0ce43c5802c80ab001414880b30d1208440038d1327be28f422e92ac805b001400386a9100a097c0ea86311222386c33a8703021210d421c91410a2500960028291000e007400f80170c321a9c352825b07ee0fd40028291016e001c3548b13100a0fcc38183570e060ac41088239001a41ec23d8005042208e49108223052202cc344801d001a081c0ea87030212454c264840b20460f6c7a7401f874a01e412f401b800a2d4413b827b1621005e0028e0a802716fc2e5818f073d003e0078edd04f6336a007c26f04e2349a004c19f000b00140358a2f001e0a241e380130fca007c004800f0512005c00d82e11b01007e007822b06fd006e00782891a9202e400d80ae802f0024007828905c22e52004c00f05125154008801300d6084411580091302005c32a86e90eb61e741e383eb0f35005e004800f051208441159455002601ac1e380170dea4cf43cd933a802f00242fd800f051226041e3818f000e004c6a487050daa1b7400b87e5042208ac10e8207162a515400280b9015e12f44ef937f003e16ec26b8b6308ca4ab4133922f17ce325c6a582591b1d007e007813328aa40940bc4017801e2c5414487570e56003425e8492801f00240078005002601ac00b802d0e8236a4a0993ff070a1fac28a814b003e523c01291db26aa1e7c37a86dd067a36d407b88b6803f003c00b802d002601ac00280550dde4f0419e87010bf6504c0908da9070a017c0a593ff0fd650cc0aa801f1d220a647cd4055802e003c035800528260e14223802d029636a402f8055010a04d4395408598ee0904729405f82a61d042fd8013087602142e185bd0ba236ca02ac013001e005c01687e500d60014a0983850a2a052c22393ff1b5250cc05c801100be084c106805518164dcc07b872b123203aa02fc00f002e01ac0029413070a052c223805f0432307405f872b077617ac2a9405f801e005c0169413070a052c0088df3011a1caa02ac213041a104c14b8bf8805b504c1bf4017801e004c1e3818f0fca0e0416983c70026003c3f283811302052c00b879d01721ba41224017801e004c1e387e507020dfc00b856f0b0251d200fc0b919b2042c6164017801e001405c801300d626041e387e506ca0dfc1c0814b017e05c412282e10df61fac0aa8d17021631ba007c01727fe005c05580a1051a002497b8005002601ac00f800f088e017c05a802d112e389441793c1022a1e7a016c05f00aa0014035802d00121fac2fd858f0216052c62181171815017e016805526fe005c05c828d014202ac004800f003e4bdc48c8dd70022004c048885300be1c140688a5f24ba1f9a068c017005a003c97b8dd701560a3430b861b0cba108421e82ff093608d445c80d080bf02ac00b80a1005a4bdc6eb828d0012007c00780550122214c9bf89190bda1b6437a8b97271645cc98e805f085222e430d82ff046a03460b9892702be1222048c5fb0bda4bdc14680110026169428b8091172e1c1441686a3082a118c3c089110b05015600b802d051a02840558009001e17ec97b8dd70bda004400980d10146145c0488b970e0a1a8c20a914508e2244402a40d18156005c14680a1001204e4002806b088e003c00f8013016a28f40688a2d0a2e1c1441687bb2565034600b802d001e0a34055806b000a111c9e18013187e310c80280bb8ee62b72050c00500d628bc055802d000a01ac05d80a1046a163c00f83cd147a4dfc23287eb1f7e042c0808375056e310ca5a80f700a6077495240a18176005c97b80d101b602843b389928143005c97b80bb01a2036c00991d30e8200b4055800500d64d543cf86dd1c4a03dc37786f5088e1fac05a80df0142052c7df88b706ea358a06fc00500d600b43f580ab088e05746cf82e5060e0be479a820d1ced036e00991d3017600b4002806b0b7a06749aa815d0dba1bd40a580f71b3e22dc3f540d180260f3c2de80d08177005c007801725ee02ac016800500d6001c22387eb286602ec11a91810b1e04bc0af810f02020adc95880b51cce028453681eb26fe4a6453f90b5150102ee0c480ba81a317ec008801305f623bc30d86230c4e1c5449491fe8177391c0088013191a06e417d88ef0c36188c3138929281100b600b93ff005902d60bf80b4805b002401680170176381c01640bb80264bdc05f8c150e560c5c89890f518bd00b601680ab802e504a016c017001e0a34002806b027200b400487f30e56111c0038b53014628f405a80bb03fd) (ReplayFast.packedGroup 6 0x3a0c78d82bf054618cc32386451e9e3dac9f0831d0e2237344488fb30a9a473a044c0051eb23d8431d921c80fb00147ac80351c62018c42182391d06082c67f810d129101ee0028f59006a1b1c031807b00fa02cc15786a9293633fc086808900ce018c1b3837d000a269c37f8a6880fb0014718803510863a0c105802f00c63af403e816901133c6c11c821080fb0a6494287ff0f9a1a64027807d00ee13b4053407b800a38c47ac80350d8e018c7b0863b0cc20864229867f1102221441587cd042201ec75e85e91d06088c78d8169298101ee0028f6100c62e845d180b3055e091c6a986a90c32189c00f949b032a319439785370a92103c7a740618f62022201ac0051ae638c414880610e0200141488e3100c62e845d18f61006a081c10b8219041a3c6c6278e8305564a8c95087030ce629a41638521016100d6002807b1e9e3d843308e310c7633fc01a8c4f08a2461a01ac0051ec219847188cff006a0a440318ba11746029411282ab25421c0c0558a691e3614842878a37016305dc05140ab800a18ec03182110e0643047b687f70e9e4462052c0051c623d8467f803500c63a0c94487fb10021fc443490c105621c0c0028f1b1c623d8431d87470cf901ee0028f6100c6029403d8c4f08da08dc35a407b800a38c4031821900f61f1c3e4906b0fe24a2458b8e830446084203dc00519fe38c410c904916aa0014718821919fe03fc026803500f610fc25480051c6233fc07f80a900c6007c85b40a5800a38c47b08cff006a0a4478d8217014a313c07f804d01563a0c155831d1b9a02ec03d843f016212a47b540bb800a38c478d829117422e8c3e487f1162e4c549f0908d11220eb4259818f196502c6002831f1e3502ae00280ff1c623c6c152831d0f6a373498a843f095102960028f1b1c6211b418e931509523732030c00503aa35cc67f80a90d8e018c7ac8103098e018462780ab1ec20ec47a7804301623c6c10b80a51d06089405cc923129d02c6002804300c62e845d1823702de248c4a7820d000e3a0c5dc84710d4102ae0028061189e35cc67f8f590206131c01a80a920323a0c02882a501b21f6c3e980ab1e9e127c06140ab8172497a030c0051ae63d642638cff020602a436380bf1ec202ac030843f0176001437f807514d102ae0028d7319fe3d6408180631e9e12f4889849f1fb6261a030c0051eb22e845d180b1040e08541058f1b1d060aac33592d1253e1bfc030834d001602ac2379440816300146b984c70d8e018c0528e83044e02c205fc63b0cc208642299186816f013415081af01ae21f205acd1114d102be02882a52449029602882a524a5024605a8f4e810b00149c24063800a0b840528063000e4ffc1008617010a31a428c4085800a02941708063000e4a4c7b48085016e212c7b08f4f1eb203f46b984c7076233fa031c00501aa00140578c4f010a3d3c7ac844d014a01746b9806301221bfc379847b1ed2226c2638aac8123001404840b5a0a223942219094810b00140528085016e02d47b0864d000e212c37f800b015641ea05bc00501a902d600280a505c202d46b993ff16ea31a414840b5800a02bc6278f5908a633fc01580a505c203f402693ff16ea38c414882190c760b0c03d87bd1ed102be00280a503a60b8404280fd00ae001c9ff8113120a212c08c820119fe35cc7b48f611eb2185c2638d51052221ec1d88f4f049241ea052c005010a3a0c0578c4f014a3d3c5468f6105c2001c9ff811302322dd46b98f591c620a4410686a9016a1bcc7b484dd098e0a9450340b5800a046453480ab0a4502960028e83015e313c0528f610226046467f8d7320463d62052c0051d0600140528f59015e313c04280070dfe044c3778cff14d235cc7b4849f0196078a057c00505c203f4057820b042638c47b093ff0dfe1c0469f8b7514d233fc7ac8f6b1e9e17fc24f8643109902be00282e1016a02bc21f80b71e9e02fc7b084531eb2035629380d18e0629a205fc085014a02ee80d80b98dfe02aa05bc00501fa06dc2268f61014a3d6205ac005006200bc05a40af800a013c17080fd00f61f3c43480af1ec206dc32480b59e9e419c71840af800a1bfc04840ab800a292c53440a5800a149c37e8a6881433d840db90cb1e9d024641c8a68810b001404293ff0522001c354870a811700148f6408598c24ffa040c6e90df21e7203cc0050ad501ae07080a5129a13dc512402d84da02040168ad080bf00142804059800a114c2718281195a3244718810d273a13e4428888e80ab00c43dc9269030d00b656e85371f7e119400293ff05c20f0c0cf89b7050e4e92012c00500ca2b747df83c327fd007e0028291000e1aa400e801f0de61c0c66180550d121374956401f800a007c00e8211000e0a442f380250e0208e4302885b002d00960028291000e007466180550d12179c86a8a3b005a0fa400f850100ea2c4c910802516a22f8c454877b0e9202749248251071a0354038850f11c22cfc12b40558d5202cc5cd899e804b001400e80250bce43546618a3b0522001c58980130d52033402a82b1013a222c40f81ad00b2138406a4025800a14043bb827b004a2b7202ac005003a00b400f8501000e2c4c1488055004a02ec6814055800a179c13c8e3517fe2d343b980ff11521dec218402d800a007c00e8291074e)) (q (ReplayFast.packedGroup 6 0x190434a81e90f2e109c19684950066220c49e4077800a38dc7b780771ebd02460028e331eb63d8c5728c508113001401a8069000e00643c2800105222cdc262805900d61fbc433807f00c63d6c5728f6280c71a54031407f800a31446258bcf00fb1a54a4f406b800a19048b59279179d0166002848117fe38cc02c8e2e806b0014034801d003201940008053006a120471b8e3309c601ac37f843f1c5e01ee6488878806b00140298069000e007400c8065000200d43818f6f0522341434a8b3724ea142c5548043093500d6002805300d2001c3c28001006a3d6c34a8665052233ec59b916b098a1fbc43386ca806b00140298069000e007400c829101662cdc6e7806b091a00d2035c09f22e601aa03bc695293e3412034c005000e007400c806500021b7437986ef0dea0b3471b805f139a3d7c7448ae518aa014c59b829080c7199436540518ed62a3a020cdb9067e227a01dc005270d00e60028f6f1aee3a2401bc05117dd00d648f8264803b001400c80650522001ca0986a90a021bcc381801d09ba13646a980b3107a526a00ec0052826001c148801d01ee15ac6a9401d800a0064a09801d000e0a4435482070bf600d412f8d090e7e097201ac0050d120064032850102121c0c379801d000e0a4435485fb00021dac9cf8013100a48448398261002a0814205929d07b500ce002915d070633947388c3b1e323c5c109810d0942253200cc5e7264216cc661835f00ea000477d88930d66001400394130499000e91f89f08003000c0318151000a018c00c8cc300023da41af86df01ee4ab46b94019800a29a400280010de63da2001c00500023da437a800519fe043c7ac40018006000401a8063043a0842001c0051d0600040318211000a000401a80030032313c11780a08007001400c8c4f000629c200cc001006a018c0184001800a000c7ac8cff021e001400c803500c62e845d18033189e01040008e8304421fe435094c50b4a0ad40fd93d68003001401a8033189e0004031827d045a00e475e4033800a019c0198e83000a00d413e80371d7900ce002801919fe000c00080350d8e018c13e821d10860ad4a628ebd128e4ac4339829d04aa3d1c0ad803307e21b244aa4033800a000c7ac8f61000200d436380631746253c1d88731012100660028cff00063d6400080350d8e018c6b980a9098e040c0578e830032313c026904b007500660e88041044202e2001c005006a018c00c827d0006313c018c22d0421000e002803500321f8c741804f04fa00040318211045608bc78d8f6102d200c414982af055a2b9c6b98f470ffe041405b87cd000601da018c005015609f200cc0051d7a001400c8c4f00660014018803512b2006462781d100c601a4741821119fe067c01580ad01821f44823842b1ae6017409287031a2a29a2034c00100c600e614c8007128d00de002800120be02b467f4031800a00d400c8c4f0002018c115822f043a3c6c3848e8302d2013c14c81f10ffe1f3401b893b00ee01fc4538031087e413c7a74037800a00ce0858cfe8033001401a822d19fe018c10880410002067c0498f6b003235cc24d945308ea2bec50b4019800a02b401a842b020220243eb80368003001401a8063040e00cc6b98019042233fc13e80a91d7a10ac40487d700023d6408080378182031c01b849524da3d3a000c42b10121f5c05484c702060304000904a8033001401a8039003200ee13e8ebc803300140198d730072313c00c8cfe8073081c03182108067001401a8033189e00e432788431d06083c78d8233001100e60028033189e00d467f802b040e018c7b08cc504263a0c15a87e3298a17047068ebd0c2e3d1c77a83af1d4a073c34c80ad27ba0a744ad824f11d23734034811f100d00ce0028207006a018c5d08ba30076001467f80350072081c031821104fa3af40568f590082014c04f8e83160220243eb803319a63d842398f4f006e127c0624033800a514c6e68033021e030201cc00519fe0014103803500c62e845d1821104fa3af4056803900770ad4a6281fb256100e60028035040e018c108827d1d7a014c020809f08da3d3c23a8f61087e3a0c6698b011b0e514c4038f6b0076373201ac00500c638c401a807b007201f46278053052202cc157808901e901f600282190416029201cc00500f600d403e8291014e00e400280ab8e0602d2053c0050cca19840524039800a01ec01c87011ec1028e66180f68073001401c8c4f1c622c5c3fb88690c7600d414880b300fa01ec03180a30e06143c03a85210cfe3db407a84510c26002c7a7910d1ed5028e00280d100f502260028703011101f60028483006900e60028035007201f2044c50f14d100e60028e31006a514c6e6803900c60ac403d8089087e11d47b0863b0cc2481a044c005046e018c35a407b800a00d471886c700c63d6403d8c4f00a602240519453046e029c1588dcd1ec200e431d866121821fdc434867f087e112c04f80431e9d028e00282071c62018c5d08ba3014e3d841068e83056a531495883df0ce60d1419f82c702ee0a4405182c107664fca053c005052200140298063055e2cdc37f8a690a12448a052cf6110863a0a044c005006a01ec627807d9e3600140298e3127c20c746e6803f024e03cc148407b800a3d6401a8e3100ce01ec044884300fa) (q (ReplayFast.packedGroup 6 0x51a0b2c1cd020504b6108827c81bb11ec01b4099813200da068c06501a100de0f48ab1156600dc4f581c712de294455a403783d22ac447e8037155e506409689bb039225ba01bcab302ca2adc39a81e915624a0401b896f01ba07bc4d489ba81bb022c55581e901ba2a1a01bc1e9156205949408ab7156623f40e489bb03de12ac33d918d006d07be81b83c903d22ac42eb87350b2248643018a9310e2511c43590ed14e905960f48ab102ca25bc0e489bb10462a4c559885714ea366c55a416583d2022c5558165233a2a1a0b2c857156a022c55588fd025a2abc5598a750e6e07a455887af0e3e42d4509812f06ce0594455910b137507a651f89bb03d22aac66189eb156635ec3d385e70386182c293896e83d3330c4f58a3f1376329c26640e9917246347dc80e9122506fe0f481be83db3a6c2288e8c83d30c941918de2837f397c05d83271b4906ce0df84f515d5064e2ac8008827f483c0c981b3210e1b8c0ca813e83c7187c3154035809e00d20f0c011002a00342ac830e83b704ac26c41d98b7a174405641d7854e05e20e7cd271b2603fc63e409781a209ec7c54005800a025a0e6c0050eb9072e00281e0831700140c541bb800a1cca0d4c005035106e60028666836f00144d541b5800a2d720d8c005139906b60028242834b001449041a3800a07620d0c005113d04260028108833f001420c419d800a102a0cdc00509010666002824c830f00141ec4183800a36e20bfc005034505ee00288de82f300146004177800a3bda0bac0050d1105ce00288b282e300141f4416f800a0fba0b6c00520e905a60028d1082cf00142574163800a22b20aec0050bc9055600288dc829700145a74147800a4d1a0a2c0050aad05060028ec2827f00141da4135800a095a013c005004d04c6002896281070014041412d800a2992095c0050ac10086002802080cb00140324129800a220a093c00503e90496002922082430014915411f800a282a08ec00509a5045e0029482822b001498c410f800a4b82082c0051625040e0029246820300148cb40f9800a0922075c0052141039e00282f681cb00146d040e1800a33f206fc0051d01036e0028ba481b3001467c40d7800a35b206ac0051e2903460028f548197001473e40c7800a35ba062c0051ea1030e0028c50818300147b140bf800a3dba05dc0051c6d02e60028cac816f001471540b5800a0a42059c00517fd02c60028bac815f00145d340ad800a0692055c005189902a60028f64814f001478c40a5800a33ea050c005179d027e0028c4a813700146094093800a35c2048c0051915022600283b680fb00141d7407b800a3b0203bc00517bd01a60028c3a80c700146824061800a3d7a02cc0051d11015e0028c5480a300147a4404d800a493c59483e8801f001400784da808300147ab8ecf04d2391201ec00523c900e67df881506da0ee201bc005039900d61098d1a806701840a8835f006a1ab42f390d5147e24ec66180750bfe25c44bc8973128222bc4b78599028e00ca01ac5e721aa28fc49d8cc300ea17fc0a8835f003225c44bd897912e62504457896f0b32051c3bb8033a2c21394242842f0a5617742048456803b00643c28001003a00cc01a8039000a1bfc3798703042200dc2408d371c6607cc26380591bf500de0028211007a00dc6288bdf18961a5433084c70d9622546358bce806f00141088219162e1fdc43480371aea35bc229866e806f001410c8211009a010401b8f5a8083084458b87ef10ce086434a86610d9a1b2c0698948807b00143208d711ec63d5c34a8cfd073a1284a0f4039800a006401e4037820e116a01ac007003a00dc0028035006600643c280011bd2351c00280651d121bfc37987031d023a1473f86610d2a131c365889518d6330201bc5fb25424a8c3a086170c4619cc01b87a50b7a172401c8bb9058e249c1aa801710321c9a01cc00500ae00e40289073008101462cf9204807300fc0b9809a806f001402b8359068a0d3c1658017254a42543934035806a00140f48033003201943c28001006e38dc6bb80390dea3d7c4768d04806f00140f480330f0a0004379870300a200dc6ba8f5b11da102a01bc0050d2a00dc6b7949f191501460028d37006e38ca01ac0050032019401a80510de6001400c8065006a014401980010e06018c10684811a6e38cc8518cac80c700146b88f631eae428c67e4051800a41dc71b4035800a00cc00c806500021bfc38086ef1ede35dc7af90a31a0900ce0028019000e00cc01a806303d20074032807700a601ec37f82b3052201440348dce80f700140f48e3728c20834a298f671ba20ca47b8908f282901de00281e912421bfc3728e3680c7001403286f30dde38dc10689cc806b001400e801900ca00d416686f31d1100d60028033000e007400c8065006a1bfc14880b300a2018c002892105664f8c034d17d06fd00ce0028007003a00640328069042200cc01a8703000a000414880510096018e958917d043d012e0028de91d0a39fc03e8cc0806b001474492b100ba52e46e7829080670014034801900ca1e1400080350066138c381870109023dbc62a89cd0d2a16a421387ef0fee1254433886900c6298c2984033800a00d4034801d0032019400080770dfe0244044804b006612045ff8e2f08a601ea019c07f000a) (ReplayFast.packedGroup 6 0x7a00cc02f0002018410882070056006405082790166087400fc22b012601a200cc02f00da012c01580610422081c019802f00f61aa40408019013a025c03b87a7003e1684290847f0cda1c1200fc01f001a011c177825c80f70abc093404b80c2012a015c02f005601b686580b4805701940308211040e00cc0178001000e1aa4015805f0e061bcc084806d04f201dc03f406d81720434059402b840e0874115822f005601b203bc03300c61bfc38186f3005603840528453012200dc8d182c080db00740da406180c201941708b750102001c01780b500be1bfc03b806d017a00aa03bc2e116ea00bc00380b50d52041400981d910090186017806080db21ec623907a80c30b845ba80b5000e05a202ac0470011012e0858032805f001c37d86f901021bdc18d802f2816012c47281730eb20192017c6fb0dee1be40178007083601940d880630162018402b8453021a00dc01984430b3a0b840f8847e80a3145c01b402b8e0600ac028402f805e00dc02a80650362015c229806080ab20e4028404f80ca06c402b821300b100be21f8005009e03f49ff82e110722dd403281b10176015c0178058809f0234027401fa0a228c4886801e80971d4c0068d5c803b012c00e8051825200ca027c03300ca015c0888060803b012c049806500aa0d9c00384e30e061bec37a81b100ae016400080bf009e198c31a801d282608f4035866f273221fc03d906b251e1d44198805116f204c2035c43f03d20204828401d800218d4331806500ae013c0578033042201ac22a806d089201dc0cd801d0d6e03ec8638335142a060450d407780ca09f40a590f700c501ae108863500ca015c3379399110201ec3f8812d00d6066a025c09300ca01549ff82e100961c0c37d852500be00dc5ba81e880970b849ff80fd0126019402a800516ea00ac0d8805700b2018405d8453005f18ec017876e80570b849ff800516ea03f400386f30df202d40848125020a004c0158247001202b430c8047123500ae000804b0c6a01dc0ba8453033a00ac3b7409380aa0d9c00380930a4e4ffc1708839000a2dd437c8a3f0bce43ac05a80e310b60532049c09302550246083810d012101de04d80c3013e291c03b409381260154381800500ea0d9c21f9051047a28fc09c4093813a01d402a8367000e28fc2f38cc321aa00dc0499051047a0662049c00701ee00cc02a8005028e032c37d86f5000203040518071061a024c22880d6814702ac544807680ab001c37b87010dde1bfc02a8001013a20e404b809b0186027c34a89fb014601da04bc6f70dfe20e43808a4b00ea001c04b9413045e1a3c00f8037235a00cc038809d147e330c18680f7018e113406b40978eb2069202ac6f700021bfc380806500c2015c02c804f030a4ffc170806300be2dd402a8096830b1bfc032870100c20444019416580761caa0a8c72b043505369e8915c81f7198c106921281bf07e450a40c581f61acc96c40c18186031422880c08197026c065845101bd001623d8005006d03c62928036811b1684306403d851612f2019c033029a02344bc81c1128223340a8897b12ee03c4361803d0012141c09784e3216a074a046c979029a17b40e08941119a05444bd80f1006625dc3f5812112da1d8c0c283c1000e25741e88393038a207449d88b5011a08fa0a6c1c1128205344b8815103b617fc273871b12e603c421981dd0b8e1dc40b2414d92e205340edc03312ed05364bc897b0bc207044a081510f5e164491b80f110da21bc3a090ff202243e44b691f3282244dc4ae86c7029a25ca0e9c975011a05920e0c1c1065a03c20e0c96510ae05420d3c433006d05960e2893a82c3168401b405da84a00da00ac1d30016005402e81c082670d241c1409d82ca04cc04e8033016a1b840fa409d813a04ae8a48036813b10fc07e812b0266059428781a702c2027466181db016a001c31741db81fa10fc0d38161102204aa0e8c0fd1125069e28780750bfe28fc66181a70d7104ae1af850f00ea17dc2ff81d10dc204ac0ed8a3f0bce07d40198cc303f607dc0f989c683ef00dc03881f709e6224a0fbcc03013e0c2c0fb41fb806e14344e28a5b15be27d403880cf07ba2c1c5f08c5909ae43ea0fac16927fd07ce35c87a91391076e09584330b422cc20e8c13302ca02d20d2ca3f145904ce2f381d1000e04cc0ed8a3f198647a40d2901d0de6123a0d2c13303b6330c0039373147e45ec03a9051006e330c0e8850f06be04840d24133a7fe04cc0ed81d102ca143c170811316ea407430380370ada067c8b6824682670744108822d203a143c0b281d103b601d4108822d026617dc01b90512596067e002819f1952112c22982f118c5076e28789030de6182a0e8c50f0dd6143c303856d03b506961fd841707210596287949d0dce04ae287812b0ced05562f681550b9e00f20aac0810d8612fa040c081000e00f42e2850709c6432c00981648103001c040803d02aa06240c7841707f6072a040c03d010207cc0e885cf034a1c2c00e41f3810207540e8803d00ea1be40b98065034b063c1de4081807a17440d286530d7a244404041a5800e00f42e885c50b9616fc28387030dea1e8450180b50cb6297a05ec125034a02f413b83fc817b069409280bd04f6323c5e441f18afe4b7a0f7c5eb207a050446441e980ca)))) (q (q (ReplayFast.packedGroup 6 0x2960458a9b0147072400f40a18386022e4dc808b147e2a6a045c9b90bfe007c0cb80a101162a52050ca9f0bfe000400f819728322a64042c4f525da21bc342808513a101ee03b81a700f5027e8c68b4881370d4c38982fc812f03f407a409581fa12e2049c0fd01ed024607e8210806703c4019408f8a3a00ca046c5270065022620481e4810f16242534083887e108a03fc43f084900de23f803680f711dc01b40778a1600da039c46b006d01b6236803680d7117c01b40698d1e00da032c687006d018e345803680c311a401b40598b3a00da02bc437006d013e2f58120805b00b4638404d86e6325410c84028097148401b40439a1631746be404183861ae201fcc270896114c61240399d9e3b242268c288063001c04086a9097500be002804108f600dc613826907d900b67cb84511f0900ae7d28c7d08a23e2a012c005004a00ac2268e4104d23b22015cc05000900965a3800480470464018401d838626fa00bc5ff0d71004e0f38416801f2aec56a8acf14f62b145158a568003003c0008a2f0f4e00947e28016801f2b74000c00f0026001c00e802300021ebc3d38a2f0a221fb47e2941911722a0454f940911de1cac8de836d1ddd008e00e800f0f5e004c0088001145e1e9c36e8511029e03a48c68a390b7a244c898879c803b003c3d7800109fd003e007801715b1003e00e89f315b21e9c51781450ed6065408783eb0eb61b043f280230056003c223801300ca1ddc53e8e7506de2b5a015c00f088e28bc3d390c928661f940f58a7c801f00743d38a2f001e0514a09401d803a1e9c51787e515b201943ba81ab219250cc3b58013121a00b40198a3d019e063c0178ac70dba00ac2b7857d0e761df489880871f66023c9f481370112283c270402f947a1e9c51787e52192004c26280f702ca00e46b3402d85c200763d38a2f0fca2b6453e90c9286606ac0098447004a007400fc0010065007619d881b101a205c34283d703561f9407e80cf055228f40bf86c7159e00ac22091a08027007456c80010066071c51787a700264324000800f267a04741f591790dba182499b401d80ca00741e19412803b28bc3d380130fca0dfa009c06505ce28bc009941306fe14541c2401b8b4a00da007c00f13ed005e03283bf15361ebc54e400f801e27d2009c0010066019427f83bf032d003e3d789f280030b849ff800f0df21bfc3818013000205746ab801e800300049ff800705c2221a000c00f0de61c0c00393ff0d521be437f8013002e044c26e8125026a506c00e81690036000401780c508962c2401b401ba7fe003c37c86ff0e06004c00b811302ea04d4a0d86f3003a006c04a80c502f2131c4f78ac7038a26fa00dc00f0df2004ca0d93ff07862a1c5604017824a04d4002847b006e114c225804a8027003c37c800727fe0b845ba8081016a04143548017048e18643538013001220142224017a7fe003c37c82e116ea041405a80810e061bcc00e800702ea00fc00b8171009a010c016801b03ad0136101800e807f003c381800727fe1be41708b75016a0414040801d000a0004021801b8d52004c0ec8169100a03145848424802f003c37c93ff05c22dd405a810501021c0c00e80070036280c01f86190cae098412f800d074a060c00b854b084a2c2408d8133193e0d1c93f403f96ea041405a801b140616fc2de86a912362014006804704ba09841d29211030500d60ff8345069e005a016c1af13c5003e00e800727fe0b84007802d07f6105c003804d0dd21bdc37d81cb05da00d2016d3ff05c200b401f81bb0169012e5e8827b18c500fe016800727fe003c41c82e1110e061a016c00f107228bc01f869f27fe1bec0038d5d00961b14328824705c20a140ea8839003a03ac1d6804f01062c24016404f8d3e1b1402785eb0325013e804841f03c1012e2f6808122c500fe170847927fe20e40078a2f02f500d65ba8d7f03be0372015d33b07ea1e8a007c839000e4ffc170800f02be0dfc0158d4907f1003e3f28d3905ce003a015c15f06fe06d40648906801f0014032800f24ca05ca00fc47b033e00da00ed3ff05c20024143801d005605b42f5800927fe0b8405a81d510ea091c48a8c6d0c4e48441c181ac803b0024661808b27fe0b8400e8b95122a007a015c02b17e60b840038ff702b607f42c088b903b2002466193ff006a1c0c3808dbb0dea1e74143805f017a3bc201ac8b9032200240c4921501cd00ae37d811b0df61bdc170811302da2fcc04580091fee22e42f592550ae215fc86f401f8df61be49ff801f022606440c48009007e039a00fc00502360f0c93b81730206180456c401d83c64ffa00cc1ed183d001600e801f003200ac00080050e021c0c092805f00ca148401b8451005f036413c80b6800b0074015801f0032001437f805f012e0192015c0190055007600c801d00571bec37b8004803b00646a480050056007c01785270a4200cc108803700e608ac03880cb003a0454053803501a900be00c8d49000a1bd438180010056007c032804f00d603440d8806300b202fc1b0866e805708740dd401f803e05bc0b181b8803f007c37b801f00321bec002401f8032007c37f87030009007e050800104f202cc02b8065003e08bc41c8210803f015c0328019000a007c2938210803f000402b8065014209e405987e3040e) (ReplayFast.packedGroup 6 0x4bb495b84cf1595005e0a78a39013d003600980171392271c004801f137a13d42ec8007000227142c887210c0621bc8089155148200cc0064017802e2b84009800728320024000801f0a2a2b04540846515ba13d439b836d1425005e0098001000e506400b8ad50012007c0428ac2802f004c00480072832281481b814f0bfa000c000801f011a005c395846501b606dc90f8795117a42445b5801b0b06069c0d9925727a616445684017800e0efc04640098006270c003800315ae0074004801b220e305404c9407002d0026009941900062b3c4868abd1172007c2048009025e04f409b853d01da021c563401d86ce002400bc0132832000c567858b157a177448688b9019a000400f812f027a04dc076872323ea2b1c29f85630acd001e00b8003002a007c0e389f70076004c00e887110d621bc34289ed000227c42c389f513fa2f4c8d090b9025e101c003841d13cd001e009801b003a21b487f801f13da001c4f188d90002054c01089ef0052009487489f9085a4c0c49340218bf201ec03b81a700c601948b6874300410076009801f13da13d400092ed007627c200bc0031386007c0e3899c8007004c00085ff198628fc35c8013003e28fc66185ff0002010466189f50b32000c00b8cc302c2166c01840038bce000c30340179986027400e89ee8007004c51f8cc3003e074451f8cc3013a007c01c8cc3003e012c00185e32762001c4f14003802628fc66185ff0002000c01386b88007005c4238837009610bc51f8cc3003e26744fc83790f62000a00bc847106e21ac025842f147e330c000801f002e26742cb807106f211644f884070b3648b438c89f51362290a00bc013147e330c0008017004f070c00f4021a89618c2006c01f001a1b74026803f005e00840154001805a009c3d380010bce017451f8cc3133a165c91f8031802627b400f89f10bba102404389fd0a7500b600f81c30026007c01387a70002179c02e8a3f137a178c4228685138e27145e993fc804f009c000801d947e027400e801e804f0004661809d13dd00161e18004802b00544f9402589ce176424286c910e643748ba878f07ba27da00cc46519610056009800128c5004e0288007003e024400a8031002608b400a803100ea00040514013803e01d400080810122004c00a80dd004a009c0cf821d0dd21be4016801918fe13dc14c8a58802701d400080150dee1bfc009805100621882028c01502aa2e5a009c015003e08bc0488012805700ac044404f85e60222010c0210111013603c8088807b52ec0444035a88e0222019c401011100be3b58088805742ec983805b012d00a606980cf13dd008e1df8adc802b005400586c3022d005637d80750e06000402f80750002020402887010e061bec0118005005609ec6908bd908a2343a009c0490079002e009804b0015003648f8088801700bc019800b2826037ca0c92728017002c0178033282649ca005c01300e60124005861b0cae003400a80010149005604793d900220f8c7d9400d8026002c32b86190df6001c0178033000201b4024800d039a504c38193f3002a0e940089037070a068200ac00101d500360c4861728261bd4381804d039e00341008035002900360068cc71a52326415287fc801b4ce49388e9e8017004c03b80510df6001c0178033000201cc036804920f6002c00680290dea504c381809700a6013486087f710d21924027863b0cfe19847d5404f8c6a19fc337865f04023a7a026cd45181a03fc65e40438bd605b2017c0430002004c039806b00da018402480070e06081c01740438002004c039806d00921c0c026402f84a62ef40178bbb0e7a2c2a019c013006500be16393d68027007c00986fb000e00bc021804900fa02d2021c02f000e1bec0098049016a020c2f5808a805f004c027805500fd004e02184b509661c0400386f528261c0c00980ad0ba2063c0c48a348027012466b8495000202b405a85d1031e06240c6802f0026099404a81771efe3c9471e8d0b1ef61a4c900408b8c3205041324083879606a404140539a42364407f8c788087179c51f8053008501f603f8083001a2f92021c0430011014e381923e808b014c04b403f87d60222017c093005d00e69ae89be804f037401f8038802306240de807d011200440508fbd02b2056c091903701e603bc0b3813f008a47bc93b802728260e0a03ec01103aa330c00080a11f7a05640ad81230afe0e1c9bd80f301de01f407c898b008a022c90880a58e0603aa03ec0ef27e50046661800100fa02847de80111fbe24b4022815c80fb3ef40ad81890202262c03e80888143062405081bc80fb01f408f40a1800e3ef40ac8123206e0624050801e814705740b940a1812e0034073407d814201f2045c343011502864c7838b07123aa2047c0e50152376c1918e52811b208c044404798da0222021c047031500be0098a3500850096017802501b9022e26884d880fb01f4044c0a7153a022405287a700021fb44f480a10119022654e808b14de052439b8a9f01462a6c2f3808f0f4e017403a809d152a2a5c044923f1531023e0518a9b153e022c54e8a6f06e21cdc66189e902ae2a540e1808f0012203c09791e31531028e051808a814f029c54f408d811a527202ec04b00b9029e54e8aa10f52029605285ff198601d44f481571529)) (q (ReplayFast.packedGroup 4 0x4ec0a185eb000600244868007003e070c4f98011009207bc0a0809b066e29143c88045034500362f5800300123ee400a4009803e0724003c013000e002400b9419140a00040078585003e006c27b860310da416c0069037079200643d68035229621c4435935f271e2a0200cc0130012001c00b94190002003c00d8ad100322afa00bc9c7002600344e28735001e16142b88009000e007c4de84f5227a21da007c00f002e007439089c6803b003c4e24017801e271400789c70026003439a80090b22005c2f5800f000e000400f85db0ebe26f427a923711824c3c43783c906ce277c808801102b629040279226802f004c007800d0f0a000c3d980090002007c3958541003a21c443589d3036e26f44e389c1138a13d497d852c801f004c003801f00120034a0c8a05206e0f240118021006a1cac3c280030f66000400b815106fe003c0df823116d9003e0098007003e00240069419140a40dc1e48023004200f401a88b9019a04bc00740178026001c00f8009001a506450290370792008c010803d006a22e4066814f06ce0c640be800f802e003a011c00728321cac006878500061ecc23281b68043004c01183bf0f5a13d4560401d8026000c2a08009140a000400f860309ea26f2007c013001a1e1400480030002007c0d9800f0a5a) (q (ReplayFast.packedGroup 2 0x2e0008003001200145678ad9000e27840238003002900160018009121a2b64003801f0bd6003c006806700e201bc02c8a150a9e01a4002800b006e015c07c400f8012001c001837715ad0036001800915b2001c000800d025e003c916858515ae0054390801102d60f2453e93ab07e22b6a007c00d0a8a) (ReplayFast.packedGroup 1 0x1f000e07240018001159e010c00a40018a6e1cac003800300120014567858d15b2000444e8685114a002c53e841d15ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34024 : (runProg 6 (evenMask 217) (s34024,get4 s34024 0) p34024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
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
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h32 h70 h78 h88 h90 h96 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R (R Z5310 u124 124) u126 126),Z985,Z985⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6786,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u16 Z2455 16),Z7418,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z167,Z3794,Z167,Z167⟩,⟨(R u88 Z1125 88),(R (R (R Z5670 u32 32) u96 96) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1889,Z6883,Z1889,Z1889⟩,⟨Z2652,Z7534,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4558 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1306,Z5978,Z1306,Z1306⟩,⟨Z2076,(R Z7006 u70 70),Z2076,Z2076⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7716,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4870,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),Z6514,(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2240 107),Z7158,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3182,Z7817,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5384,Z1018,Z1018⟩,⟨Z1776,Z6808,Z1776,Z1776⟩,⟨(R u113 Z2511 113),Z7449,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨Z1165,(R (R Z5716 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1959,(R Z6915 u70 70),Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z7566,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z417 1),Z4596,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u26 Z1323 26),(R Z6074 u70 70),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u120 Z2092 120),(R Z7030 u70 70),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u26 Z2959 26),Z7740,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4934 u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1500,Z6586,Z1500,Z1500⟩,⟨(R u107 Z2273 107),Z7197,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3261,Z7843,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R (R Z5470 u32 32) u96 96) u124 124),Z1044,Z1044⟩,⟨Z1838,Z6844,Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z7469,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3880,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1186,(R (R (R Z5766 u32 32) u96 96) u126 126),Z1186,Z1186⟩,⟨(R Z1994 u70 70),(R Z6950 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2773 120),Z7604,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z500,(R (R Z4774 u32 32) u96 96),Z500,Z500⟩,⟨Z1389,Z6232,Z1389,Z1389⟩,⟨Z2179,Z7079,Z2179,Z2179⟩,⟨(R u107 Z3044 107),Z7767,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z776,(R (R Z5015 u32 32) u96 96),Z776,Z776⟩,⟨Z1528,Z6698,Z1528,Z1528⟩,⟨(R u109 Z2319 109),Z7250,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,Z5559,Z1091,Z1091⟩,⟨Z1866,Z6864,Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z7491,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z333,(R (R Z4275 u32 32) u96 96),Z333,Z333⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R (R Z5788 u32 32) u96 96) u126 126),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2048,(R Z6990 u70 70),Z2048,Z2048⟩,⟨(R u120 Z2823 120),Z7632,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z565,(R Z4823 u124 124),Z565,Z565⟩,⟨Z1410,Z6374,Z1410,Z1410⟩,⟨(R u43 Z2218 43),Z7128,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3111 45),Z7787,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z5212 u32 32) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1609,Z6742,Z1609,Z1609⟩,⟨(R u45 Z2337 45),Z7289,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R (R Z5353 u32 32) u96 96),Z991,Z991⟩,⟨Z1742,Z6790,Z1742,Z1742⟩,⟨(R Z2484 u80 80),Z7422,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z176,Z3810,Z176,Z176⟩,⟨(R u88 Z1132 88),(R Z5684 u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1924 109),(R Z6891 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2661 120),Z7538,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4568 u32 32) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u26 Z1311 26),Z6008,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2080,(R Z7014 u70 70),Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z7725,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4880 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1467,Z6530,Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z7162,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3232,Z7828,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z1024,(R Z5395 u126 126),Z1024,Z1024⟩,⟨Z1781,Z6813,Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z7453,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),Z5746,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1966,(R Z6935 u70 70),Z1966,Z1966⟩,⟨(R u113 Z2726 113),Z7587,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4632,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1327 26),(R Z6088 u70 70),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2097,(R Z7035 u70 70),Z2097,Z2097⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7752,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4956 u32 32) u96 96),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1507,Z6598,Z1507,Z1507⟩,⟨(R u45 Z2299 45),Z7206,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3265,Z7848,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,Z5483,Z1064,Z1064⟩,⟨Z1847,Z6849,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z7476,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3884,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1191,(R (R (R Z5771 u32 32) u96 96) u124 124),Z1191,Z1191⟩,⟨Z2008,(R Z6960 u70 70),Z2008,Z2008⟩,⟨Z2807,Z7613,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4789 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1393,Z6310,Z1393,Z1393⟩,⟨Z2198,Z7090,Z2198,Z2198⟩,⟨Z3063,Z7775,Z3063,Z3063⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z5020 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1572,(R Z6716 u70 70),Z1572,Z1572⟩,⟨(R u109 Z2323 109),Z7256,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩⟩,⟨⟨⟨Z147,Z3735,Z147,Z147⟩,⟨Z1100,(R Z5570 u126 126),Z1100,Z1100⟩,⟨Z1874,Z6869,Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z7513,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z4379,Z341,Z341⟩,⟨(R u26 Z1257 26),(R Z5794 u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2053,(R Z6994 u70 70),Z2053,Z2053⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7691,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4842,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1415 26),Z6422,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2226 107),Z7136,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),Z7791,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z936,(R (R Z5258 u32 32) u96 96),Z936,Z936⟩,⟨Z1613,Z6749,Z1613,Z1613⟩,⟨(R u109 Z2360 109),Z7402,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R (R Z5375 u32 32) u96 96),Z998,Z998⟩,⟨Z1756,Z6796,Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z7440,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z182,Z3817,Z182,Z182⟩,⟨(R Z1146 u70 70),(R (R Z5705 u124 124) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1936 109),(R Z6896 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2678 u124 124),Z7555,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4578 u32 32) u96 96) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1315 26),(R Z6042 u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2084,(R Z7022 u70 70),Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z7730,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4891 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1489,Z6550,Z1489,Z1489⟩,⟨(R u43 Z2248 43),Z7166,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3237,Z7832,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R (R Z5421 u32 32) u96 96),Z1029,Z1029⟩,⟨(R u43 Z1801 43),Z6830,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),Z7457,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1178 88),(R (R Z5756 u32 32) u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1975,(R Z6939 u70 70),Z1975,Z1975⟩,⟨Z2752,Z7593,Z2752,Z2752⟩⟩,⟨⟨(R u26 Z469 26),(R Z4700 u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1362,Z6118,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7068,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7758,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z750,(R (R Z4992 u32 32) u96 96),Z750,Z750⟩,⟨Z1514,Z6634,Z1514,Z1514⟩,⟨(R u45 Z2309 45),Z7238,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1070,(R (R Z5542 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1853,Z6853,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z7480,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z309,(R (R Z4012 u32 32) u96 96),Z309,Z309⟩,⟨(R u88 Z1230 88),(R (R (R Z5776 u32 32) u96 96) u124 124),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2021,(R Z6965 u70 70),Z2021,Z2021⟩,⟨(R Z2811 u56 56),Z7619,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4793,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1398,Z6334,Z1398,Z1398⟩,⟨Z2203,Z7098,Z2203,Z2203⟩,⟨Z3073,Z7779,Z3073,Z3073⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5044 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1586,(R Z6724 u70 70),Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z7264,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,⟨Z1104,Z5658,Z1104,Z1104⟩,⟨Z1878,Z6873,Z1878,Z1878⟩,⟨(R u113 Z2616 113),Z7522,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,(R (R Z4474 u32 32) u96 96),Z347,Z347⟩,⟨Z1292,(R Z5821 u126 126),Z1292,Z1292⟩,⟨Z2060,(R Z6998 u70 70),Z2060,Z2060⟩,⟨(R u120 Z2874 120),Z7696,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z605,(R (R Z4860 u32 32) u96 96),Z605,Z605⟩,⟨Z1423,Z6438,Z1423,Z1423⟩,⟨(R u107 Z2230 107),Z7140,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u126 126),Z7796,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z959,(R (R Z5271 u32 32) u96 96),Z959,Z959⟩,⟨Z1617,Z6758,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7408,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R (R (R Z5380 u32 32) u96 96) u126 126),Z1005,Z1005⟩,⟨Z1771,Z6802,Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z7445,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z3824,Z187,Z187⟩,⟨Z1161,(R (R Z5711 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1949,(R Z6900 u70 70),Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z7559,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4586 u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u26 Z1319 26),(R Z6058 u70 70),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2088,(R Z7026 u70 70),Z2088,Z2088⟩,⟨Z2946,Z7736,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z664 109),Z4921,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1496,Z6565,Z1496,Z1496⟩,⟨(R u43 Z2252 43),Z7191,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3252,Z7839,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1033 88),(R (R Z5465 u32 32) u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u107 Z1827 107),Z6838,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),Z7464,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1182 88),(R (R Z5761 u32 32) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1990,(R Z6943 u70 70),Z1990,Z1990⟩,⟨(R Z2757 u56 56),Z7599,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z489,Z4739,Z489,Z489⟩,⟨Z1383,Z6194,Z1383,Z1383⟩,⟨Z2175,Z7074,Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z7763,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5002 u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1518,Z6658,Z1518,Z1518⟩,⟨(R u109 Z2314 109),Z7246,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1083,(R (R Z5546 u32 32) u96 96),Z1083,Z1083⟩,⟨Z1859,Z6857,Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z7484,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z323,(R (R Z4214 u32 32) u96 96),Z323,Z323⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R (R Z5781 u32 32) u96 96) u126 126),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2043,(R Z6969 u70 70),Z2043,Z2043⟩,⟨(R u120 Z2818 120),Z7626,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4805,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,Z6346,Z1403,Z1403⟩,⟨(R u43 Z2211 43),Z7106,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3077,Z7783,Z3077,Z3077⟩⟩,⟨⟨Z883,(R Z5055 u124 124),Z883,Z883⟩,⟨Z1590,(R Z6730 u70 70),Z1590,Z1590⟩,⟨(R u45 Z2331 45),Z7282,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3380⟩⟩,⟨⟨⟨Z163,Z3765,Z163,Z163⟩,⟨Z1114,(R (R Z5665 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1885,Z6877,Z1885,Z1885⟩,⟨Z2648,Z7530,Z2648,Z2648⟩⟩,⟨⟨Z351,Z4536,Z351,Z351⟩,⟨(R Z1301 u90 90),(R Z5855 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2072 u56 56),(R Z7002 u70 70),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7704,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4865 u32 32) u96 96) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1433,Z6494,Z1433,Z1433⟩,⟨(R u107 Z2235 107),Z7146,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3176,Z7806,Z3176,Z3176⟩⟩,⟨⟨Z970,(R (R Z5276 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1621 u96 96),Z6780,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7413,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,(R (R Z5317 u32 32) u96 96),Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6787,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2456,Z7419,Z2456,Z2456⟩⟩,⟨⟨Z172,Z3795,Z172,Z172⟩,⟨Z1126,(R (R Z5671 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1890,(R Z6886 u70 70),Z1890,Z1890⟩,⟨(R Z2653 u56 56),Z7535,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z357,(R (R Z4560 u32 32) u96 96),Z357,Z357⟩,⟨(R u26 Z1308 26),Z5986,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2077,(R Z7007 u70 70),Z2077,Z2077⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7717,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4873 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),Z6518,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u107 Z2241 107),Z7159,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3184,Z7821,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1020 88),Z5385,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1778,Z6809,Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z7450,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3858,Z192,Z192⟩,⟨Z1166,(R Z5723 u126 126),Z1166,Z1166⟩,⟨Z1962,(R Z6916 u70 70),Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z7578,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4604,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1324 26),(R Z6078 u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2093,(R Z7031 u70 70),Z2093,Z2093⟩,⟨(R u26 Z2962 26),Z7746,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4942 u32 32) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1501,Z6588,Z1501,Z1501⟩,⟨(R u107 Z2275 107),Z7200,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3262,Z7844,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1045,(R (R (R Z5471 u32 32) u96 96) u126 126),Z1045,Z1045⟩,⟨Z1840,Z6846,Z1840,Z1840⟩,⟨(R u49 Z2530 49),Z7473,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3881,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1187,(R (R Z5767 u32 32) u96 96),Z1187,Z1187⟩,⟨(R Z1995 u70 70),(R Z6953 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2776 120),Z7608,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4781 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,Z6298,Z1390,Z1390⟩,⟨Z2195,Z7080,Z2195,Z2195⟩,⟨(R u107 Z3045 107),Z7768,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5016 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u26 Z1537 26),Z6700,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2320 109),Z7251,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,(R Z5564 u126 126),Z1093,Z1093⟩,⟨Z1867,Z6865,Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z7492,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,(R (R Z4276 u32 32) u96 96),Z334,Z334⟩,⟨(R (R u88 Z1248 88) u96 96),Z5789,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2049,(R Z6991 u70 70),Z2049,Z2049⟩,⟨Z2833,Z7688,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),(R Z4824 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,Z6406,Z1411,Z1411⟩,⟨(R u43 Z2222 43),Z7131,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3115 45),Z7788,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z932,(R (R Z5225 u32 32) u96 96),Z932,Z932⟩,⟨Z1610,Z6743,Z1610,Z1610⟩,⟨(R u109 Z2356 109),Z7292,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z5356,Z992,Z992⟩,⟨Z1746,Z6791,Z1746,Z1746⟩,⟨(R Z2485 u80 80),Z7434,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z177,Z3811,Z177,Z177⟩,⟨(R u88 Z1134 88),(R Z5685 u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1925 109),(R Z6892 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2666 120),Z7541,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4569 u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1312 26),Z6026,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u120 Z2081 120),(R Z7015 u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2916,Z7726,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4884,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1468,Z6532,Z1468,Z1468⟩,⟨(R u43 Z2245 43),Z7163,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3234,Z7829,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1026 88),Z5402,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1782,Z6814,Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z7454,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3862,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1175 88),(R (R Z5753 u32 32) u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1967,(R Z6936 u70 70),Z1967,Z1967⟩,⟨Z2731,Z7588,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z449 65),Z4648,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1333 26),(R Z6094 u70 70),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7036 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7753,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z724,(R (R Z4969 u32 32) u96 96),Z724,Z724⟩,⟨Z1509,Z6599,Z1509,Z1509⟩,⟨(R u45 Z2300 45),Z7210,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3267,Z7850,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨Z1065,(R Z5485 u124 124),Z1065,Z1065⟩,⟨Z1849,Z6850,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z7477,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3885,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1192,(R (R (R Z5772 u32 32) u96 96) u126 126),Z1192,Z1192⟩,⟨Z2017,(R Z6961 u70 70),Z2017,Z2017⟩,⟨(R Z2808 u56 56),Z7616,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4790,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1394,Z6312,Z1394,Z1394⟩,⟨Z2199,Z7093,Z2199,Z2199⟩,⟨Z3065,Z7776,Z3065,Z3065⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5021,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,(R Z6720 u70 70),Z1583,Z1583⟩,⟨(R u109 Z2324 109),Z7260,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩⟩,⟨⟨⟨Z148,Z3756,Z148,Z148⟩,⟨Z1101,(R Z5578 u124 124),Z1101,Z1101⟩,⟨Z1875,Z6870,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z7517,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,(R (R Z4382 u32 32) u96 96),Z343,Z343⟩,⟨(R u26 Z1258 26),Z5797,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2054,(R Z6995 u70 70),Z2054,Z2054⟩,⟨(R u120 Z2871 120),Z7692,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z589,(R Z4847 u126 126),Z589,Z589⟩,⟨(R u26 Z1416 26),Z6426,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2227 107),Z7137,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),Z7792,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z941,(R (R Z5268 u32 32) u96 96),Z941,Z941⟩,⟨Z1614,Z6750,Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7405,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R (R Z5376 u32 32) u96 96),Z999,Z999⟩,⟨Z1768,Z6797,Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z7442,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3818,Z184,Z184⟩,⟨Z1148,(R (R Z5708 u32 32) u96 96),Z1148,Z1148⟩,⟨Z1939,(R Z6897 u70 70),Z1939,Z1939⟩,⟨Z2681,Z7556,Z2681,Z2681⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4580 u32 32) u96 96) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1316 26),(R Z6044 u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u120 Z2085 120),(R Z7023 u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u113 Z2934 113),Z7732,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4901 u124 124) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1490,Z6554,Z1490,Z1490⟩,⟨(R u43 Z2249 43),Z7169,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3241,Z7833,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z5444 u32 32) u96 96),Z1030,Z1030⟩,⟨(R u107 Z1815 107),Z6833,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z7458,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),(R (R (R Z5758 u32 32) u96 96) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1980,(R Z6940 u70 70),Z1980,Z1980⟩,⟨Z2754,Z7595,Z2754,Z2754⟩⟩,⟨⟨(R u26 Z475 26),(R Z4704 u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1365,Z6165,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7069,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,Z7759,Z2999,Z2999⟩⟩,⟨⟨Z761,Z4993,Z761,Z761⟩,⟨Z1515,Z6638,Z1515,Z1515⟩,⟨(R u45 Z2311 45),Z7239,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R (R Z5543 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1856,Z6854,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z7481,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z310,(R (R Z4082 u32 32) u96 96),Z310,Z310⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R (R Z5777 u32 32) u96 96) u126 126),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2032,(R Z6966 u70 70),Z2032,Z2032⟩,⟨(R Z2812 u56 56),Z7622,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4794,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1399,Z6336,Z1399,Z1399⟩,⟨Z2204,Z7101,Z2204,Z2204⟩,⟨Z3074,Z7780,Z3074,Z3074⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5045 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1587,(R Z6725 u70 70),Z1587,Z1587⟩,⟨(R u109 Z2328 109),Z7271,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩⟩,⟨⟨⟨Z160,Z3761,Z160,Z160⟩,⟨Z1105,(R Z5661 u126 126),Z1105,Z1105⟩,⟨Z1879,Z6874,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z7526,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z348,(R (R Z4476 u32 32) u96 96),Z348,Z348⟩,⟨Z1293,(R Z5837 u126 126),Z1293,Z1293⟩,⟨Z2062,(R Z6999 u70 70),Z2062,Z2062⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7700,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z606,(R (R Z4861 u32 32) u96 96),Z606,Z606⟩,⟨(R u26 Z1427 26),Z6442,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2232 107),Z7141,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3169,Z7797,Z3169,Z3169⟩⟩,⟨⟨Z960,(R (R Z5272 u32 32) u96 96),Z960,Z960⟩,⟨Z1618,Z6762,Z1618,Z1618⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7409,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,(R (R Z5381 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1772,Z6803,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z7446,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z188,Z3825,Z188,Z188⟩,⟨Z1162,(R (R Z5712 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1953,(R Z6906 u70 70),Z1953,Z1953⟩,⟨(R u113 Z2712 113),Z7560,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4588 u32 32) u96 96),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1320 26),(R Z6062 u70 70),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u120 Z2089 120),(R Z7027 u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2947,Z7737,Z2947,Z2947⟩⟩,⟨⟨(R u78 Z703 78),Z4923,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1497,Z6568,Z1497,Z1497⟩,⟨(R u107 Z2269 107),Z7192,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3255,Z7840,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1034 88),(R (R Z5466 u32 32) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u107 Z1828 107),Z6839,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),Z7466,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3876,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u88 Z1183 88),(R (R Z5762 u32 32) u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1991 u70 70),(R Z6944 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2759,Z7600,Z2759,Z2759⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4741 u32 32) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1385,Z6206,Z1385,Z1385⟩,⟨Z2176,Z7076,Z2176,Z2176⟩,⟨(R u107 Z3037 107),Z7764,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5012 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1519,Z6686,Z1519,Z1519⟩,⟨(R u109 Z2315 109),Z7247,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1088,(R (R (R Z5548 u32 32) u96 96) u124 124),Z1088,Z1088⟩,⟨Z1862,Z6858,Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z7485,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,(R (R Z4216 u32 32) u96 96),Z328,Z328⟩,⟨(R u88 Z1239 88),(R (R Z5782 u32 32) u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2044,(R Z6970 u70 70),Z2044,Z2044⟩,⟨(R u120 Z2819 120),Z7628,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4815,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1407,Z6348,Z1407,Z1407⟩,⟨(R u43 Z2212 43),Z7118,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3078,Z7784,Z3078,Z3078⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z5198 u32 32) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1591,Z6733,Z1591,Z1591⟩,⟨(R u45 Z2332 45),Z7285,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3384⟩⟩,⟨⟨⟨Z164,Z3767,Z164,Z164⟩,⟨Z1115,(R (R Z5666 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1886,Z6879,Z1886,Z1886⟩,⟨(R Z2649 u56 56),Z7531,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z352,(R Z4546 u126 126),Z352,Z352⟩,⟨(R Z1302 u90 90),(R (R Z5866 u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2073 u56 56),(R Z7003 u70 70),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7708,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4866 u32 32) u96 96) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,Z6496,Z1447,Z1447⟩,⟨(R u107 Z2237 107),Z7148,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3179,Z7811,Z3179,Z3179⟩⟩,⟨⟨Z971,(R Z5295 u124 124),Z971,Z971⟩,⟨(R Z1622 u96 96),Z6782,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7414,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,(R (R Z5330 u32 32) u96 96),Z988,Z988⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6788,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,Z7420,Z2482,Z2482⟩⟩,⟨⟨Z173,Z3799,Z173,Z173⟩,⟨Z1128,Z5672,Z1128,Z1128⟩,⟨(R u45 Z1892 45),(R Z6887 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2654 u56 56),Z7536,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4564 u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1309 26),Z5990,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u120 Z2078 120),(R Z7008 u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2887 120),Z7721,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4874 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),Z6526,(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨Z2242,Z7160,Z2242,Z2242⟩,⟨Z3211,Z7822,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1021 88),Z5392,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1779,Z6811,Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z7451,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3859,Z193,Z193⟩,⟨Z1167,(R Z5730 u126 126),Z1167,Z1167⟩,⟨Z1964,(R Z6932 u70 70),Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z7584,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1325 26),(R Z6082 u70 70),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u120 Z2094 120),(R Z7032 u70 70),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u26 Z2965 26),Z7747,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4946,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1503,Z6594,Z1503,Z1503⟩,⟨(R u107 Z2277 107),Z7201,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3263,Z7845,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5472 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1841,Z6847,Z1841,Z1841⟩,⟨(R u49 Z2531 49),Z7474,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨Z1188,(R (R Z5768 u32 32) u96 96),Z1188,Z1188⟩,⟨Z1996,(R Z6955 u70 70),Z1996,Z1996⟩,⟨(R Z2785 u126 126),Z7611,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4782 u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1391,Z6306,Z1391,Z1391⟩,⟨Z2196,Z7081,Z2196,Z2196⟩,⟨(R Z3047 u124 124),Z7771,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5018 u32 32) u96 96) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u78 Z1553 78),Z6710,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2321 109),Z7253,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3721,Z139,Z139⟩,⟨Z1094,Z5567,Z1094,Z1094⟩,⟨Z1870,Z6867,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z7500,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z335,(R (R Z4330 u32 32) u96 96),Z335,Z335⟩,⟨Z1254,Z5791,Z1254,Z1254⟩,⟨Z2050,(R Z6992 u70 70),Z2050,Z2050⟩,⟨Z2839,Z7689,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4839 u32 32) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1412,Z6410,Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z7133,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),Z7789,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5232 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1611,Z6745,Z1611,Z1611⟩,⟨(R u109 Z2357 109),Z7398,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R (R Z5373 u32 32) u96 96),Z993,Z993⟩,⟨Z1754,Z6792,Z1754,Z1754⟩,⟨(R Z2486 u80 80),Z7435,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z178,Z3813,Z178,Z178⟩,⟨(R u88 Z1136 88),(R Z5699 u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1930 109),(R Z6893 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2667 120),Z7551,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,(R (R Z4570 u32 32) u96 96),Z366,Z366⟩,⟨(R u26 Z1313 26),Z6028,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2082,(R Z7020 u70 70),Z2082,Z2082⟩,⟨(R u113 Z2921 113),Z7728,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4886 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1471,Z6534,Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z7164,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3235,Z7830,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1027 88),(R Z5405 u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1784,Z6816,Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z7455,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1176 88),(R (R Z5754 u32 32) u96 96),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1969,(R Z6937 u70 70),Z1969,Z1969⟩,⟨Z2734,Z7590,Z2734,Z2734⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1360,(R Z6098 u70 70),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7043,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7755,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z727 16),Z4972,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1510,Z6600,Z1510,Z1510⟩,⟨(R u45 Z2301 45),Z7217,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3270,Z7851,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1067,(R (R Z5522 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1850,Z6851,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z7478,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,(R (R Z4010 u32 32) u96 96),Z300,Z300⟩,⟨Z1193,(R (R Z5773 u32 32) u96 96),Z1193,Z1193⟩,⟨Z2018,(R Z6962 u70 70),Z2018,Z2018⟩,⟨(R Z2809 u56 56),Z7617,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4791,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1395,Z6314,Z1395,Z1395⟩,⟨Z2201,Z7094,Z2201,Z2201⟩,⟨Z3067,Z7777,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5023,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,(R Z6721 u70 70),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z7261,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩⟩,⟨⟨⟨Z154,Z3758,Z154,Z154⟩,⟨Z1102,Z5580,Z1102,Z1102⟩,⟨Z1876,Z6871,Z1876,Z1876⟩,⟨(R u113 Z2613 113),Z7520,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,(R (R Z4384 u32 32) u96 96),Z344,Z344⟩,⟨Z1273,(R (R Z5814 u124 124) u126 126),Z1273,Z1273⟩,⟨Z2056,(R Z6996 u70 70),Z2056,Z2056⟩,⟨(R u120 Z2872 120),Z7693,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z593,(R (R Z4849 u32 32) u96 96),Z593,Z593⟩,⟨(R u26 Z1417 26),Z6430,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2228 107),Z7138,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),Z7793,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z957,(R (R Z5269 u32 32) u96 96),Z957,Z957⟩,⟨Z1615,Z6753,Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7406,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R (R Z5377 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1769,Z6800,Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z7443,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3820,Z185,Z185⟩,⟨Z1159,(R (R Z5709 u32 32) u96 96),Z1159,Z1159⟩,⟨Z1943,(R Z6898 u70 70),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7557,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,(R (R (R Z4582 u32 32) u96 96) u126 126),Z386,Z386⟩,⟨(R u26 Z1317 26),(R Z6046 u70 70),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2086,(R Z7024 u70 70),Z2086,Z2086⟩,⟨(R u113 Z2937 113),Z7734,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4902 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1493,Z6562,Z1493,Z1493⟩,⟨(R u43 Z2250 43),Z7171,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3244,Z7834,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R Z5454 u32 32) u96 96),Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z6834,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z7459,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R (R (R Z5759 u32 32) u96 96) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1981,(R Z6941 u70 70),Z1981,Z1981⟩,⟨(R Z2755 u56 56),Z7596,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u26 Z479 26),Z4734,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1368,Z6178,Z1368,Z1368⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7072,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3005 43),Z7761,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z764,Z4994,Z764,Z764⟩,⟨Z1516,Z6646,Z1516,Z1516⟩,⟨(R u45 Z2312 45),Z7242,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1077,(R (R Z5544 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1857,Z6855,Z1857,Z1857⟩,⟨(R u113 Z2555 113),Z7482,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,(R (R Z4084 u32 32) u96 96),Z320,Z320⟩,⟨(R u88 Z1233 88),(R (R Z5778 u32 32) u96 96),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2035,(R Z6967 u70 70),Z2035,Z2035⟩,⟨(R u120 Z2815 120),Z7623,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4798,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1400,Z6342,Z1400,Z1400⟩,⟨Z2205,Z7102,Z2205,Z2205⟩,⟨Z3075,Z7781,Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5048 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,(R Z6727 u70 70),Z1588,Z1588⟩,⟨Z2329,Z7277,Z2329,Z2329⟩,Z3375⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨Z1112,(R (R Z5663 u32 32) u96 96),Z1112,Z1112⟩,⟨Z1882,Z6875,Z1882,Z1882⟩,⟨Z2626,Z7527,Z2626,Z2626⟩⟩,⟨⟨Z349,(R (R Z4514 u32 32) u96 96),Z349,Z349⟩,⟨Z1296,Z5838,Z1296,Z1296⟩,⟨Z2064,(R Z7000 u70 70),Z2064,Z2064⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7701,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z607,(R (R Z4862 u32 32) u96 96),Z607,Z607⟩,⟨(R u26 Z1428 26),Z6446,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2233 107),Z7142,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3171,Z7798,Z3171,Z3171⟩⟩,⟨⟨Z962,(R (R (R Z5274 u32 32) u96 96) u124 124),Z962,Z962⟩,⟨(R Z1619 u96 96),Z6763,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7410,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1016 88),Z5382,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1774,Z6804,Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z7447,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3830,Z189,Z189⟩,⟨Z1163,(R (R (R Z5714 u32 32) u96 96) u124 124),Z1163,Z1163⟩,⟨Z1955,(R Z6907 u70 70),Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z7563,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z4589,Z406,Z406⟩,⟨(R u26 Z1321 26),(R Z6066 u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2090,(R Z7028 u70 70),Z2090,Z2090⟩,⟨(R u26 Z2950 26),Z7738,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4927 u32 32) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1498,Z6574,Z1498,Z1498⟩,⟨(R u107 Z2270 107),Z7193,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3258,Z7841,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1039,(R (R Z5467 u32 32) u96 96),Z1039,Z1039⟩,⟨Z1833,Z6842,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z7467,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨(R u88 Z1184 88),(R (R Z5763 u32 32) u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1992 u70 70),(R Z6945 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2763 120),Z7601,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u78 Z496 78),Z4745,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1387,Z6214,Z1387,Z1387⟩,⟨Z2177,Z7077,Z2177,Z2177⟩,⟨(R u107 Z3041 107),Z7765,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5013 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1524 26),Z6688,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2316 109),Z7248,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1089,(R (R (R Z5549 u32 32) u96 96) u126 126),Z1089,Z1089⟩,⟨Z1863,Z6862,Z1863,Z1863⟩,⟨Z2574,Z7487,Z2574,Z2574⟩⟩,⟨⟨Z330,Z4236,Z330,Z330⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R (R Z5786 u32 32) u96 96) u124 124) u126 126),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2046,(R Z6982 u70 70),Z2046,Z2046⟩,⟨(R u120 Z2821 120),Z7629,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4816 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1408,Z6350,Z1408,Z1408⟩,⟨(R u43 Z2213 43),Z7120,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3105,Z7785,Z3105,Z3105⟩⟩,⟨⟨Z906,Z5201,Z906,Z906⟩,⟨Z1592,Z6734,Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z7286,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388⟩⟩,⟨⟨⟨Z165,Z3773,Z165,Z165⟩,⟨(R u88 Z1122 88),(R (R Z5667 u32 32) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1887,Z6880,Z1887,Z1887⟩,⟨(R Z2650 u56 56),Z7532,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z353,(R (R Z4554 u32 32) u96 96),Z353,Z353⟩,⟨(R Z1304 u90 90),(R Z5867 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2074 u56 56),(R Z7004 u70 70),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2883 120),Z7710,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4867 u32 32) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1460 u90 90) u96 96),Z6498,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2238 107),Z7151,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3180,Z7813,Z3180,Z3180⟩⟩,⟨⟨Z983,(R Z5300 u124 124),Z983,Z983⟩,⟨(R Z1623 u96 96),Z6783,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7415,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,Z5333,Z989,Z989⟩,⟨Z1731,Z6789,Z1731,Z1731⟩,⟨(R Z2483 u80 80),Z7421,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z175,Z3800,Z175,Z175⟩,⟨Z1130,Z5680,Z1130,Z1130⟩,⟨(R u109 Z1918 109),(R Z6888 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2660 120),Z7537,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z360,(R (R Z4566 u32 32) u96 96),Z360,Z360⟩,⟨(R u26 Z1310 26),Z6006,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2079,(R Z7012 u70 70),Z2079,Z2079⟩,⟨Z2893,Z7722,Z2893,Z2893⟩⟩,⟨⟨(R Z639 u14 14),Z4876,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1466,Z6528,Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z7161,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3220,Z7826,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1022 88),(R Z5394 u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1780,Z6812,Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z7452,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1168,(R Z5741 u126 126),Z1168,Z1168⟩,⟨Z1965,(R Z6933 u70 70),Z1965,Z1965⟩,⟨(R u113 Z2725 113),Z7586,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4624,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1326 26),(R Z6086 u70 70),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u120 Z2095 120),(R Z7033 u70 70),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7750,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4947,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1506,Z6597,Z1506,Z1506⟩,⟨(R u45 Z2297 45),Z7205,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3264,Z7847,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1063,Z5473,Z1063,Z1063⟩,⟨Z1843,Z6848,Z1843,Z1843⟩,⟨(R u49 Z2532 49),Z7475,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3883,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1190,(R (R Z5769 u32 32) u96 96),Z1190,Z1190⟩,⟨Z2006,(R Z6958 u70 70),Z2006,Z2006⟩,⟨Z2787,Z7612,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),Z4785,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1392,Z6308,Z1392,Z1392⟩,⟨Z2197,Z7086,Z2197,Z2197⟩,⟨Z3057,Z7772,Z3057,Z3057⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5019 u32 32) u96 96) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6712,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2322 109),Z7255,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1095,(R Z5569 u124 124),Z1095,Z1095⟩,⟨Z1873,Z6868,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z7512,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,(R (R Z4332 u32 32) u96 96),Z340,Z340⟩,⟨(R u26 Z1255 26),(R Z5793 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2051,(R Z6993 u70 70),Z2051,Z2051⟩,⟨(R u120 Z2868 120),Z7690,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z579,Z4840,Z579,Z579⟩,⟨Z1413,Z6414,Z1413,Z1413⟩,⟨(R u43 Z2225 43),Z7135,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),Z7790,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5248 u32 32) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1612,Z6746,Z1612,Z1612⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7401,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R (R Z5374 u32 32) u96 96),Z997,Z997⟩,⟨Z1755,Z6795,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z7438,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z181,Z3816,Z181,Z181⟩,⟨Z1139,Z5701,Z1139,Z1139⟩,⟨(R u109 Z1931 109),(R Z6895 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2673 120),Z7552,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4572 u32 32) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1314 26),(R Z6034 u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u120 Z2083 120),(R Z7021 u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2924 113),Z7729,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4887 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,Z6542,Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z7165,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3236,Z7831,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1028 88),(R (R Z5415 u124 124) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u43 Z1789 43),Z6817,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z7456,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1177 88),(R (R Z5755 u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1970,(R Z6938 u70 70),Z1970,Z1970⟩,⟨Z2743,Z7592,Z2743,Z2743⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨Z1361,(R Z6100 u70 70),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7051,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7757,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4976 u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1513,Z6630,Z1513,Z1513⟩,⟨(R u45 Z2308 45),Z7226,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3276,Z7852,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1068,(R (R Z5532 u32 32) u96 96),Z1068,Z1068⟩,⟨Z1852,Z6852,Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z7479,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,(R (R Z4011 u32 32) u96 96),Z308,Z308⟩,⟨(R u88 Z1228 88),(R (R Z5774 u32 32) u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2020,(R Z6963 u70 70),Z2020,Z2020⟩,⟨(R Z2810 u56 56),Z7618,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4792,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,Z6316,Z1397,Z1397⟩,⟨Z2202,Z7097,Z2202,Z2202⟩,⟨Z3070,Z7778,Z3070,Z3070⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5042,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1585,(R Z6722 u70 70),Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z7263,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,⟨Z1103,(R (R Z5653 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1877,Z6872,Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z7521,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z346,Z4392,Z346,Z346⟩,⟨Z1280,Z5818,Z1280,Z1280⟩,⟨Z2058,(R Z6997 u70 70),Z2058,Z2058⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7695,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z599,(R (R Z4859 u32 32) u96 96),Z599,Z599⟩,⟨Z1422,Z6434,Z1422,Z1422⟩,⟨(R u107 Z2229 107),Z7139,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),Z7795,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z958,(R (R Z5270 u32 32) u96 96),Z958,Z958⟩,⟨Z1616,Z6755,Z1616,Z1616⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7407,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R (R (R Z5379 u32 32) u96 96) u124 124),Z1004,Z1004⟩,⟨Z1770,Z6801,Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z7444,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z186,Z3821,Z186,Z186⟩,⟨Z1160,(R (R Z5710 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1944,(R Z6899 u70 70),Z1944,Z1944⟩,⟨(R u49 Z2688 49),Z7558,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u88 Z389 88),(R (R (R Z4584 u32 32) u96 96) u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u26 Z1318 26),(R Z6050 u70 70),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u120 Z2087 120),(R Z7025 u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2942,Z7735,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z663 109),(R Z4903 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1494,Z6564,Z1494,Z1494⟩,⟨(R u43 Z2251 43),Z7172,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3250,Z7836,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1032 88),(R (R Z5464 u32 32) u96 96),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u107 Z1819 107),Z6837,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),Z7460,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1181 88),(R (R Z5760 u32 32) u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1986,(R Z6942 u70 70),Z1986,Z1986⟩,⟨(R Z2756 u56 56),Z7597,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4735,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1371,Z6182,Z1371,Z1371⟩,⟨Z2155,Z7073,Z2155,Z2155⟩,⟨(R u43 Z3009 43),Z7762,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z767,Z4997,Z767,Z767⟩,⟨Z1517,Z6650,Z1517,Z1517⟩,⟨(R u109 Z2313 109),Z7244,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1082,(R (R Z5545 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1858,Z6856,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z7483,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z321,(R Z4112 u124 124),Z321,Z321⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R (R Z5780 u32 32) u96 96) u124 124),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2038,(R Z6968 u70 70),Z2038,Z2038⟩,⟨(R u120 Z2816 120),Z7624,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4803 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1401,Z6344,Z1401,Z1401⟩,⟨Z2206,Z7103,Z2206,Z2206⟩,⟨Z3076,Z7782,Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5054 u124 124) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1589,(R Z6729 u70 70),Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z7281,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨Z1113,(R (R Z5664 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1884,Z6876,Z1884,Z1884⟩,⟨Z2628,Z7529,Z2628,Z2628⟩⟩,⟨⟨Z350,(R (R Z4516 u32 32) u96 96),Z350,Z350⟩,⟨Z1299,(R Z5854 u124 124),Z1299,Z1299⟩,⟨Z2067,(R Z7001 u70 70),Z2067,Z2067⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7703,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z611,(R (R Z4863 u32 32) u96 96),Z611,Z611⟩,⟨(R u26 Z1429 26),Z6448,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2234 107),Z7144,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3173,Z7803,Z3173,Z3173⟩⟩,⟨⟨Z967,(R (R (R Z5275 u32 32) u96 96) u126 126),Z967,Z967⟩,⟨(R Z1620 u96 96),Z6779,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7412,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,Z5383,Z1017,Z1017⟩,⟨Z1775,Z6805,Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z7448,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z190,Z3835,Z190,Z190⟩,⟨Z1164,(R (R (R Z5715 u32 32) u96 96) u126 126),Z1164,Z1164⟩,⟨Z1956,(R Z6913 u70 70),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7565,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4592,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1322 26),(R Z6068 u70 70),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u120 Z2091 120),(R Z7029 u70 70),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2958,Z7739,Z2958,Z2958⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4930,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1499,Z6582,Z1499,Z1499⟩,⟨(R u107 Z2272 107),Z7196,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3260,Z7842,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z5468 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1837,Z6843,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z7468,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z3879,Z263,Z263⟩,⟨Z1185,(R (R (R Z5765 u32 32) u96 96) u124 124),Z1185,Z1185⟩,⟨(R Z1993 u70 70),(R Z6949 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2772 120),Z7602,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 Z498 78),Z4768,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,Z6218,Z1388,Z1388⟩,⟨Z2178,Z7078,Z2178,Z2178⟩,⟨(R u107 Z3042 107),Z7766,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z5014 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1526 26),Z6694,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2317 109),Z7249,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1090,(R (R Z5550 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1864,Z6863,Z1864,Z1864⟩,⟨Z2575,Z7488,Z2575,Z2575⟩⟩,⟨⟨Z331,(R Z4244 u124 124),Z331,Z331⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R (R Z5787 u32 32) u96 96) u124 124),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2047,(R Z6988 u70 70),Z2047,Z2047⟩,⟨(R u120 Z2822 120),Z7631,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z559,Z4818,Z559,Z559⟩,⟨Z1409,Z6366,Z1409,Z1409⟩,⟨(R u43 Z2217 43),Z7126,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3108 45),Z7786,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z930 u90 90),Z5203,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1598,Z6739,Z1598,Z1598⟩,⟨(R u45 Z2335 45),Z7288,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3390⟩⟩,⟨⟨⟨Z166,Z3793,Z166,Z166⟩,⟨(R u88 Z1123 88),(R (R (R Z5669 u32 32) u96 96) u124 124),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1888,Z6882,Z1888,Z1888⟩,⟨(R Z2651 u56 56),Z7533,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z354,(R (R Z4556 u32 32) u96 96),Z354,Z354⟩,⟨(R Z1305 u90 90),Z5962,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2075 u56 56),(R Z7005 u70 70),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7711,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z615,Z4868,Z615,Z615⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),Z6506,(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2239 107),Z7153,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3181,Z7814,Z3181,Z3181⟩⟩,⟨⟨Z984,(R Z5301 u126 126),Z984,Z984⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6784,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z7417,Z2435,Z2435⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34024 ok34024)
