import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s27446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 128104984289445) (lf 9298239963929923944478) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906121) (lf 8265096213702441074752) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788193594314408036) (lf 101165807632404) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1006739467) (lf 107212987285534) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 9298239969427482083368) (lf 62126769446953) (lf 62126769446953)) (node (lf 925769) (lf 950352989393338382) (lf 925769) (lf 925769)) (node (lf 1990771) (lf 130852622024764) (lf 1990771) (lf 1990771))) (node (node (lf 1499287) (lf 900827140340645946) (lf 1499287) (lf 1499287)) (node (lf 1405189058732695592) (lf 918836583665713198) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1126020867216195738) (lf 6051171642093026263048) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16980599027) (lf 8707691961886615994416) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 8855193846986918133790) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 9150503894947532996662) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 6494001588452941152268) (lf 15906676933) (lf 15906676933)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318601250) (lf 918826688060964904) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 140748495519780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 1008898681950724136) (lf 11610988683) (lf 11610988683)) (node (lf 11289920815357227327522) (lf 1080963977670688822) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 974937) (lf 116010826072120) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 140753461575790) (lf 16980549875) (lf 16980549875))) (node (node (lf 118759605059720) (lf 927848738507571264) (lf 118759605059720) (lf 118759605059720)) (node (lf 16711688377) (lf 1080973869248479278) (lf 16711688377) (lf 16711688377)) (node (lf 1810637) (lf 1062937482117349384) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 7231979458684443410482) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412490009117514285188) (lf 900806791724908574) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231053472) (lf 7822284280641524072506) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911047) (lf 8781695091172493295628) (lf 16040911047) (lf 16040911047)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 7527109343968265453608) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 8855392030659290234956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 93469226270762) (lf 16175194343) (lf 16175194343))) (node (node (lf 113810124955787) (lf 102265520603182) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152768077988) (lf 918844286689706056) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777753) (lf 1062965521945559082) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 6494019617145101828134) (lf 2040055) (lf 2040055))) (node (node (lf 10805797005) (lf 1008918479804039244) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078618) (lf 1135023662652096558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942187) (lf 8560081958509419560968) (lf 942187) (lf 942187)) (node (lf 140753999085758) (lf 1153051260133146692) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 31338833174565) (lf 7084387480700872769566) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 9298077849736501100602) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803301) (lf 6493992582353198022670) (lf 136905372803301) (lf 136905372803301)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 7600977385056530694184) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510207053) (lf 9298276019115222040654) (lf 6510207053) (lf 6510207053)) (node (lf 7584161841) (lf 97867272781874) (lf 7584161841) (lf 7584161841))) (node (node (lf 401421) (lf 878304194132918326) (lf 401421) (lf 401421)) (node (lf 101717107957927) (lf 1117015864433901664) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040025) (lf 17180549180) (lf 2040025) (lf 2040025)) (node (lf 141303956300009) (lf 6789194546121779052586) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 105014032031887) (lf 1117009268907638868) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 7600923349557583544374) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 6493893502061884063756) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 57728186064937) (lf 8855337962174994251806) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503843527) (lf 7600959383852160712768) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 8707655914397899292686) (lf 7315742795) (lf 7315742795)) (lf 3522875)))) (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 101716705222793) (lf 864785697729937448) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262138234951729288) (lf 9150593972437638709312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091627) (lf 17181179924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 1008913529518686238) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766697) (lf 112161729380398) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 116008006680590) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1044939577892864062) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 927843788759089210) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 1080966172666970158) (lf 16711622839) (lf 16711622839)) (node (lf 8389402717) (lf 8559928836122088685576) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 1098975073886765104) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 819749700785061918) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 9298086854736732602422) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 8781415867995595816972) (lf 15369543845) (lf 15369543845)) (lf 3522833))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 1134999473395974184) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167947789) (lf 9150539933640156676168) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007368016167084) (lf 828753601639153702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758472325) (lf 11544059950) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 918836590108311610) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038938879508502) (lf 17181179987) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980582645) (lf 8560036937906308562980) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080595987) (lf 1008913531800387648) (lf 2080595987) (lf 2080595987)) (node (lf 34638710399019) (lf 954875276826345518) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 6272631650169745866760) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910172) (lf 140749836877880) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88858040197222780681601030) (lf 1080950779504082974) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 9298023806540972556346) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1071934784021889038) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861))) (node (node (node (lf 882795696314450053) (lf 3244399) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130303739076749) (lf 9150422822457658785832) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 140748898172970) (lf 16040911055) (lf 16040911055))) (node (node (lf 113259295359110) (lf 109964249595950) (lf 113259295359110) (lf 113259295359110)) (node (lf 1499191) (lf 1135017068803883080) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 950357389721616432) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 8560054953404329705510) (lf 16577880247) (lf 16577880247))) (node (node (lf 14765260954) (lf 1135019269370642508) (lf 14765260954) (lf 14765260954)) (node (lf 68723839311931) (lf 1117024657037197358) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 8560090965708674318344) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 1153051262549065832) (lf 17249050849) (lf 17249050849))) (node (node (lf 26940786663433) (lf 8264979101420431556638) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 9150512904345811009594) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474212521) (lf 7010510423617259749390) (lf 128108474212521) (lf 128108474212521)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 9150503887250951602216) (lf 61027123585067) (lf 61027123585067)) (node (lf 7583948873) (lf 9150666041026793046100) (lf 7583948873) (lf 7583948873)) (node (lf 141303419363561) (lf 140749435043890) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 918834390481076278) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 1135043457082949752) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007643) (lf 1099008065611399276) (lf 1007643) (lf 1007643)) (node (lf 136905641238713) (lf 8707664936990316838954) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 855771900802187406) (lf 1117015865977405536) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953575611) (lf 9150449851752004452406) (lf 12953575611) (lf 12953575611)) (node (lf 7047258149) (lf 1152999579327774732) (lf 7047258149) (lf 7047258149)) (lf 3162371)) (node (node (lf 97318121824421) (lf 8265060166213724373022) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 9150485886046581620800) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1153019370671587342) (lf 16040960235) (lf 16040960235)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 954857690277511208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99740291179273090748661770) (lf 7600977402648716738632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900154029) (lf 765702107344224292) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10403045515) (lf 92369915854888) (lf 10403045515) (lf 10403045515)) (node (lf 105564995944616) (lf 131952938975278) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327135043605) (lf 116010288283668) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 140750240350270) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416376969) (lf 1008913531397734458) (lf 12416376969) (lf 12416376969)) (node (lf 136901614297257) (lf 954868679756480558) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305045) (lf 747685508200841224) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 8781532981377116962864) (lf 2072701) (lf 2072701))) (node (node (lf 1315073083908046852) (lf 954857689606422558) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 141300197744817) (lf 8855446061760190873654) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 8707655913298387664908) (lf 7047274567) (lf 7047274567)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 1053936882281627786) (lf 7527091329569755938856) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 9298167929425630068808) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 1044926383753330726) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171471) (lf 102266125443130) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 1080966176693944378) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777815) (lf 950352991003951142) (lf 1777815) (lf 1777815)) (node (lf 16980549845) (lf 8781442902787499622436) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269907) (lf 927851485340483656) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 1135019264605519918) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589652184) (lf 6567788562548890320904) (lf 140752589652184) (lf 140752589652184)) (node (lf 17249034431) (lf 1044942872669356092) (lf 17249034431) (lf 17249034431))) (node (node (lf 127005875314855) (lf 7084369466302363254814) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 8265042167208377647162) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 792721504877281294) (lf 66527500509225) (lf 66527500509225)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 7600923341861002149928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532717199) (lf 9298276018015710412876) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211053) (lf 855780696961564720) (lf 7584211053) (lf 7584211053))) (node (node (lf 1006739465) (lf 123156241842222) (lf 1006739465) (lf 1006739465)) (node (lf 34638307680295) (lf 1117004869317623884) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 950367285326413872) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 1153018272770555942) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1080977173353726030) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7527109351664846848054) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8781695088973470040072) (lf 1990887) (lf 1990887)) (lf 17249018049)) (node (node (lf 57727112241161) (lf 7527136360068471586846) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 9298113878533520130106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835670185) (lf 6494019603950962294798) (lf 136904835670185) (lf 136904835670185)) (lf 3359031))) (node (node (node (lf 11342520455) (lf 3391869) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122137102) (lf 8265096200508301541416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510190665) (lf 9298240000213807661152) (lf 6510190665) (lf 6510190665)) (node (lf 132507057856689) (lf 1044936279357980728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243039678052057092) (lf 954870335600754742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 918834384642424878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 6124949611188743929864) (lf 2056413) (lf 2056413)) (node (lf 9445854497302812360888) (lf 8560145027595900534826) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100813471) (lf 1135039060579942512) (lf 15100813471) (lf 15100813471)) (node (lf 12819325111) (lf 8265042165009354391606) (lf 12819325111) (lf 12819325111)) (node (lf 7852564549) (lf 87970325954572) (lf 7852564549) (lf 7852564549)) (lf 3252619)) (node (node (lf 101716705222823) (lf 8265069173412979130398) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 8265060184905422045248) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 140747018305550) (lf 16846282987) (lf 16846282987)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1135001675372658728) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 9150503904843137646664) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091597) (lf 882795697656070180) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624500363) (lf 878304193193394216) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685160) (lf 918834391085056054) (lf 131954281685160) (lf 131954281685160)) (node (lf 1098999269854716114) (lf 116009483894820) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13724936103172250566740) (lf 1099005863165591656) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14564139145) (lf 900825489529700416) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 918844280247222318) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 828750301493657608) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347548) (lf 1153052358302613552) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11611218085) (lf 1135001674701570078) (lf 11611218085) (lf 11611218085)) (node (lf 141300197630113) (lf 9298239977124063477814) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040927463) (lf 1153019370537369612) (lf 16040927463) (lf 16040927463)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 9150404808059149271080) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 7822347340931912024140) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 140748629737510) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5301854223) (lf 123156846370912) (lf 5301854223) (lf 5301854223)) (node (lf 16443187379) (lf 918839888643194944) (lf 16443187379) (lf 16443187379)) (node (lf 2023623) (lf 116009885728810) (lf 2023623) (lf 2023623)) (node (lf 8121147507) (lf 8560145024297365651492) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671579275) (lf 927853686511222860) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 1135020364117164078) (lf 138001528610987) (lf 138001528610987)) (node (lf 843877) (lf 8560054936911655288840) (lf 843877) (lf 843877)) (node (lf 16846282943) (lf 140753461166140) (lf 16846282943) (lf 16846282943))) (node (node (lf 8486322021408760414342) (lf 8264961087021922041886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 7822338323837052616762) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803303) (lf 855771899660582926) (lf 136905372803303) (lf 136905372803303)) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060971) (lf 9298023796645367906344) (lf 61026184060971) (lf 61026184060971)) (node (lf 130855776895118) (lf 9298113889528636407886) (lf 130855776895118) (lf 130855776895118)) (node (lf 7584210993) (lf 1071953479075741744) (lf 7584210993) (lf 7584210993))) (node (node (lf 122889) (lf 131954482479150) (lf 122889) (lf 122889)) (node (lf 93696104703966975552176150) (lf 1008922876307046484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711950553) (lf 140751649767472) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466033208) (lf 140748628918310) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86441664369572064459407374) (lf 1008922877850550356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211759) (lf 9150422830154240180278) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925283) (lf 720654015100207116) (lf 1925283) (lf 1925283)) (lf 141304224751857)) (node (node (lf 31338833158153) (lf 7527172388865490616350) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217785703672605851654) (lf 9150666026733141884986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150634525732254580904) (lf 6789194530728616263694) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277113))) (node (node (node (lf 13490004101) (lf 3539325) (lf 13490004101) (lf 13490004101)) (node (lf 4362477615) (lf 8855446054063609479208) (lf 4362477615) (lf 4362477615)) (node (lf 794701) (lf 950352989259120652) (lf 794701) (lf 794701)) (node (lf 1085498367919587504) (lf 140749837697080) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3691241495) (lf 1080971125167358006) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023607) (lf 1080963973643681838) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728667) (lf 8707493781512778776584) (lf 1728667) (lf 1728667)) (node (lf 9445854496202495295672) (lf 8781695107665167712298) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15101075617) (lf 7527028273677414498334) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 7600977392753112088630) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 140748226920460) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 128105521160359) (lf 8855446048566051340318) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 7822347334334842257472) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 8781713106670514438158) (lf 15772246187) (lf 15772246187)) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 94569274654760) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874296258756) (lf 8855392024062220468288) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429734148749317144652) (lf 10737909780) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885787659) (lf 878304192522305566) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 100067101294638) (lf 7583703081) (lf 7583703081)) (node (lf 925793) (lf 950356287928270862) (lf 925793) (lf 925793)) (node (lf 7852679219) (lf 134151156957244) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 918836583665713187) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 927843783054671918) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 6124958618387998687240) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8781478938181588418608) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 9150341752166807830558) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 9298077847537477845046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 8560036924712169029644) (lf 15906676901) (lf 15906676901)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 954855485616799784) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5167996997) (lf 9298086864632337252424) (lf 5167996997) (lf 5167996997)) (node (lf 130307497500845) (lf 765703206855852070) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472331) (lf 1008913530189774888) (lf 13758472331) (lf 13758472331)) (node (lf 11289920813158002606098) (lf 1116992774689718326) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729111) (lf 116011228725310) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 140753864228980) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878685320429704) (lf 954868685058244672) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622825) (lf 1117002666804314158) (lf 16711622825) (lf 16711622825)) (node (lf 2072797) (lf 1071944681372106760) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 8560145031993947045938) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 918821190502826014) (lf 1368103) (lf 1368103)) (node (lf 1153027619828400288) (lf 8265006138411358617658) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040911015) (lf 1153049057351761932) (lf 16040911015) (lf 16040911015)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 7822257249148155150376) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464460) (lf 9150539935839179931724) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058063) (lf 855777398426681386) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955783) (lf 107214866432046) (lf 113810124955783) (lf 113810124955783)) (node (lf 16376070322) (lf 954873083708735560) (lf 16376070322) (lf 16376070322)) (node (lf 6510288981) (lf 1071972721200316458) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 765703200144965670) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832377997) (lf 1080976073842098252) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998013082) (lf 1080987063388209198) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106994141370981130044981282) (lf 8707655911099364409352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 137455464202430) (lf 1153055658179723332) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 22542605918217) (lf 7379535385880762466334) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 7822347331036307374138) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 8560027918612425900046) (lf 132506789388489) (lf 132506789388489)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743847) (lf 7822338313941447966760) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583948877) (lf 8855446078252865290324) (lf 7583948877) (lf 7583948877)) (node (lf 13577312605488510992432) (lf 855781796473192498) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 401417) (lf 864791194952532022) (lf 401417) (lf 401417)) (node (lf 105015777091751) (lf 1135030262943416416) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 17181597756) (lf 761939) (lf 761939)) (node (lf 136905775456441) (lf 8560081977201117233194) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014031999119) (lf 1080987066810892384) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 7822284278442500816950) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 8559928838321111941132) (lf 7315726437) (lf 7315726437)) (lf 141303956250849)) (node (node (lf 57727649128457) (lf 9150485867354883948574) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 7822320312737077985344) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 8781442890692871716878) (lf 7315742763) (lf 7315742763)) (lf 3178813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521225897) (lf 900814494748966952) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044953874296258696) (lf 9298167925027583557696) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873069) (lf 96761050169364) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403029131) (lf 1080953531370700830) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833321) (lf 113261241024558) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 950367283044712462) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 1062953976402378814) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 1135009369000722478) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 8707502788712033533960) (lf 6241820749) (lf 6241820749)) (node (lf 2056379) (lf 140749300006960) (lf 2056379) (lf 2056379))) (node (node (lf 1400995) (lf 837764099294576670) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 8265096208204882935862) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9003074085041038983332) (lf 1153014972490792972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498123) (lf 6863008542915004121128) (lf 129204227498123) (lf 129204227498123)) (node (lf 7315496973) (lf 9298113886230101524552) (lf 7315496973) (lf 7315496973)) (node (lf 8855504637150434525356) (lf 91270203015206) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 13087637550) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 927843789363068986) (lf 16308953267) (lf 16308953267)) (node (lf 1777875) (lf 17181597856) (lf 1777875) (lf 1777875)) (node (lf 16712114405) (lf 1153012775078117412) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595979) (lf 1080971125838446656) (lf 2080595979) (lf 2080595979)) (node (lf 33539064487979) (lf 1008918473160097838) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348696) (lf 8781388844198808289288) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703836) (lf 1153051259327840312) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88859811084653856798556166) (lf 1116979577059917854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 7527172404258653405242) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 738678309348737038) (lf 1908841) (lf 1908841)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 9297996775047603634216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 9298167931624653324364) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796814) (lf 801737501433020464) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113260302033034) (lf 112163272884270) (lf 113260302033034) (lf 113260302033034)) (node (lf 34638441930803) (lf 954875282731991116) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 950360688256548912) (lf 8120967257) (lf 8120967257)) (node (lf 2023655) (lf 6789194543922755797030) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735308) (lf 954876381639639118) (lf 120957017735308) (lf 120957017735308)) (node (lf 173727132655674) (lf 1135039055815114798) (lf 173727132655674) (lf 173727132655674)) (node (lf 1876163) (lf 882780298319200264) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 1153055660864077932) (lf 17249050817) (lf 17249050817))) (node (node (lf 57727649128487) (lf 8855274911780210950174) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840311429) (lf 8265096210403906191418) (lf 125907840311429) (lf 125907840311429)) (node (lf 136905372803273) (lf 8560036925811680657422) (lf 136905372803273) (lf 136905372803273)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 8855364989270316662824) (lf 61026049810447) (lf 61026049810447)) (node (lf 647241) (lf 9298239993616737894484) (lf 647241) (lf 647241)) (node (lf 132507192074417) (lf 101165807665208) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 918841538581725238) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 837769590141796398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 5239505895649074839560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956185273) (lf 1153019372550635562) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 855771350710796430) (lf 1135030264486920288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 9298023804341949300790) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 747685508469276684) (lf 7852630117) (lf 7852630117)) (lf 3187075)) (node (node (lf 101716168335525) (lf 8855355976573503766558) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 9298059838636526469184) (lf 7047028807) (lf 7047028807)) (node (lf 16846266603) (lf 7010591488410552565774) (lf 16846266603) (lf 16846266603)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 1008900885806055464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 7822338331533634011208) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091621) (lf 792723705108496420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 819747502097350696) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863656) (lf 136350985551918) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632900) (lf 14160461844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936103172250681444) (lf 140750643003460) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12416458889) (lf 1080966176089964602) (lf 12416458889) (lf 12416458889)) (node (lf 16711622839) (lf 1008911876090232878) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 765699906710355976) (lf 15101305037) (lf 15101305037)) (node (lf 68727732084797) (lf 8707908134668730171440) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1315106069458231330) (lf 1008900885134966814) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 141300197744801) (lf 9150593966940080570422) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274535) (lf 8781442889593360089100) (lf 7047274535) (lf 7047274535)) (lf 3326229))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 7822239234749645635624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871693) (lf 9150666034429723279432) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1062940782262845478) (lf 1957999) (lf 1957999))) (node (node (lf 2080497675) (lf 107214867365946) (lf 2080497675) (lf 2080497675)) (node (lf 133603213631667) (lf 1116994973712973882) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728711) (lf 950356289807319082) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 801730897652367396) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269899) (lf 1008916278633300040) (lf 1269899) (lf 1269899)) (node (lf 94905178124557991190806554) (lf 1008919572671741998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709823844512) (lf 8781397851398063046664) (lf 123709823844512) (lf 123709823844512)) (node (lf 17249001711) (lf 140750642249788) (lf 17249001711) (lf 17249001711))) (node (node (lf 819747502366670982) (lf 7379517371482252951582) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 8855337977568157040698) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487820840) (lf 801728704132038670) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3178869) (lf 4764852231) (lf 4764852231)) (node (lf 1062946280693858444) (lf 7822284270745919422504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532684431) (lf 8265096221399022469198) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946225) (lf 882802294725836848) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288457229) (lf 123158389325870) (lf 3288457229) (lf 3288457229)) (node (lf 93694038668630720082395158) (lf 1135019267827138636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885013) (lf 1062965522348212272) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077753) (lf 6789203551122010554406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 1117005970372755534) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244535) (lf 7822257256844736544822) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892547) (lf 1153049057083326472) (lf 1892547) (lf 1892547)) (lf 17248952545)) (node (node (lf 31339370061861) (lf 8265006123018195828766) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 8855446063959214129210) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063176) (lf 8560054940210190172174) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424567))) (node (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 1450033) (lf 8855392010868080934952) (lf 1450033) (lf 1450033)) (node (lf 7583932489) (lf 9298276029010826690656) (lf 7583932489) (lf 7583932489)) (node (lf 141303419347121) (lf 1062950677867495480) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 151738241949700) (lf 1008906383028650038) (lf 151738241949700) (lf 151738241949700)) (node (lf 9076653869361651826838) (lf 927841584031383598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 6272523563778688778248) (lf 1810587) (lf 1810587)) (node (lf 9445854497302812229816) (lf 1153025969620500522) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12953329823) (lf 774711505487986718) (lf 12953329823) (lf 12953329823)) (node (lf 12819325087) (lf 8855337975369133785142) (lf 12819325087) (lf 12819325087)) (node (lf 7852564517) (lf 855771899526365196) (lf 7852564517) (lf 7852564517)) (lf 3260675)) (node (node (lf 97318121824393) (lf 8265096195010743402526) (lf 97318121824393) (lf 97318121824393)) (node (lf 7047028745) (lf 8855355995265201438784) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 1153025967741452302) (lf 16040943819) (lf 16040943819)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 32438747488267) (lf 819747494782418984) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893197963) (lf 9298077857433082495048) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 1044925284241702948) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 927848736896958504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080969475564863656) (lf 927841590339813430) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1098997070630109380) (lf 116009618112550) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104933028083) (lf 140753058922600) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101165808402568) (lf 900827140743299136) (lf 101165808402568) (lf 101165808402568)) (node (lf 1515689) (lf 927851479636181038) (lf 1515689) (lf 1515689)) (node (lf 16980353237) (lf 87970057519112) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 855781789896507442) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11342749829) (lf 819741997224280094) (lf 11342749829) (lf 11342749829)) (node (lf 869299194036617376) (lf 7379562422871689527354) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577798375) (lf 140746884087820) (lf 16577798375) (lf 16577798375)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 9297978760649094119464) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 8265069198701746569292) (lf 130306960629901) (lf 130306960629901)) (node (lf 110620845065368920025317422) (lf 792727003643379754) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301985295) (lf 123158389948512) (lf 5301985295) (lf 5301985295)) (node (lf 16443138213) (lf 927847087897952320) (lf 16443138213) (lf 16443138213)) (node (lf 1630359) (lf 950363986388828202) (lf 1630359) (lf 1630359)) (node (lf 8121147495) (lf 1153025969217847332) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550660251) (lf 954875282128011340) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 1008922871206674478) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 8781415865796572561416) (lf 876645) (lf 876645)) (node (lf 140754267586798) (lf 140753863868476) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1035927981061849222) (lf 8855256897381701435422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 8265060181606887161914) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404873) (lf 882793497424855054) (lf 132506789404873) (lf 132506789404873)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 7527172394363048755240) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855776862350) (lf 8855446074954330406990) (lf 130855776862350) (lf 130855776862350)) (node (lf 7584194665) (lf 1098975076840013872) (lf 7584194665) (lf 7584194665))) (node (node (lf 401423) (lf 136352529055790) (lf 401423) (lf 401423)) (node (lf 93696104730989123407757334) (lf 1080980470345105492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843417) (lf 116011227922492) (lf 1843417) (lf 1843417)) (node (lf 113643491687329514818043960) (lf 8560172046994641551398) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521357615247) (lf 1080980469741125716) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211743) (lf 9297996782744185028662) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990851) (lf 6051171644292049518604) (lf 1990851) (lf 1990851)) (lf 141304224751841)) (node (node (lf 57728185999397) (lf 7600959365160463040542) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893181639) (lf 9298239979323086733370) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579047833768) (lf 7010555459613533536270) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309881))) (node (node (node (lf 13490266249) (lf 3383707) (lf 13490266249) (lf 13490266249)) (node (lf 62126769446959) (lf 9150593959243499175976) (lf 62126769446959) (lf 62126769446959)) (node (lf 925773) (lf 950356287794053132) (lf 925773) (lf 925773)) (node (lf 1153054011731837104) (lf 104464342564924) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1237139) (lf 864793393975787578) (lf 1237139) (lf 1237139)) (node (lf 66524279136297) (lf 1116992771199516718) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056395) (lf 8781280757807751200776) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 8781713122063677227050) (lf 2056315) (lf 2056315))) (node (node (lf 15101075617) (lf 7600815249972386922526) (lf 15101075617) (lf 15101075617)) (node (lf 35738356260921) (lf 7822338321638029361206) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 6493992581253686394892) (lf 15638241477) (lf 15638241477)) (lf 3178761)) (node (node (lf 128104447402121) (lf 9150593953745941037086) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 8265069192104676802624) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 1153051256509267982) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 128105521160357) (lf 819749701456150568) (lf 128105521160357) (lf 128105521160357)) (node (lf 972888033719779464) (lf 9298113881832055013440) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429788191944845590604) (lf 104464342564884) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885804043) (lf 927848736225869854) (lf 2885804043) (lf 2885804043)) (node (lf 7583834161) (lf 102266124582958) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 950357387439915022) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 17181179964) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 918836583665786938) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 954865381221548078) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 6272532570977943535624) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 855780690384879664) (lf 16980598971) (lf 16980598971))) (node (node (lf 417827) (lf 9297915704756752678942) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 8265069186607118663734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 8781397853597086302220) (lf 16443547845) (lf 16443547845)) (lf 3293453))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 1008898681950552104) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 8265096218100487585864) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 792724804620124198) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 1080956280485314600) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920815357025861650) (lf 1135007173199233078) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 679959) (lf 129756533358700) (lf 679959) (lf 679959)) (node (lf 139104933028069) (lf 6272640672762163413028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118759605141640) (lf 954870336271843392) (lf 118759605141640) (lf 118759605141640)) (node (lf 1531963) (lf 1135017065582231598) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1098966279136378888) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 8707718984583891894322) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 30239724216359) (lf 954849988058660894) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 8855301948771138011194) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 8781713105571002810380) (lf 16577781927) (lf 16577781927)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 8264979106917989695528) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 9298113888429124780108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 1044928582776586282) (lf 16175194319) (lf 16175194319))) (node (node (lf 86871016292486) (lf 105564055535662) (lf 86871016292486) (lf 86871016292486)) (node (lf 16376021156) (lf 1008916279237279816) (lf 16376021156) (lf 16376021156)) (node (lf 5973385289) (lf 1098994318964588586) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 7010528451209908797478) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738679948) (lf 1117004870861127756) (lf 10738679948) (lf 10738679948)) (node (lf 1126002723126591642) (lf 1117015860944044078) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892581) (lf 8781442887394336833544) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 8781713156148537688168) (lf 17249050873) (lf 17249050873))) (node (node (lf 57727112241189) (lf 7527109338470707314718) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907571875973) (lf 8265069188806141919290) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388457) (lf 8781388847497343172622) (lf 132506789388457) (lf 132506789388457)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 8265060171711282511912) (lf 25841409253391) (lf 25841409253391)) (node (lf 647245) (lf 9150593983432754987092) (lf 647245) (lf 647245)) (node (lf 132507192107241) (lf 1044932980823097394) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225005487863463944) (lf 878307492667850806) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 101717107859607) (lf 1117024660526923888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 1062965523690389572) (lf 1007709) (lf 1007709)) (node (lf 141303956283625) (lf 8781442906086034505770) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 720663361889681550) (lf 1080987068958376032) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638307647519) (lf 8265006136212335362102) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 8707502790911056789516) (lf 7852597349) (lf 7852597349)) (lf 141303956119745)) (node (node (lf 57728185999369) (lf 9298059819944828796958) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 1153018271159943182) (lf 7449960491) (lf 7449960491)) (lf 3244349)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 918828893258481704) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044953874296242312) (lf 9150666030031676768320) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639757) (lf 17180360724) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476770955) (lf 94569275613224) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 116559775957038) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728659) (lf 1098994317085540366) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 1071961175657136190) (lf 2007157) (lf 2007157))) (node (node (lf 10805764233) (lf 954865386523361338) (lf 10805764233) (lf 10805764233)) (node (lf 136902151184567) (lf 918839882200645678) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369941) (lf 8781289765007005958152) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 1153025970023153712) (lf 16846315707) (lf 16846315707))) (node (node (lf 1466531) (lf 900814494077878302) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 8855392018564662329398) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 7231916387398939181068) (lf 1892455) (lf 1892455)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 7084369471799921393704) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 8855446071655795523656) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 855775199403425830) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758734477) (lf 100067102187574) (lf 13758734477) (lf 13758734477)) (node (lf 12550824083) (lf 954865387127341114) (lf 12550824083) (lf 12550824083)) (node (lf 1777863) (lf 17181179999) (lf 1777863) (lf 1777863)) (node (lf 16712114389) (lf 6567806592340562624548) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959676955) (lf 1116999922857476160) (lf 3959676955) (lf 3959676955)) (node (lf 34638576115755) (lf 1080976068271767598) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345474209) (lf 1153011673687425032) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153060609204256988) (lf 1044939574134423612) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88859811120682653817520134) (lf 1134993975837835294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7600959380553625829434) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 747685508603494414) (lf 66528037642313) (lf 66528037642313)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 1062946280693907620) (lf 7379562412976084877352) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731087) (lf 9150666036628746534988) (lf 7449731087) (lf 7449731087)) (node (lf 1974385) (lf 828759099197292592) (lf 1974385) (lf 1974385))) (node (node (lf 113260302033030) (lf 113262784528430) (lf 113260302033030) (lf 113260302033030)) (node (lf 31339772796967) (lf 1008918478260535372) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 116010288382000) (lf 8120901705) (lf 8120901705)) (node (lf 2023607) (lf 8707655927592038826022) (lf 2023607) (lf 2023607))) (node (node (lf 14765211788) (lf 954876383787122766) (lf 14765211788) (lf 14765211788)) (node (lf 1423205656265465914) (lf 7084387493895012302902) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876131) (lf 1044909887320457224) (lf 1876131) (lf 1876131)) (lf 17249018097)) (node (node (lf 31338833174537) (lf 9150422816960100646942) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 8855392020763685584954) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803241) (lf 8707610878401625505806) (lf 136905372803241) (lf 136905372803241)) (lf 3227955))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (node (lf 61027123585063) (lf 9150512894450206359592) (lf 61027123585063) (lf 61027123585063)) (node (lf 794703) (lf 9298276022413756923988) (lf 794703) (lf 794703)) (node (lf 141303419363505) (lf 855785095008075832) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 945853788618670227) (lf 927848737836482614) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651925158) (lf 864791188308672558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 720652915320127496) (lf 1810643) (lf 1810643)) (node (lf 136904835801273) (lf 1044928579018129450) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319071) (lf 1117024659922944112) (lf 1319071) (lf 1319071)) (node (lf 12953575583) (lf 7527172402059630149686) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 765699906978791436) (lf 7315693637) (lf 7315693637)) (lf 3195139)) (node (node (lf 92919941079177) (lf 9150503881753393463326) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028805) (lf 7600977398250670227520) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 8781478919489890746382) (lf 15906726091) (lf 15906726091)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 1080958479844114472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 8265060189303468556360) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 828752502127525924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 878301994170105896) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011240) (lf 138550008840238) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400632852) (lf 129756532932628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724918087124272316500) (lf 1062977066146562152) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14563942537) (lf 1080971125435793466) (lf 14563942537) (lf 14563942537)) (node (lf 12953526441) (lf 1080969471201902638) (lf 12953526441) (lf 12953526441)) (node (lf 16980386013) (lf 792721504474628104) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 8781695110963702595632) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773348921001831055364) (lf 1080958479173025822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115288670369) (lf 9298167919530025418806) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 1153018271025725452) (lf 7449927719) (lf 7449927719)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3260777) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 8264961092519480180776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629957) (lf 9298239987019668127816) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 1071947981517602854) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080497671) (lf 109962706837576) (lf 2080497671) (lf 2080497671)) (node (lf 8929061901273685835922) (lf 1135009372222488634) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023635) (lf 950357389318963242) (lf 2023635) (lf 2023635)) (node (lf 9298276040563618513108) (lf 7010564478907416199204) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1532059) (lf 1008916280780783688) (lf 1532059) (lf 1532059)) (node (lf 105015911276715) (lf 1080977167783411758) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214430691488) (lf 6494019600652427411464) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17249001663) (lf 140753058463804) (lf 17249001663) (lf 17249001663))) (node (node (lf 1035927981128999074) (lf 7527091324072197799966) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412128261) (lf 9150485882748046737466) (lf 46734412128261) (lf 46734412128261)) (node (lf 108807456308923179341512744) (lf 828750301896310798) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3228021) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 8265006128515753967656) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855776895174) (lf 8855392031758801862734) (lf 130855776895174) (lf 130855776895174)) (node (lf 7584211049) (lf 1044931881311469616) (lf 7584211049) (lf 7584211049))) (node (node (lf 122893) (lf 131948911902755) (lf 122893) (lf 122893)) (node (lf 93696104730989123407855654) (lf 954876382243618894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777877) (lf 1071972721602969648) (lf 1777877) (lf 1777877)) (node (lf 13872496543863466164312) (lf 8560090982201348735014) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 1135020368882270286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244527) (lf 8264979114614571089974) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990891) (lf 8781713103371979554824) (lf 1990891) (lf 1990891)) (lf 17248952513)) (node (node (lf 26940786647049) (lf 8855301933377975222302) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 9150593969139103825978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063144) (lf 8707628892800135020558) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506487))) (node (node (node (lf 110512261111943) (lf 3441021) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416622121) (lf 9150539916047970631720) (lf 35737416622121) (lf 35737416622121)) (node (lf 630857) (lf 9298276037806919712880) (lf 630857) (lf 630857)) (node (lf 141303419314353) (lf 1071957877122252856) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 954863182198259758) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (node (lf 9187586568371679461560) (lf 8560172049193664806954) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1581217) (lf 756691601904173086) (lf 1581217) (lf 1581217)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1044923083876270092) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 128104984289447) (lf 8855392005370522796062) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 9150503900445091135552) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 8707908115977032499214) (lf 16040943787) (lf 16040943787)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 837761893560336424) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772246155) (lf 8265069196502723313736) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 1062939682751217700) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 1008898681950502947) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 954863188104085558) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 116009886548010) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114419) (lf 1071986464424575084) (lf 16712114419) (lf 16712114419))) (node (node (lf 118757994446984) (lf 918839888039215168) (lf 118757994446984) (lf 118757994446984)) (node (lf 16711622825) (lf 954873077803057198) (lf 16711622825) (lf 16711622825)) (node (lf 1810645) (lf 855771899257929736) (lf 1810645) (lf 1810645)) (node (lf 14020088513050138345532) (lf 1044932977064640562) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611185285) (lf 837756396002197534) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231119024) (lf 7527136375461634375738) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 1153025967607234572) (lf 15638257863) (lf 15638257863)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 7084387486198430908456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 8855365009061525962828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194347) (lf 801734202898137130) (lf 16175194347) (lf 16175194347))) (node (node (lf 25840603750407) (lf 131952939393136) (lf 25840603750407) (lf 25840603750407)) (node (lf 16443187365) (lf 1008911881190768704) (lf 16443187365) (lf 16443187365)) (node (lf 2023575) (lf 950367284923760682) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 8781695104366632828964) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 954875284275494988) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 1080980466318344238) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876647) (lf 1153014972222357512) (lf 876647) (lf 876647)) (node (lf 140754267586750) (lf 8560172060188781084734) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 1384489) (lf 9150404802561591132190) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 8855355991966666555450) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915945) (lf 1071944681774759950) (lf 136904835915945) (lf 136904835915945)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 8265042157312772997160) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071970524325265550) (lf 9298167932724164952142) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722695729) (lf 140749300826160) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288440841) (lf 138551552344110) (lf 3288440841) (lf 3288440841)) (node (lf 93696104730988573316399126) (lf 1135023665873649748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885001) (lf 116011630624828) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 8781695105466144456742) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357582479) (lf 1080980471888609364) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356146207) (lf 7379562420672666271798) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990819) (lf 6124958620587021942796) (lf 1990819) (lf 1990819)) (lf 141304224751809)) (node (node (lf 57727112224777) (lf 7822320294045380313118) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 9298276008120105762874) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052578913616040) (lf 7231916388498450808846) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359035))) (node (node (node (lf 900812293645844612) (lf 94568940027934) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703087) (lf 9298167911833444024360) (lf 7583703087) (lf 7583703087)) (node (lf 7584096329) (lf 116007872462860) (lf 7584096329) (lf 7584096329)) (node (lf 1153054011731804336) (lf 107762877497404) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1302679) (lf 878307492936286266) (lf 1302679) (lf 1302679)) (node (lf 66524816023593) (lf 1135007169977434158) (lf 66524816023593) (lf 66524816023593)) (node (lf 1663131) (lf 1152998479547695112) (lf 1663131) (lf 1663131)) (node (lf 8389615675) (lf 1153019372953288752) (lf 8389615675) (lf 8389615675))) (node (node (lf 1335331) (lf 7822176178857304195102) (lf 1335331) (lf 1335331)) (node (lf 35738356260913) (lf 8265060179407863906358) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 8781388846397831544844) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 101716705222821) (lf 9298167906335885885470) (lf 101716705222821) (lf 101716705222821)) (node (lf 119310502109321) (lf 8855365002464456196160) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 91270202834964) (lf 1941613) (lf 1941613)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 837764099965665320) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044945627757707400) (lf 8855446067257749012544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314358860) (lf 127554087092244) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5033517067) (lf 1008895937332641822) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161333678120) (lf 109962706092078) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1745107) (lf 950360685974847502) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 882809991307231294) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 918841538850160698) (lf 10671546503) (lf 10671546503)) (node (lf 1515703) (lf 1008908577555300398) (lf 1515703) (lf 1515703)) (node (lf 6510321741) (lf 6493893499862860808200) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 882802288551755824) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 94568603566110) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 9150512902146787754038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 8560054939110678544396) (lf 16443547813) (lf 16443547813)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 1080956277062221864) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315497029) (lf 8855392028460266979400) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167116) (lf 801732003874881574) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11610988677) (lf 1080971124227833896) (lf 11610988677) (lf 11610988677)) (node (lf 12550856883) (lf 900822191598796858) (lf 12550856883) (lf 12550856883)) (node (lf 974871) (lf 130856044986478) (lf 974871) (lf 974871)) (node (lf 139104933028053) (lf 6567788577942053109796) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 927853678659469358) (lf 34638710399027) (lf 34638710399027)) (node (lf 778271) (lf 140748226887688) (lf 778271) (lf 778271)) (node (lf 1153060609606975708) (lf 1153025970157371442) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 56628540203047) (lf 1008893184392413214) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 9150449853951027707962) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1153051256375050252) (lf 15503777959) (lf 15503777959)) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 8855274917277769089064) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097415308) (lf 8855446073854818779212) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943823) (lf 1071950180540858410) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394254614662) (lf 107215269134382) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16376070308) (lf 1117002670294368328) (lf 16376070308) (lf 16376070308)) (node (lf 8120901717) (lf 140751649718314) (lf 8120901717) (lf 8120901717)) (node (lf 2023667) (lf 7231889380094826070054) (lf 2023667) (lf 2023667))) (node (node (lf 120957017735308) (lf 1135019267223158860) (lf 120957017735308) (lf 120957017735308)) (node (lf 9224227823600260169882) (lf 1135030259721961518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1153018270757289992) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 9003074085033454960744) (lf 17249050865) (lf 17249050865))) (node (node (lf 31339370061863) (lf 7822257243650597011486) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 8855364999165921312826) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899561) (lf 6494001589552452780046) (lf 136904835899561) (lf 136904835899561)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 8855355982071061905448) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510207049) (lf 9298167936022699835476) (lf 6510207049) (lf 6510207049)) (node (lf 132507192107185) (lf 1071954578587369522) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 918834384642424867) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1135039059036438640) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 1098994320709419076) (lf 761883) (lf 761883)) (node (lf 141303956283577) (lf 8560090984400371990570) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 855771900802187414) (lf 1117015863829921888) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115691405495) (lf 8855301946572114755638) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258181) (lf 8781289767206029213708) (lf 7047258181) (lf 7047258181)) (lf 9482761497348356702400)) (node (node (lf 89464347826477860678582280) (lf 7822338308443889827870) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 8855337980866691924032) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 7010564466812788293646) (lf 7181262891) (lf 7181262891)) (lf 3277117)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 927836092513239080) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 9298239982621621616704) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 747687708834709540) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 107213927809064) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607913) (lf 123156845821998) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 116009885581332) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 1098982773421408318) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416458903) (lf 1008908582051905594) (lf 12416458903) (lf 12416458903)) (node (lf 12416639145) (lf 927847081589604398) (lf 12416639145) (lf 12416639145)) (node (lf 8389369933) (lf 738678308946083848) (lf 8389369933) (lf 8389369933)) (node (lf 16846250171) (lf 8560172052492199690288) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 918828892587393054) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 9298113876334496874550) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944167) (lf 8560081960708442816524) (lf 7449944167) (lf 7449944167)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578930204834) (lf 7379517376979811090472) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886871749) (lf 9150593976835685220424) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 882796797167697958) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 107214598930486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308986035) (lf 1008908582655885370) (lf 16308986035) (lf 16308986035)) (node (lf 2023641) (lf 950352990869733412) (lf 2023641) (lf 2023641)) (node (lf 16980549861) (lf 765702100633337892) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302683) (lf 1135014321366990912) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550665754) (lf 1117004865827602478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441441) (lf 6272640657369000624136) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249034479) (lf 140750239547452) (lf 17249034479) (lf 17249034479))) (node (node (lf 100616656707719) (lf 6863008537417445982238) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 7822320309438543102010) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 765699907113009166) (lf 66528037642281) (lf 66528037642281)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693907596) (lf 7527136365566029725736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 113813078204559) (lf 9298239989218691383372) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 96767761154096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394254614662) (lf 116561319460910) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638441930791) (lf 1080976072298594380) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 950363986791481392) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 8781442903887011250214) (lf 16577781943) (lf 16577781943))) (node (node (lf 14765260940) (lf 1008919579315667022) (lf 14765260940) (lf 14765260940)) (node (lf 173731159187514) (lf 7379535399074901999670) (lf 173731159187514) (lf 173731159187514)) (node (lf 1925351) (lf 140746615652360) (lf 1925351) (lf 1925351)) (lf 17249018081)) (node (node (lf 57728185999399) (lf 9297996769550045495326) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 9150539925943575281722) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789159081) (lf 8781397854696597929998) (lf 132506789159081) (lf 132506789159081)) (lf 3309875))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 9298086847040151207976) (lf 61026049777679) (lf 61026049777679)) (node (lf 925775) (lf 9150666047623862812768) (lf 925775) (lf 925775)) (node (lf 141303419347177) (lf 882806692772347960) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 151734014066692) (lf 954863187500105782) (lf 151734014066692) (lf 151734014066692)) (node (lf 9076653869361651925142) (lf 900819985864507438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 6051162634893771505672) (lf 1810635) (lf 1810635)) (node (lf 9445854497302812360920) (lf 140748897353770) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12953329823) (lf 1117024662070427760) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309471) (lf 7822320307239519846454) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693605) (lf 792721504743063564) (lf 7315693605) (lf 7315693605)) (lf 3227907)) (node (node (lf 128104447402149) (lf 9298077834343338311710) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899512329) (lf 7822338327135587500096) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 1153022669206519822) (lf 15906726059) (lf 15906726059)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034107016) (lf 1116987276863143976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980235) (lf 8855355999663247949896) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 855774099891798052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476885643) (lf 837761900606865448) (lf 11476885643) (lf 11476885643)) (node (lf 131954281685164) (lf 837769597792239670) (lf 131954281685164) (lf 131954281685164)) (node (lf 990910679573217476) (lf 134154579509268) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13724936101522781798484) (lf 1071984265401319528) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14564139169) (lf 1135009371618508858) (lf 14564139169) (lf 14564139169)) (node (lf 1581241) (lf 1135012667535654958) (lf 1581241) (lf 1581241)) (node (lf 1843421) (lf 801728703729385480) (lf 1843421) (lf 1843421)) (node (lf 68727329235005) (lf 8781713125362212110384) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1315106069256880132) (lf 1116987276192055326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197695665) (lf 9150666024534118629430) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 7010564465713276665868) (lf 6912794663) (lf 6912794663)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 8855256902879259574312) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 9298276015816687157320) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995278) (lf 1098969579281874982) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3154370575) (lf 112161730093132) (lf 3154370575) (lf 3154370575)) (node (lf 12416606373) (lf 900825490133680192) (lf 12416606373) (lf 12416606373)) (node (lf 1728663) (lf 950360687853895722) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 140748494700580) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 1080973872671359048) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 1117005965339246638) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589652128) (lf 7231889363602151653384) (lf 140752589652128) (lf 140752589652128)) (node (lf 17248936127) (lf 140753326932028) (lf 17248936127) (lf 17248936127))) (node (node (lf 1035920284480454790) (lf 7822239229252087496734) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 9298059835337991585850) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 87970460172302) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 8855301938875533361192) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813011087502) (lf 9150539936938691559502) (lf 113813011087502) (lf 113813011087502)) (node (lf 62129856913457) (lf 1062946279820984368) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288457225) (lf 131952334995502) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407855638) (lf 1117005968829251662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272265) (lf 1098994319367241776) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 1044926379994873894) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 1008922875703066708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 8855274924974350483510) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925315) (lf 1153051256106614792) (lf 1925315) (lf 1925315)) (lf 17248821441)) (node (node (lf 57727649128485) (lf 9150449838557864919070) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 9298167921729048674362) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 8781415869095107444750) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227961))) (node (node (node (lf 11342520453) (lf 3506557) (lf 11342520453) (lf 11342520453)) (node (lf 3288719401) (lf 9298113868637915480104) (lf 3288719401) (lf 3288719401)) (node (lf 7584096333) (lf 950352988990685192) (lf 7584096333) (lf 7584096333)) (node (lf 1153054011731837160) (lf 1098979474886524984) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080563219) (lf 1080963977066709046) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558569) (lf 1008906378532012078) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056403) (lf 8559919828922833928200) (lf 2056403) (lf 2056403)) (node (lf 9445854497302006923448) (lf 8707908131370195288106) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1843361) (lf 6715371534432717832222) (lf 1843361) (lf 1843361)) (node (lf 864796144299327646) (lf 9298059833138968330294) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15906709733) (lf 1098966279404814348) (lf 15906709733) (lf 15906709733)) (lf 3326211)) (node (node (lf 101716168335497) (lf 9298113863140357341214) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 9298077853035035983936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 8781695092272004923406) (lf 16846250155) (lf 16846250155)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 864783491727212584) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634004080183119200394) (lf 8855365006862502707272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 1071946882005975076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1207006482449645572) (lf 1008898686447255592) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289668611578869858322) (lf 1008906383632629814) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 729171) (lf 116010289201200) (lf 729171) (lf 729171)) (node (lf 139104664576213) (lf 140753327358060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118759605141654) (lf 918841539252813888) (lf 118759605141654) (lf 118759605141654)) (node (lf 2039993) (lf 1008916274136809518) (lf 2039993) (lf 2039993)) (node (lf 16980353229) (lf 1044923083607834632) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245805) (lf 140749434224690) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15369347237) (lf 864777994169073694) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231119008) (lf 7600923351756606799930) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 8707908114877520871436) (lf 15638257831) (lf 15638257831)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 7379535391378320605224) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 8265096220299510841420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090831) (lf 828755800662409258) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43433863667727) (lf 136350985904248) (lf 43433863667727) (lf 43433863667727)) (node (lf 12349489316) (lf 1080969475228827712) (lf 12349489316) (lf 12349489316)) (node (lf 1108004269683425430) (lf 1044951123436044330) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712130803) (lf 8781713118765142343716) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 1008918477656555596) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078634) (lf 1117009263874179118) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 7231916385199915925512) (lf 942183) (lf 942183)) (node (lf 140754267521214) (lf 1153049061109858372) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 26940786663461) (lf 9297978755151535980574) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 9150503897146556252218) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608430249) (lf 140748226936846) (lf 128108608430249) (lf 128108608430249)) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994319) (lf 8855337967672552390696) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302231113) (lf 9150666037728258162766) (lf 5302231113) (lf 5302231113)) (node (lf 7584194609) (lf 828760198708920370) (lf 7584194609) (lf 7584194609))) (node (node (lf 106505) (lf 837769597188259894) (lf 106505) (lf 106505)) (node (lf 105015777091763) (lf 1080987067414872160) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777865) (lf 129756532932668) (lf 1777865) (lf 1777865)) (node (lf 13872496542763149099064) (lf 8781713119864653971494) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 105014166282383) (lf 1117009266760155220) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148527) (lf 7527136373262611120182) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 6272532573176966791180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224686305)) (node (node (lf 31339370061833) (lf 8265042151815214858270) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 7527172407557188288576) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 8560081961807954444302) (lf 7449976939) (lf 7449976939)) (lf 3391803))) (node (node (node (lf 1138699) (lf 107213927727134) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 9150666016837537234984) (lf 4362477609) (lf 4362477609)) (node (lf 794697) (lf 116008006352910) (lf 794697) (lf 794697)) (node (lf 1153054011597586608) (lf 127554087092284) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1237127) (lf 900822190994817082) (lf 1237127) (lf 1237127)) (node (lf 1405158271937331240) (lf 864793387331960878) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2056347) (lf 720654014831771656) (lf 2056347) (lf 2056347)) (node (lf 2072827) (lf 8560118009296671146032) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 8264898036627138740254) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 8855355989767643299894) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443613413) (lf 1153011673955860492) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 97318121808009) (lf 9150666011339979096094) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 9150512907644345892928) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 96767761055764) (lf 68727060930637) (lf 68727060930637)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p27446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286437d873d0e760d443228a03141e416c503837106e628144b980f9017e055a37dc6fb0e161c6c1a48a068d4b1d34360869b0d4a1bfc82f4f8d861a1b04446888f0ea23e343a0873b071e1a143b28a130906285433e85790b713e363b28a1309062854322846d141d0c3681e900f1f1a25cc186900d141140ae153833c861b3e344b9900f06a21d44814839f140e0c341b08a049f1b403c1a88f8d14121d44814839f140e0c34502835f14053e367c68379201e3a14373874d1cd60dfc1498e4e9f1b403c1a886c1111a1aa47c68a18a01f403c4b9902b14121a3435486ad143228442848f53103e21cc438905706e6281c82dc6fd06921c6a82bd02b14121b044468e7b1f1b0d24503870b02760d0c3a18f8d02d140ae3a8836d06320e7a807c6a9143214248078a092052281c09687510a4a1ab418c8a11073e130c1b58a0520563d3a820c5230e51403e82b900f0df613a429286fd140e04d43568a111ea6207443d87951e9e28141b89017854e0d02807d0410d821a34446888f202e416c093812d140e403c3858a191ea6207c34e86ab10e621c438c81490a4228342ff8a150e9a417e39d905d8c7a19042af505b8a4a3d4c40e887b0f2a054c7a780f5140a0c2482cc4e1023d415e50c900f86f21b04446888f0dfe1d1429187290e7617a480d8641201e280a82ac87b1039407e270901ea0a705dc828c5170291413e7a98385209b208c825c8250fe14126282901702ee284a3b2c4d90ec9411e28f86190e51411640e8f52a0870dbc0848f5e8ecb05e43b250418d5a284281fc87b0fd60e1280bc50d0a0a286480b8a12a07b284c81dc517207313643a78534a06f0f6c20550359ee21c6a819c87310e140c62938357025a054a3b2c5170eca14d2817c48509861254816cf751ea540ae3ca887b103a14aa814c70b0d821d441b4873ca04f20244398796a02f136480b502581fa047a811c5990e75408638d852b1ee33dc443845b98d8216e42af87090c7a1cea80fc101023d40761b882a705dd406e34d86a50abd4066412879ca02f14543ad8534a02b208c4128866a0270e14808c79510f61faa807ca15052609ec72e500d86ba280a20ec13f083a14020cac03b0329402e268851d092d402628c83bd092d401e0468f8a8b4b169c2d284bea00b1c2c366873c8df306242d386f8a00715642a7805b036d40062bb85d49fff15e42ea4ffd8af63dec2ec4ffb8aee18aa7fcc5ef011a09041194ff7812e14027fac4dd097d3fce33a82929fe317bc1174fef8bca09ac04282228f73167c0fa8fbe8f5b0144132817f0f5a06ac29c853d03263f7c7f247ad82fe1eb43d7886b10da1e843dc81930a763f927f6c095089e3fae0628fe980be12fa2eec4ad095e17727f3c7a7069a1f9e42587e69fcb021413282229fc719b41c882989fc3024c1184fdf8f6e1e823ffc81b0ffd3f7641687a0832f05fc0cb443b886610ec2804fdb8862140221bc4370a0118162f18604871b0e3414c43b9874a12441dc47a58f4a216c3f2834a9fb3134425f4fd78cca175a7eac0331fa705fc2b481968df3019c0dc46f18de212bc37c483390b620ca7e8c13f027a009a7e7c87b10b93f363dd87711f111da63b4800a8edb1db40054fcb8b0618a27e4c85b107d0f561d5843907a90eee1d2857109220eea217c435085e14023e4c86b0f91216634b80f10eea21627e3c7cd10b61eea392c72509e21cb27e2c3ab07a93f0e2cc85d49f831ff442bc84b10ad3ebe7d7834c9f7f01840db484587020d2a3bcc779108920b643587ac8f63166437285d48ee31dc43d844538442178c3df85430ef220b21f2c3ad00c6114c2d083e48443178c1104fbd8c4e3eee2f585ed0a013ee608582f29f6f1ebc43687b8888f07a40c38fb7034215142a384469f6f003400781b70a9e08c23b5c7c90ed61f8c1a54fb58bde08c27d9c0e9053d3ec609a83409f5f1edc3f14fad8f6e1e027d5c3ab008e16241e847918756011c2c483d28eeb1dd43c847b790d61eda3e5c7af10da1f2a223c1b7002e08c2220c44709de11027d4c41708853e9e7bb814c9f4b027c421878590361e127d1c4d11f43147424c4f8f9f1e1eda7cfc7831f3b216c3fd4f8f8ed63e3a7cdc083013d3e660c380470b1206827cbc83f1f2b216c3d24f938ade00dc0cb4f918bf202641194f8f8f02027a415c7711056150a7c6c0931f1717d411846318f6e21ac41d462d8c5a151c3184f898306014413281aa819b21ec3ca40cb8196005c0664f878ba608042bb82509f0b02642804f838d0e15e435a4f81812617bc11a4f7f8712218443187ee8bbb14bc39d84fb08a9176e2ee85450bb53df609781649ef70fec1fa84be8bef17d432545f38bee08c2206c70f0e1a157a203c40d095a101a2f8c5f30be214027bcc4df02413dde0988133004d048e26f81229eeb207c7b9c87310113dc6439881e9edf0f6c20984569edb0f6c22d4f6b87b6115a7b4c70b0e7d3d9e28985309ecb104c21e433f8bea08d2092c22d046204d42fb85f90a01046e09284b102350cf619f84ff06793d8e2f186008c3f163c2f2863a8c1b183430f855e9ec3183c310855e9ebf04ec0b34f5d897212bc7adc07b08113d661ad8f4e9eaf12f4257807b1eab0c6c0904f538a4a130c282852a9ea304bc0b34f4f81f2054a045c08b011e14027a6c17f0329) (q (ReplayFast.packedGroup 6 0x21c62658870a1ab0bec35e86d8a1a7144c21e487190e21c6a85ac3072169434635486f28f2b128c3ca50cf8e061c042af50cd89fe1caa865c355130d1f3642d87cca1931b1418986f6a18f137c25f50498bfa4122862c6cd06ed430e17d86bd0db9430626a8a14941b149c50647958a4e0e243f587ef10f6218c3ca886102a642fe25386dca17b17a482850bb8f36069405b87c390a21f0c13850b98f2a21ec42e86dc8d4f134c353507b8cca18aa830c6c10de5405e3a29004942b1ac450a4f8b83163e2a55dc1bf1c992ae623684791576424455c482587b641ca405c82510151e263fa87889f6b062c7da46a7890e1a9a809c4a309420b6a804c4872011213e428884e9d833b046e3826b1d9d2866357872a942f1d14360873c8d4f1a9c83d4a15890e41ea3e2c7f50f89284e3f983889423069416d4a0b8a4e404a438c6d905db0bb44384117822e05dc5054a098a4e09e405b9061070d281e81987ec94070dc4501488d911a1b6208bc11702ea282a4b9c109027605aa186c4130a01045e1868a17142628244b98a19140e284408b86cd0dfe285439e4a19822e25cc501c70b026a405a4b9c30d142e284c504811706a20dd41b88973140e280c85c8a1194320d2437e88090d1a1a4450890a3890e147485150b98a4604b429280b702aa1e5443d881d1ea6284424386b121450bb6439885e85d70bac25e82eca16f1b3485850b5820242ce26a811ea1631d2c84a50af890a1a4424a506d86920e12802c3712009282e5059011022d408608483751ea1404626d8f4e9417282c5094fa3826a0522505cfa309be11fc5054fa3822e3d3e0808307023d28360a98a05a0220e22446cf7310bd202629284cb0a12408208bc11702ea2022411c4871f4520264048a130a2e045c407c4db0eae14d2404d06d12e6149c4468a19061a285c26585090a56207443d8795101205242938a05024e04d47a74809940a223450c906d12e60c3450b84cb0a4e1424295881d10f6208c4128867103e21cc404880f01f21af428e8521142228342428691092612a436a83b107660f5c2d58a0b09be100a836c11702de42bc509851720da1d5c2588534a15f04bc08b816f02920c3450b84cb0a4a223450c85090a56208c4128867103e21cc404811702de281435e851d0a42284450684850d22124c36c83b305ea282c07e84df023d1f7e43987dea15b12141d984928fa321ec3e850ab8a2e42a60978148a14f14740a4488d822e05d408b85230e961bfc74287270292223409a81330262281c1168e49065639a434382b49f9f3f3c3e8509d826a425a831c87b101e12a2828c6c70d96157a81fc16f20da0db425e873c822f41440bb8116a01b0d6c81f9062822f045c5094a158e8e403208bc30d142e132c2929051140a282417c86bd02da25cc07c835b142a2864284852b103a208c43d88250fa2219c16b86d9053a1a3434882c31422045c7d0c4871f4128568288a09140a05b44b9835b061a285c17c8525099603e442a8389050a28543a3909ca14b121c851c4d5093142762918a09140a0c3450b82f920a205b44b984cb0d7a427450390630f2a21ec37f885d0e4e1a3436c509d8a4641445048a0502da25cc1ad830d142e0be429284cb01f221541c48285142a1af438290770e521a3430c86d9141a218428388632139428626b8530a13b20842955051940a282484e897306b6149c1868a1705f2428c50c9051024e04d47ac8a07207f1e541a4903ea0a342848288a12a147428450984db210d42865028a09213a25cc1ad80f90a4e0c3450b82f90d7a132c42a83852142286428483490a56281c4118135104a0524433851d0db21a4450850a1940a282484e897306b60c3450b82f90a4e03e4265885507121af429190a10e8e28540a481271eb21e5443d885d0cc21b72850c52305f2149c26586bd212e049c27f8f590e4e1e54346887b10ba1b623f9c7f50fe5427684e909f8a2e136c299509d861a285c50984cb0a4a03f47a88351140a282417c909b14321424844852b140e412e41183492095426e0979096a13309e41c450978a4605227a7ca0706c23d3a84ac6ff0e79146e358851b0e4d424e18b811aa1231914847c3db211b104c22a508b862e0e8a844c0fd1ebd42163b090849ebf0dcc7af50878e92421628a8534a1070d9c1cd50818916140283fc59f0bad41f60458026a0f7146c24c500f8fd61fc443d88250f2a208c80781528f3f1fd43cf47d390c61f4a83cc5ff1e9541de2919076a027404c0a9504ba0960e1283bc7050e4d21563f587f110f620943ca882302a6139c29546938d261f9442d8854a0eb104c839c64508a941c61b6816709fe1cf2837c16f20db0db47a85055a0aa1e52835c7090e0e157a3cec79d20960e1a834c70b06e61d0a833c4870a321262832ce591c76099c712506381f240c2830c7f12032055282fc5770c51415e73683811ca141262078444a07b148c3934fd7904a208a2e0c3df097d16e62e085b88df716642bb8fd6861b1b048248a15061a1d3c37d430d89c20c3481e504989c21b04186874d207b0c7c379500f894614aa37dc48314250c363568a1120920c340bb8a131ea6207440f887b10e61e5443886fb201b120c50a4f8d8e9e136428b8530941f1a74355855e911f09ec1c446fb8a4a3e3450486c10d1a2234447874d0d4a) (ReplayFast.packedGroup 6 0x1554315519da0321f528cdcf950f0516761258f8104a5125628584948b3716742cd84bea31715e48c545f3830606521a0c3410be60cf28ccc00f0461465e1208fb4a24f131c348850d224d35666ac8cff01ba36c28cac35b01f221341c2500b80f60c3c080812287870f0c80551938ef2180a8c8c6910db1463e26e85cb080543b6360873d21da1d028c6c59f0375002e400800aa31715dc39245438a861fda7e5c5ef1f9546260468230958311e423f8ac0a0bb417439d4f69a2ea148c3a586ff0e5215fc09a83691ed20d0c85885e9031612d48289187875e14028c2c5870d69415682a8f52a30716f48674ac589022b128c0c59920d545fe1b280b702ad45f6835873aa2f73d4c1b0812d103a033487b51798bf20264118517786c6055285ed1750dfe1d2c29187290afe42c485e873ea2eb1d2c8b9c6ff207945c62bf916f8bd2157a830c75120c145b617582c1088e0cf28b5c00f22cd45a6153870b0681459e29080a31f4d45962e886f6a2c714842805161832e457e40087aaa2bb1924323855ea2b316041e84f4187663d0255bd159213e2ada8adc6fd0fd145660bb8ab6a20f441c3cb5157819a05523f0c32f0fc221e28aac0a3028d454e7eb852aa2a30c6c08d514f8e161d0a8a6d1250299452e1ed8454a29301c407f811c8c2701c407f91308c13184c3045147808a0f3a8a2c4bd023d450e27e8442a18716141e945cd89c2173419186f68eb30f4c2c084428d4b01840dd46198d4a1862391c5b12185186628f86190eb21bfc39151418a4244fe7bb8148a277138418f913aa27b1c14395513b8d82215289cc7450dfe44de360873aa26b12b425d8120a267171c2af513189c20c8c090512f8b123f127d4c5230c32028c7d44f83857e3e0c163512d86c204b487b5117a22e3de2895c5e90c5544a603580e4a24f223424a5125808a0f42891c0c31ef9448604480aea23f145c0a5511d897a059a88dc5172233135c299511789ba12ec25e840921ae1bd288ac6cd06ea1d0a2f6c1350e0a17b2889c37322231c2c39e45c180be17022f6c7290e4e14042bf85ed0c5540262689008a21f129c36c510d808200f422046c98d920aac345510b811602ba879c74921e518fe20c863f08a9205e2ef85630b6a180c40b8830a2131d4c7b351079ee6124a882c70b0a013fc62a886b4820b04147f8510381263e2a880d0510e7517c62f88451083d43fe08483750d9a0bca87ec2f505e543ae37f8500957f028c0134abd87663dd255cc6c121d52ade55f8abd08fe2ae455b50d78d1a435a87dc57f0c51435e1d8849290c3042c430475b89b21d6c29850ab9f8a16042c2872aa05f033440e852a9eeb14143488f531eea124a807c103004d3fc615480ec9fcb16141e84fb98a2e14ca7d9c5691e993e4e08180ec9f0f17c43254f55835e3ee243dc64510e71bfc39d4871854e0baa1e6c57b079921b6346871890d7010424b48638216017602e84be90c30414013485b9f0e176a42ac74d21ad114e0c1845290a31424438484d8a4a2152425c525201d04960c581248b731d342dc48478a0a40ba41ec175215506562ba8194907306247f8482983023f9240dc1851f6508860c18220903305fc7c947f589aa3d520aac52702a906a60c081a88547061415142a1830a0a82152c18505490a7e0c2829e835706040d542238306088a10fc183043d08960c18224876f0e941db419382fe064a24ac4850929124e242849282b3149c0ac41578a4e055a0c8c17f03211f863fa87e08edf216c3b747d790b61f5a3b6c86d0ed91fe643687f88f1b21b43c647a390da1e8a40bc86d10791e1e42887868f6b21443da44a990c612a2403c86310c1201643988048fd321ec40347dd90f61f723e0c87b0f811dde3f48776902b1fa442648138fd220e2400c7e910011df640d877c8fb3212c3ec478f90961e3a2a1c86b0a851da64358768902321ac42345439052150a275c81909d5201e40a84ea900b205c27544a9902612a2401c8110951104640284108eef201c20843d990060f62005c77700151dce3b9800a8edf1dbc00550f98b2606b60c081aca1ef03e40a9c52702a543d6097816d21b703f40b34f598a4e3d62864c4e1219140460bb9010a03f0c4c80f500b890e402a1ddc03907753fbe0c18fee9fc3062c7f04fbf83123efa803c18b200d3e060c58f808be7062c2f9433f83160cfa1e6c3ab07990f4e1d583d28d17122c34540ed891a03b20d0c187034106e60c481b8837706240dd422d831608b20dbc189036d06d60c481b4836706240d9449d890e127224bc487092d126e243849a883f0ebc20f43cf87560f3a1e8c3ab07a108d60c58234845f062c1174233831608ca118c18b04610ad60c682b492e7135c86d436f86de25ca50bc6ff142d42de1b590b69ff3062c7fc47b983121ee27c8c18b1f21111e11b8446a1e7135c7b350f1804e03ec08e50ef808210fa876c7090e0e19042dc8a0f0de143ae3a686f6957f2afc55e416b825e0dd4084816a957f120c55f449989a6147424386ad093143a62098442a1cf172c37750e58a461aa437f87450e4d408e3659022a0bb1a8482e46098c124142396c6130d5e1cb2871c3db097d43861d88404a1bf0fe425f50dd8922335a86dc5130a653f2630187fb9f921fea86cc80b10ed435e37986f70d3a16e2295c5250a55))) (q (q (ReplayFast.packedGroup 6 0x5b48125219858e0afc34386b4a42f0eac8fc521589120eb427086c1097d484e1a491a2a0af415c1bd837d1c993d1e2d78f46a4230c5c1cd44978a3a125a869c3ab075e434a907c3210d821d4416a520d8756125a830c32109c24182905c1ff0341482627f8148866f0cdc280520791220932902c4df07560eb42e78f5aa40712241d691f58d9a47d2900c523075e122409a87050a01125e26a8496a3ff1bfc1d784890a4604bc28051fd875e0eb4839518f87560eb48c751fb840247728fcc51d092d47de2708489075a1b148fac101097d47ce07e84bea3e31d3489b5133917a189c2f5873a8a23144424b45bd8b7a44ca759c5171d6547be05c80b715150f56022858107a947b623a8be4a3d70c5c08f51e981722cca8f3c18d03160d128cbc08d232d4796345855ea3c717ec2af48598d0621628f0c84d071115060218540a3bf151c0d051cfa39e3d328eec57d23b7010c0d051d98b3e06d28ebc683054947562be820723a700fc0d0511b83f6446a8e8c5b3235a3d328e7c77d0f5146be3398292a31719bc8004fdf9fbe065a88dc59f00b606e285ec5e3044542c63d587790c0142163188feea0f7168c0da504180c206ca81fc5df0c053f86226861e9ebb016c0db4f3d80b606ca792c05b1e47167c0db4f219fba3b5278ec04f1da53c6e0f98ef380b63bc62d181b69ddb013c0d64ee987e616d2773c5e504453b6e2b486570b1e46bc0c94ed78cae163c2da4ed580a209bc76947718ee206aa769c59503553b26308855e9d8f3e247db8fee9d8b024c19f4ec386a20d0a24dc3090d5a126a75dc8130f653ae62d18fbe9d6b00cc0c84eb389b614d216ac4e10ded0b4e16a84a705a53abe0168f4c9d5b019c03084569d5717bc11d8fe09d533e5c3014ea580663d326cbc5390a7a180a45fc175028922f62f48626916f190c1f08454878f14642098615078e10f2352c3ff0af601041e9449b89c2419c352849a916b05dc88d46ef8aee15fc37748b180c20b6244bc521015a0532448c22f046a023412946a58d8a040437a812105a301042bd83ff07a105f674e8e590cba3a5a002c74b0dfe410437f874b000a42f485886cb09720b4439f903f02f90b463a586ff0e7e199c168417d875e155c011801d112a192a002cea5000a42c4365874b142e0a24146918b11210016002818b030e004c2a6874b0dfe0934125851b07a9001685886cb0e961bfc39f8a17116a00148c5866b05a1001645a818b031a0cf42ac818702fa153400290b10d961d2c37f873f142e06f445e8897116222fc75a8f211e36365c01d8575032a1ea43ff8ea9116e10b483d86a49d53108482383b707ce174a44bc0130042225c0574ea5831a00143a58f27117f062c0c6833d116242dc456835f115122d60c5818d067a00144489085117a22d478e8f231dce0ca445848bd8e96474a45ac8912162285c45f88bd0b5a3d7445a48978e961bfc28f8729216212d421d831502820e7a448c0050316063419e8187031222447548ead1d663ad475382631d4a2302448c18b031a0cf485b8893112e22440c680050e963c9a448c35f11213aa67548189031a07140ed83171da53aa60c5818d067a062476a8f1d1e463b9c19482631181352668f8e310386386a698cd4903ba07146984d499daa070c6a44ea59d6a0ca475646a59e4a0ca4774461b8cca40020adc15b01220312002c74b0dfe4104858874b0dfe1cfc30d8667000a40fc36585e90c9612e425a86ff22ea148c357862b0d4a104c2808133112b031422b46a580360074828461b8e960b422a0c583034100163a586ff0a461ca4002823b05a30c5c1ce4005a16e42c436386cb0e961bfc291872923a6150450b861b20021c9c8e786210c4a1ac439f85e90d4a3f143888379000a0b447648ec51d863a948e88ec685a30a7419e87291d523bcc16891d5064e3abc0e28893112a3d82754c29d067a3bc477691d6800b0a7419e90b721621b1c365874b0dfe148c39491d30a82285c30d90010e4e473c31086250d621cfc2f486a51f8a1c441bc8ea923b2001479e8eb8800b1c44755832b000a3aec8ea4eaba3b23cba754cea91db23aac002c56900093aa676d8ed723b63aa279ecf2d1e7a476e2ba800586560d3400287e50fc63e543db8197000608928ecc32d23af0b448eac8df11c23d822a0c189037200747b040058a8214ec195834d0fca3e543e68197000a0a928e9c31505120e728e8c327069a15a401d87e51f2a065a8e7c245057a0e728e6c32b1de511a64b2893508d2253a842c74b051e0c541ce4eeda10a0cb41938eeca10b3cb41958ef082cf05cc0b3417b82f642128c5d18b0ba93aee75d82d11d55472e03880268d4b004c00a90508187168c35240c18186030401351c9808e125a8e3c5530aae192a8e2c5470c950b660dd86cb0b461d0a0c2c181030a0b628e1c51d1f45470609a814aa37f13c42798342a37b134420551bb81da009a8dcc25704c2391a8dbc25b1c69053e0228496828b0514279814ea36b1bf438d51b3811203228d8c6450cf946be2da91ad90261eaa8d5c12f0a4205228d4ce4b1c9e0cac71d5055a0aa43da8d3c5850811457e8af83b69f2704dc7c951a58a3e1894394500f8c361ca2083c107201d447627984f106da44741b6873c911b1a4444651a38bfe1bf438e51a1876622364468492a33f) (ReplayFast.packedGroup 6 0x47b614791eca593147426a8fe510d721ac09052c78d9a0dc48a752c58a3a13547f2886b25794b0e14085af05fa1e52960c1010d9a0c1c7ec83f71ef14afe29192b2a57b04041878120a5771bfc3a383770e7943668d88a7114ba29f451a90d91406291295cc1a5168d4ad65aa92b517294ade080807b061e3de295ac50f20b54ace09a814ca56304041838120a55f1abc350855ea55b0a142d68794a5571a3436a4a05825a0d5c50281549eff3dfc36c4a0786920d5c82d8a0707094aa62068500816b02d43b452a784f20be407c923ea543145c95052a589ae0f6c20252a3850a2d2a950c7530c8a14dc2ee85309f0b1b3439d47739f0a0492029c053025204ac3b9878f01dd4a7e35e82f90db14a762bb85d2a4970d5c925529ba50e2bda304c5230e8e1ca4304872ca5331d1c393516d89e245b294bd287168d4a56163857f24314a4e9438b06a5231b2c3a1528f83322ada82ec4fd02991cb637f85230e8e1cb482e903c8d671acc7d0528b86ba0d6c57b528784f248fa807c6ff0e8e403a941c1330a01492e1ad8b54a2db13fc0a64f499e9244be1ae8357160d3d265d1836316250a3e0ba909f051d3cae27a845c9bdf16940dc43b58a8a45b2147c421249605d41bc842125160c5c45f83a3076a4a24401803d062e05d4147828d14fa02bc5a38017011202dc03e8def09be0bec7a78b94876b10840ba831725160e8c45f8803250e44bc1bc86d1076a109492f85ff1e563d2c9428f8b06164a0a795cf2b0d1a1b4c1638f49048607fc8ee43b5884222fc9458175062e0e8c401803d225e1b44147828d015e005c03e84df1e9e3e2c1da528d811248a2945c3790eaa4a2623d8424876b00f4943928303fe090c94281a1076a0b0a943c03d0032007c07d80af023e0a2426f807ca50b07fc8ed5283a4320ed415f528182020bca93fc0fb004d48a602b80c4a25f05d48e1851d241a13542109229084244ba914c3c32442429c18b90b524b2489c929512f82ea48a27e7c047225d0cce0d28fce84330a7410c8332a4fb04c415a525d83320b1a8a6c0450299127628e849d104649748a6527b836606d403285a48133026411a527987be3f628cfc549233d49de0c3818b049549d63a5859692c71d5c1b489630a693f3e7e782daa4e70dac1cd5271898e42ba937c1350e160d0a936c7ff0f523d328b6c54f0c4d420e1b39083054e45b2935c4af09620bba407c1790a2e203a934c2490c59499e2a385550d69476e2c3824323b52246448824ca4cb084c92b82169123151c448526384724402930c585008a3f123c6c51d057a1e3292fc2470c5949762bf85810939456e293915aa363131c2668c24a20302340574fab844e0d0a3c6c8231f551cfe2bf86b4874f19141d345978dfe1ca224ac47516e10ed62a482b4874f20948d884fb0832170c8804055890a1254249906301d20ed402a859701de1e341d3460b8c16157a082c13102090e86278875506d21cfc1d091bf051a401a92dc75506d20e7a849c2bb1e3d1096212909320df03f4837524d903a03347ba8b14884b1094849c479180d258e2579110884b4934212847913f1200e0ba909286171b341b58101061605d445f811b023e1fa626f87e8884b05d418b88bf0236451421281011e9e137c1b587e9807a0e6c17981f30dbf016c03e4425917e05d418b811b007a149c2108f8b0fd225944b18b9117a61af407c812d0dfa0d8492c8c63090a131c34884250f2e217c401815921aa0f5c0588a79244a052405c84ef08ae316a212d0331ee6143c26386910926109436f47e989963e2c45f8175062e046c01e850f0a56207406687e9225a3dd458447e9884223dc47c8b570fd22e3492cc4d52452429c9108f768fd3143c265852b090a1ddc348881f20662074293850f025a1bf43f48425884a1c6292bc05b0375493692692569f170da409a870b068605d418b88bf228a0e6c046914f04723e2a92bc47918e13eae7d5849ca4ab1ca4123908aa4a7061c15f525193ea493e34690a2a49b1084925c1750a46425c18b88bf09fe04cc08d803d0e961ca48459249848e02ba923c0b702a944fe91c913ea28f451c0a25245825a0d245045243940e0e1a920c00d001e031291fc0b706ba28140ab4795825a0d5c3ca923aa47b09fc08b523b825a0d5c5065239814e051291bc1330142052a91ac30503320842919c3ad091212fa7f2c49709aa3f947d042ad855a48c607d80eca45f12ac25b811ea28b12bc8a24f0981fe01a2783c18d03120bc2705cf071e121244705522d881610142bd8fc4a457015c01e807ca453125c28e84d51f4216141e8814f0289489609981310636046c01e9224a44f04c40c682b50ab63dda36fc4850a16201236bc6d709421b7a8adc12d22b54896057819924470b1c15f86870569488607f80730239468e03d9150a2ff143c1d9888ca1b3143c34883b320b643642494edb83ae3b6a8b4c50f23452af62648abc94130d7450447b18af21ec27bac0f922fd1dde2618f7488230dc48b443a9875210421ecc3a90eed0e9e1d383d88c37166430d416781fa059a0cac523238105fe0bf8194907308ec41c4511899e144290fc1771d6505ee26d817a8eb714543ad521d825e05b40a44fd9890e3f62252c0cd0a4e1bf4818812d094a1fa290dc4870a3a17c628080950be14076366901ca04b)) (q (ReplayFast.packedGroup 6 0x5523cac2750b621e52806c2f9201940661a486fd24861c6a3ead04d23410b5e35e80f905ae1f547eb901924b949e694f885d10ce03347eb925d9eb2139c295523f8c3a47a60568442a34314242955157a2ae1faa8cfc35d06b62bf2887c4a3221d43de7e38222a1c30d745854f4986ba4262784c35720d92e1617e827f07112bde26582f92329297632292c692af0bf417c8a3291a30d6c5ab480d87662e1202ac055092b136c28b81770a650cce18d925c851f145c0bb8fa280ab0ccc02a868d2146125414782f505fa29c492e8ad8851f015434690a311a212546128333051e2f2c9568c63101a148c37f9298901b125402a868d21460a3c5e5833318ce491459d449580aa1a44468847509291cb605b82791409125649a893318621bfc3048a12851f2344199828f08ea03e49438b1e851f280c38591e900ab23441998421051e1af417c835b01f24a1c02a84950e5a13347bf86d9050a21744ab80cd21ee049c8a6472d85f230945d8900d218230c224ac421026a453459d405586b60be435e84c70a16468402a428f851e234424a428f86662344501828f05ea203423a81010d9a3c1c49a872d142711ec616480d88ea2032479c19904a5203658f8c31248a2ec2147ca0311a20ccc2108a5d11e6280c4688333051e203413c8475163d20369698bb107662e147a48a1310192976468833304fe4b4c23a8bb091e723cc13c92d5144923ce47992c523624b4459d48f394ba289426692d091a30ccc21092d911a20bd417e82f911ea23cc51a807b1ef212dc07f80fb15ee1a348cf90a30e162e2c163869103362e54013852301164afa57bc8d105ea0ccc17e92d905f228d403d8f7901ea3d5c47988f515ee2d54818879720664ad4396847b17212bde46882f506660bf496c82f9146a01ec7bc80fb01fe12dc07a913511e623d426f870b25162bdc05b81570f2e3dcc8708b8517160f0c28e802701163e9a5c2c4c70a16124a468d2d9066610845c28f09247e467c07c9287160e289446888d3201a48ec94b82851eae1cb45a1519f8d1a428c47a88f3146a2e2c03d8691172a3d5c18d85230dfe1cb47bc82c70e560b0c07d8199233e0ad291fcf09170a4b64199927901f248fc94392d3160d48fe19983e725b23c249258b8524f20154139828512ae4304967900d148a2abc91f8bd2a59f2b8c53e8c71247f01ec18d923e92af2f2c4ac895718c64034633929b8dfe182202ac0f90d7a149c263850b0db2217442f80cd0fa23dcc02a8156a4f32d5451a92d300f609cc142831b153e2e4491fc1990b9e085a784cb8525b20ccc09a870b1e121a3485191e901f24a1c51288d111a62cec03d8691168e0ab418d8523257e3de416384b701fe066c83e51e98d1a428c47a88f3171611ec3488b910c122e52784c70b026a2e1496c84df066647a4945923f24f203e49438a25167601ec24383c30a3a140478482851686173c81b846516653c2607c928711a623441c487eb019a1f44232815705b60b5c59980b103460a741ed841b1e1248c40135279a47e4a2c57b929b04f24b3a8f4cb8525b2137c19984c7251648fc7bf86d904f20a1442e8a2515ee2d0c066807b01f2173c81b91e902ad48fe25386bd25352e1696c833304fe2e1492583890fd6033491f80b71eea28145aa523f95ee44b45834b85866609fc96c84df02a249e41ae923f08f60e2425184a701f22e443f7880708ca1b745c285ab0c8a209420d903724523db293cd2790d1a428c59d92790e161a4446888d3168e182423d8b42a4f31c2c09a84df25b6131c46888d31676119424383c30a3a1acc1568b330a02106c20c802720a203fc93c52db866609fc96c928b15ee1af47bf52d989be0ccc08092030d9a280c96c82f505fa3c1c96d80b704f20d7496e812d248a05543cd878702024adc7bc8a7d00d601e4039852301ca02747d352d994060ccc96c92db016e09e450292dda56e291296cd2d90d1a428c501833304fe4b745e58a050f2a02c405b80b90b5e314c96b8f6ca5bb0ccc13f92d914061b3426f92030d224b7405b8a05121e2f5c23d872d17a54b76348827f0d9a137c9018101160e1e542d783071e0e2d0c3968b46a5b34b6496e92c1256e29c296ec33304fe4b74969d2d3094648ea96ed2d914061b3426f81011796121c871846517894b6619984c725b24b6c13c92d0a5b74adc51252d98666280c263827f25a62c1c968c35d25a248fa969c35725a54b5e5a186451665321e66580db190d453624b8fe50a3a453296ad2c516754b4e91d92d1894e3dfa967c4a31efd4a261428b42a4ff0bf417c8a34a3db08f488045c184f209fc5124333851e0ccc49489270dfe1824944405585b60b5c05c805486670a3c3688c0b23da4b3c5b286bd01f2170460084c70d222adc5898365234e295417d833321a9469e26f807b0636066489a9219058e3e0c8d345c189be24a449384870a3a3e841e186b30b822e8c09a870b25660ab4280808b004e03fc03992791ef2414415c85f90689170626f8fa10d461a3435983c3090e143c49489270dfa44b4232879717f640cc1ed915d0e3217fc60388250832106c22d90510b8249fc96852cfa3da137c1478929124e040408283071ef201e40398f77004e1b3455b80a1029a13b496752c1a582125a968c487259f438c966c46517f54b2e0a2928d0235) (ReplayFast.packedGroup 6 0x4b485f4ec38c4a47a23b9c135016e1dcc76181568c7f3dd457f43c7878e4aa21dfc413116e0f6c31f840d0c2a0efc7b2440d8abe103484050d988da11fc5c4909116ed42fe05b9176a133148424983b120fb417421f44538636114a82bc4b701fe41f21f0c3e1097d411e2cd85d4a01b0c1c08d500b865639127f4cb67225a2e92784c6ff123624643044e778dfe1d1c8234e6b8b023f1271fc42517e536ee09a91e6985738840df8e38971f1a3494f4af5805a2bce2b78f4c95d72bac73c4af1835e01a2577c84b070d2bae72e83811d092afe1a787e7108129de40a87b2947f01545324a29a2a61fc2508cd271c42070c71c4a0d81f20d6c0ab4a0b86b62baa503c1c91e39239e0c6818b067922361ae888e90cf03e41b28a1090af219c7eb92ac906b148427e90ef1eed1f2e0318fe88f2b19d43b34769860649ca3accb5d225a2e6a391c057004d1ae62639190899b13348bf42ed898e1434348929f05da416a34bc4cd0e45051e290831b0236114c0388f77028e48c455f42ad898e1a4486a413d827a0ab2271c759087d12a613c92a288a701dc08d43eb86b603e45064053a13e014c1f5805518960cbc57143eb88a61ae402983eb05fa0be451d91a308fe2dda1f5c3570996014c29387690d7a03e489682d724f248ec3cc80cd0d06201c3e9881d0dba0b6c7a9852b0aca072c2c986970cc2138c42b84a9106a0fac2da476980a62a9419786d788f22e0a35cc05302a2467c35c82f505fa0be451d8b5b15fa468c8e1812b16ee451c5c78b8307664b2c05b8dba8d73132c02986d70e161ae416b9279053a1a3409a814505860b141a2831b0e5b010c046823d23be08c235ccafd23862e3c35c8f528daf132c0298b5b01f20b5c93c884d053a1a341618389063609fc52546b9904e1fcc84c445380a6114c17e86b906ae04b485a8f4f09be1aec7a9881d019a055405b847f16491aee23f8c2a8d73280c525900b08fe2eda229c30702021b3478380531cf2114c1ab8e6d0e6e39d41ab812d060e42d40298f4f023612b426f86b900ee01c43968b4111ba04147a9802708da207459c80cd08364b3c22b46b986ae04b435c86bb0a0a3d4c425881d0712033492e46bb98561e5453b46b989962d045928a291ea616c440e8821019a201c85f903088a7280c85a8bd11ea6209c3f9845304f22c2a229d0e1071102f6286869120b5014e22980bd213e1ae436b80530d7601540958c3e8daf01540958b7c8d77427c05e845323861ae635c82f900aa2df41978a9e8d731ae435d850d0d22014c5038b548d772e2c8068bca8d73492c35d812d06923c2450587ef2146201c346910e88a70c1c08086cd1e0e280c05e909f0236114c17e86d70ed201dc0388055020a491448886b917751da67a784df216a0b2486c8a65065e045a36bc3070236234c5128055020a01dc0388b2b0d73009c7bb86b888a7280c85a80bd213e114c2868691140e1aee02a8bbb065e2aba229c055187e0cbc56c40bd88a602f4347c1850996468441387f31042201c40e87d1019a1af417c868e817b1f2c44680bd05ea0bf435d811b00d6223426591a1104e1e240958145013a1b5c13c80b701c91b5e5788a1b157a468c57746bb825611e45bd40bd911a02f4095c5211f4502f626591a1104e1fcc44687cb213e20844038a3f0eee1a4436b85670db21aec35b8509103e3dcc9388039074a443c819881d019a1b44579838902a6055c274812902561c64077865d0f161e4c409827f0b6a11c457888e7017a1da2579c37906a20d748a7911115e21d9c230864515e528fe7a48af48f97470c446468f86b603e416b92791eb20b6c36e838902ae1a3c09480510b26072c12d82a50f9606aa446c88d030b40340c2488d911a0bd417e82f9023628ac03d8b4f08e22d441978a96911b223426591a1104e1fcc4108807103a1f4451f86bd06b603e402982d724f20b6c36e8389053a1a340e582c30636290a51fca97065e22ce23c8b50911b132c446924f24f1223647088df152e48e4197925888a7280c22946b98a424552229c4530d720bf408083070d9a3c1c1648185216a1b447a781052472046c26f8145014222340cc80712432152c013488d88fe28fa35cc45305fa040418386cd1e0e0b240c28f4f0236137c0a288b3022e2a9c01e807108e245045544453a24e39ac3688379213e0c1c73c87670d9a0b240c290b50996468441387f31042201c40f9033103a033428481511e9e051491c811b065e137c05083cf1cde0e949048691111a443c36c86d71cee1aec35c856724ce48a411a8db51c7e415c1a8873702a60e248dc84e908a61c6282bd0570cda1d0a904c47f175d449e08083070d9a3c1c1648185216a132c8d08821100e2ab434886d711660c1c7a7811b09be2a9c0a28471007a2aa42d8914100e2045a735c3071cd543de23c8af095d70d74575488d89e248220c2c4cb2342209c3f9881f206620743ee80cd0a1204b41ab834903090cbe0568144830b1bf482d84a520620cc40aa8387065e1c7434785e101ee021412b90f70545014e348850d098e121429386bd05f20d6c07c929f111a449c42e83a5007203343e890631eb2055c0c28052a5a31e2c07752cf81620552962c575032d107e045841ea56b0184062479d8f3a054a956c4cb23414a662598500a52f143482d525d84c2)))) (q (q (q (ReplayFast.packedGroup 6 0x420454640e581ee1bfc30a82d714061b342738307218222dc47d8f53103a209c06687f30f1203940938155016e218a072c1011e0e14840a6809d014602a40808923071211b417e8771016e0394241847f00d63de45d9477191862c0c50e84130ee21402491c28504f22c2247dc483179922de16b86151406139c1ae886389062c223bbc489230d03de30a84e705ae03dc58b818512462074066908109062d2a36ad081152903de16b8a0301ee139c30a8bdb050a1b4458b8923104e1fcc18390e107120bf45258ab50332225c94a9219058e16142c840f7899646844108807103e3dcc40e80cd0a121b4416b8b17060e05d430a85290ece280c36684e70842218c44b812709fe1cf41a8815502a6129c07b88b70d221ddc938910f0daa0ec401c80ef05fa159c2c88793252a20040cc83b70b5a291a45bc0b71609218e16b861514061aee2418ab08c2b39dc27382d70d763d4c40e80cd0c2a04b41ab8185210211b40aa80b11672191445b461585ae139c35d8f53103e3dcc58b81010d9a0c1c78385210996185447d83ab0762336434682c70b12011c58883d3015a225c26f8f791f4e13e443148fb8a4216447b288fa8c2b1b4430a48fb9406225c2368aaa8c2b187430a8b17060e280c47d847f154d1aee58b8a0316c606142368c590826209435d4b638a422d8c5564b1782021b341838f07020a148424384d5092e483409083c910c6459c0134b119f32162495b83d292473d4c2418c6a9233461415f48fb82024a547bc92b700f20682472c46d17c1238e23f848317cd22be2368bf88ee312ac246802700e24af2273c47f09cd1b760c6925289cf0b5c1838101020a05d426584e723423d4c24186dd20123de46028c031246249403980791f52009a36ecbeb21822f8a273c483103a033416b830702ea139c36e877121022c5a3b8ce7721022c5236ec81d019a148447186dd0ee2420458847718dfa142440f9033103a1214348877722b61c641d890488dbb0404290848709aa125c804920d02420f2448c86cd10c63e9a273c2d7060e0404082852102ea139c45792b3174a2e6c5d48fa91ef201e43b844e7903e148436e88af2566139c5d048af860e040408280a3015240743b8c8fd11f61dc45cd488d80e63de23b8cf7900e6009a36ed00914062e6a273c5051ee6132c348909887d3189439542d7915e03e41f484cb11ca1a3c17c835b15ee49e416b884d07121a3414e8281250e09fc16d90a31ea60b0c18d8a7285030be426580f906b621341c48af70d1e1af4446828105b614ac273866121723d6216dc6bd01f2207441080cd0fa2201c896815705b61b741a780510b261dc43f248e5915e0fa40ba848311c93d6e26f8f5a91cb132c4728c03249a3d4a472c5212182303c8d0881d019a3fa409a88e492af1ac486648f38dfa14248d08f710e3922be47988af0a4218944ab48af87d222ba3fec78f0ff933662828492953b0d5c50548f382ea0fa44798a9d090633623acc7590a0133665ab818517312a762418b6691e7148495980ad115f120c55048ad8e0a10ec39087588ee70a145504759852e33621f4ce7702ea0fa435e90d90d7a148426591a10eb206143b98b63152d1dce29081352566225c05180a90d7a129c3b9928715051dce09e84cb2342207406686bd094e0bd417e88ad115e045c013870b00e203fc541812109561dca3acc81d019a1af454e8135112e2ada1f4c1750a42132c1f4875911e6436407c82f906b649e416b884d07121a3414e82c3063648f45b1c61d12af02b48a1889691e74554804847f17d51d661f48521099604d495988970eb22a9407c82f906b649e416b884d07121a3414e82c3063648f23acc13502ea2dac3858759180a3d4c40e80cd1eea2c5a3acc521090e3f6c24b43e982ea193421084cb0a4e14248d0881f10423dcc40383e90eb2061434788f316a642bc3bb869100721b6436a82fd0ace441407b895701dd23ce3478185099646844108807214640243468b4f0daa16c45158b63152e0a2c30e88f296c702b454b47598996468440e80cd0c9a10842938b6301f2454c8968ba1201211fc3ac4b638996468440e80cd153b2d34477d08115d9238e0568ab687d3132c8d08821100e148409a813d2566225c05180a907d21a3c47188ef0db21a4454e48ef8d1e108447780f716c62a728a3c07b1ef12d8e26591a11042201c40f8f730a1242bc3bb869100721b54077856712af1e4c40088f187da0eda477c2fd05ea19342108527220a23bc478895716c6009c03d80ff1ef1441626591a11042201c40f8f73103a1a448a34b6388fe2dba471c1350a42238a1f4c1750996468440e80cd0c9a108429383e901f2454c5ae8f7516212d7609a852111cb4acc471c487092e10c488243e9899646844108807103e3dcc40e8509084245dc5b190af0eee1a4401c86d50ace0fa407b80ef0f26200423f83b687d3238c47281350c9a1484210852707d216c42368b5d077e2d828bbd00908fe2d728aacb6b180a45ec5d448b7882611621e3c487082622dc1e35153899646844108807103e3dcc40e869121aa451e1f486d48b2314842c850cd8a42189486688968b2313f40a0844480d312e403443e98a12132c24290af0eee418c01c85670b220fa42da83b7224f1fe441850ef9ea631aa85fc51d256520d641a814ca103) (ReplayFast.packedGroup 6 0xc4c55c46198d4e25344a5861918a902ce210881d019a420405990e5167117861bb8a16894b0c4c78340b3825a0d5c40e80cd02aa02cc840881f20661292087c10f021a445a252c12d0fba142437e8349094a1c7419885e107b30f643df822291d3039447488ef025a05d4072846d08fe2ffc6308c2106ae14241a4900910960e1c56b827f234e29b2477c15301ca23ba537c135244d29462618cd89433132c8d847b189be48822fcc6690f6102662fc80988bdb148c2f64a0b8e9a43b24b0c50f242523be2368bc8915b10542fd47c3890611b45e340b5816602d2306c46d08fe2eb216bc48317b1054e16b87c302a6480473b81350e0a479c0ba85210d821d1483b87290d361894306902305aa0c8c91e88ad257d054e16b9201026a1c148f3852101ca23a4186848b02a619248ae860d1431054e290813505ae1c14072815311d339dc241846d18bd1f0e16b817501ca1f0c38285210e8a1ca43128ab68f8739dc3e14895912a402462c48d7893231aa16bca0305ad1d661ae8279016e09c216bc4830eb2148409a870b11d2054c3248647061a121c20982d711ae3dd4066881d1ea6256c4778ada91af1d6429081350e16054c186848b08260b5c3bb88d722ba2a440568623088523a63ac841305ae23a43238649090604d429088f7154223be056840c91d3148409a870b02a51d66072817505ae1d6423688ef09062cd47ba80cd103a3d4c24c8c5490ab120c63a47598a521d9c23687c310aa104c38581350a42218c3ac828515c9215629088e915ad1f0e2418c0c85af1c2c0ba81350a4203944af82d710aa1b043a691370b9a4014319873d06a211b43e18b89167229bc13c90bb1ee9215629081350e16257c2368c608f871cf41a8846d161e29445b08f75016e09dc0d287c30f350b5e29081350e161ddc16b86c109c20c7c36e885485af03945018521026a1c2c4af846d16ba2e1c16b881d019a3dd459b495f8c8a054a477c521153623a605692b2916f07d414c44458c3a111216bcf53234225844af8c5709920b5a44ac47f1845218e09a88968c7f0ebc1d58444881b1c2c3bb8443087e1604206449d85ee0e221e3cfd723410efe269906685af0efc1e38c288503007401183ad1129054e20992992119039627386ff093a18fc0ba852301ca0b5c26f8153020a040418392b724061b747bc860900e601e47d380270142022c14d923d19960bf408b415385ae054c1ab812d0e22132c14085070a56212c40e82db170a0334818908101ea286c358c31b228d0a061ab812d09be430438882810a0a3d4c425881d05b62e140668a310d6240c20a9c2d709be430437f85230e22132c45b85070a56207441382db019a1fcc47088df0c122d5c1428a0b170a0e2451582f500f6048407a80fb02a6049c0a69057014e2a5a16bc4790a46218c47488ef21820b5c2828aa788fe304a16bc12d099614ac425881d10422e140668807206242042538a21060e2c64544900f03320b5c59648ef91d20c1c36e86ff120e2eac304847d177923a643190c10e2222dc140850511d10a0637f8281127a24ec30448e9825a1bfc38884cb0a56212c40e882105b62e14066880716da23a44758a31153240c4304831b0332129c5bf82d785ae0b1a45bcbb916a20b6c7a9486386ba0d5c580449d8c7e139c0728705093a280c09a91e724021824388847905023d4c16d848316fd0a065bd828118811ac618d807b01ea048216dc8270fe6132c07c82f906b62bdc94382da893b04d429186b1093a44f231fc17509ce039445b88630c7e23bc29484771c7d23be18386cd02023c1c37f88ef0c12288e26f92028c7f05d445b84cb01ca139c43185070a562074066863e90c743045f78f53103a033443148ef88e23c223b8c0452155170e2e18770916f05d427380e50a521c14900813523ce182471f8477140643045f78f53103a033445b46d7808647b230ac199057d0d8e1b18b4c89cf03940ba84e711de1b5c511847914062f048408615019a41146224a2388f22cc250ec507205e420236bca1d254e1b5a50ed19f09962cc457e850701f20be457b852b109a0b6e5c282da91df139c4778a1d0996468441387f3030a288c1ae8b8508f2290495b847f1755288e0c28479160128760c2868f116523be50188ee91f70d7413c80b71bb523be26591a1104e1fcc40e80cd09ce1a3c36888ef06ba09e405b8157071203d417e8479153228c4236847f16f22db41ed91a71eae3f62477c68f21ed139e26584e7103a033447d847910c518fe31f912d11dd18fe31f8b4c91f7280c26584e7103a033423c88b7961a3dd45af4863961a42045ce478985fa09fc282884b07111dc62dd855e8c2b0c1c08092c12591139e8d0852b0a0e2fda16bc5ad255503de312825081cb03dc30a8521218203947a984e709fa0504221862505ad139e7a9889705af120c56d40e585ae185407b8175060e1b340808f0701ca1bfc08284e70a421dc43bb87888ee31dc428280e5103a033440f8f730c2a03dc26588632102120c54848638c4a433486b85908f1320740668521029a225c05180a9004e420414b812d06ae2074066815501622a448f7841307c60a14280875908ba1cdc667477181ca139c40e80cd2062208440382d70c2a03dc8608771219a1a3488782fd21022cf4511847d256e2c723b8c81d019a)) (q (ReplayFast.packedGroup 6 0x1b045bc48d18b36175a3b9c35d248d1c6e09787728de71c6c4dd812f0de62e643b9c16d212d1c960b68b168de31aa4392903d1622460c378471b8de62e643b9871b171a1bfc28d471b8ee612545c8871b172e1bcc5cc86a922e51c6e47b8b670de62e64072871b1ea6427441388d10fe628da3b9c49517221bcc5cc87450ee623e251bcb85212e28dc91281448ee72e5c38dc0e5065e2a82379c6f316ae2a841478b9110c623e2379c8f716ce2be4379816d137604b437988f716ce0d240bb8b910a12212c1c2838705ea09fc3b98a3703320afc163829d0d1a1c6a379cb7f172e1bcc81d8b908de72dfc5cb8499171a143447b8b670692130c29588270fe61bcc57cc35515f11bce47b8b670de60e1a5bfc8f716ce0d2437e84951722202434686911f2d128e25191a096e7137487148f791ee2dfc5b98b911f3e20f44dd4b7391ee23e623c8b7e91ef23dc24a8b9091ef14840ba88f711f20c5c5d5847f16e51a9e0ba86a69f3f2e443b28055172d3e5e8518b8c9f231484056843e9ee30aec19e4f658afa411a7abd1bf23813d460c6818905d5103e2b3840e8a7f14fc0d6494b8b2a1794133894a9e4320b43db8f890a7a20a2784c4ad097612cc2cd820d07f2175a776c16d1ef939de0da907b2521390607280549c7f3ce477782671db1376e1a4827a82470c6c03d812288b309dc22c4cd981f6139a665c0ff224508ce7c885ef1fee08ca3f4c1750fd131861a48ab298b30d6c1ab8b5898af1cc42804c55803600840644c05813e3eb41114bff81f248ea54ec11d0412047a379c2790de526766b780d11a29266e54e899d135e0d544cd499d86a60d644ce48d186ae23425fecf9f013d017607f805c97f3499c87d4aed8d22271a4cfcaff133e0d845764beb820203f41bb4be381f6415a547c495151d2f262eb85d50d8a3fd23f4c101062e3d3c40188bf095e1fa25e1cf291d6e070476c45b98cd616e25d5c4df0236047c0a2814900f218325d4c8bf10064a1415f4ba189aa125c853851d0236047c0a280410c1904e609c8164973f3cec3698f34973700ec5c4d161076d2e1e0138fd11f550b6e16d857920c12de6270832322c92db60af80ca96c715bc7524b6184ba18ea5aec6ff0a4604bc0b890870e9212ac25784b10e7617c47be43c7878e21da5a6c16f025e44740a44b3982e62cde07e9071095e047a514ca29070d1b7e184810109c20afc09082f10332067436f4b1d82da42223f0c067036d14d628b81710a6916e62dc870723e109ee13d8355070d1c6e37e87e10e352c660a9812a962f03f4273c31f20b1014e2738052832b1c1409a8195087614924b0d24312c12c4635585770de102ae05280ab004d2c0e7e6882896031b043a04afd8b3e3efa57bc489091613d427b91e28d2b15c434a4ad78af60f4a55cc42707de0eda34ac49107723f0434c42e589220ee47e08694837312c417281b895571be473d8327065a390237cc3270656390a112c5e3044906e637c81b900ca12fa54dcf97032d24261ff890895233c847a64a8d951a39648db8dbc951b2a34130826f1c492a366d8825d1b592a2e00b800f00f92a1e328903e950b0b9c88d4a838ae600dc7a642a3859a0a8a536c1c11e991ece3d987bf129706ac003822292331914828917c921315ec2ec48ef897612b48f548e986da0012457c057236504de09b8164915703a407748a99a9e0fc4799489580460054057488f8042004c05745858b0a44922e6c27f05062c52293c5270b990a8e41687c91dda14fc15148058a42104c91f47dd8ac6164c1f9865b0b691f0e04982348de70a1457c46db8d221b6a353c0fd117e200c7be803d2356448230cc089004e3e4c9144609951e2a4c0a38986893f1bfc18b8175093e182414a908a8c1b13fc098905688b3069413843e388aa11641f180c48bcf1384379405180a2096c0d545cd9c2638540f08e1a82d304bc0b445278a4e075c0e98e708a4f39540ed8e4c8a4b148c3828728894b0d6444744858d9a1d0a22bc1711ea1112e385873a87af0b8c1eb440f87e20eda1f4c335067d0f5e0f581b285b70c8416a418586a641b20acc6c10e9a17320a3c18502b2051c54a4159830a039445588a9117e200c18b803d02b22a3426a90a7023e03fc7bb4159830a03941858a8305b62a1445f8803007a0d84096850901f21af42658525090a1a441f4811721aa2174066906322b605641eb840f089602c422b8a8a87d322ac45491a300e22a1c8a0847115110b6e7c5818581ca2adc0c28a852386280c5468a831ea61a3c16d4185956e061454a8357025a22ac45483e9103a209c06687f31eb22e145418117060e127e072909708a6046c0388f7687d3132c295847f1ea6141c5438a8d20122a220a3c175028e42745424147861622ac454832522ea1bfc3a59097117e200c3508609211604cc098803d015e0ad40a382948683246416142ef82160bba051c135014602b41a043d9825a0d5c0aa433182021b1425240b38a420fa2043c15311d211b423f84830d4e02cc30684211ea6021c30c8894810f0d5c09685270a121bf41a492452342128c24f90310f2e1f7c4028331010e179c1ec460d88da18348048f53178502ce474846d08fe120c35380b302a611b43e188e91212242c89d46a782ea054c5cf8be117fa40242e588af208a1384066912d16c2) (ReplayFast.packedGroup 6 0x14747e248838aea457c0bf479d89b613843b3476388ea12043014653808a0f5421c91bd22b10b9612b8085217909862b882e482fb05f413086530cae3a52130ce570c9e395212dc25b1dbe09846e6425b84ba096c6fc44699b02364c1378d6088c73b3478b826f1bc10e861d08e3504b2388a1d0c25d04aa391a0bdcea10ca23a7a0bcc9f313fa1a444fd416f9ebe12f483440cf91da25aa05fc1991f0500164428005019e02fc0b7805511ea25020b7c179000b05ec002849508da2442067c79d119902fe05f816f02f6118c44140bf874205e405f8469074205ec3b288fc817f0e84234817b000a02fc23789150ec6463c4808906817f11a41d080bf0e9e401205fc3a102f602fc0bc88e0817f02fc0bd8463118502fe00e85530376008c0b780cf06b60de4234817b000a156c01280bf08c60ad41bb8de71b920b340d28deb06462262231c17907432214234817b000a244447a894108c6259422f918f126905be44283a102f605bc48843a1874211a20b7c16f08d124e6360874d0895240622f890092430d4487a490b8d821d3488948f58e160ebc244813522c523b63488958888b36b46d782671b790b0e4ae869112e105ee22282c302ea0c942ad80250a960c2c15a88bf100605ec291874b0dfe49548458b7f062e488a222c885088a0014237849512c922d6142838891130a143a9c2f9071111163a98a2308891d4e47684450ea6221445a920511ea49fc451827f0f3a2ffc44448ed858611a624a800508da25a2233c3530a691116002846d092a11a424a8005088a11b449a4445800a119c4768941088a22ea476c45f0009226e26792168ea71d4c495846f0009111629083ab075e02b42224753910a24a43a980050a2e4284235891a8df339ec37c8e628f3b03f447642c38f3a226c485817506420c94012855b05920ad445f811b057e0b0c94286e50745242e907879c91db008c00e8adc8f3b12543ce800508da24a244dc4e1092a12241d691f5000a11b447a479d9f1a221442888cd000a1e744b280b909c204b41ab8379064a12241d68159113647d4451896b11ea0bdc13f83491f511e764428851119a47dc47a80f9025a0d5c872896b06920a143ce48cd910a1254444489b89c212241d686c123ea4aea442c46d0009214607e92148ec713643b18f668eef03446a74535825a41521d0c4d90e9e14d20bcc70b0a2e04d43bb416f8d82444c834874d238d03d635c869110be40cc94b4005800a12544a740058756125c4a6800512aa47fc900888512163d4c40e80cd21022332002c0f512a60eac24b894d000a24843488053110a05b487a80051242014c44283732042242c47683490dfa1af417c885081eb0eac24b894d000a248424483ad09c248548fa80f501fa23b4442835b1ea620740668ad302ad0016002816f1ed225520b7c17906de0c5444d816f12a6253434887110ab6152c35a8175000a04d42ab8553028a052429089390742254431385d50bfe3d1a1b7c3ab092d05e60ba800524b6001409a8179129e05d40a48521127211dc4a84179800a05e41b74005800a05bc18580250ab60ad40bdc3ab0ab60c5c24b8340800b00140bd894e800b0c2c476890b11d2001437f874b110a0d4428d812d20aa2532571c4d924652b760648eec82df05bc814890a82df0c6456e888502de1d4459b4add864a0c642ad80250ea22b7415a906102ea2ea41d14add8eca253c3a8831906d60e7c043847912712b4e05b88cc959313dc25f460b8c2e182a28ac5150a612ad640a87be954b15941f883b8952b057c9144999846e2dfa4b1c0d31be11f160698cec8e03344c68b832b1a351b5618b86dc842308448c6821686cf4a1c54743478d421c0209dc13b13320d1c55b849515c60c5c59c875509062b9a1a3c13b13322c743e2849515c63d4c41387f3068e2a9409d8999156a0d4c0b68a9504f20e2458b82f915d10d1e09d8f9f027643d44cc413b8f8a12545718f53103a03341a386d5156a04ec1b387e882771f1424a8ae31ea6209c09d8a948dab1f1424a8ae31ea61b5440e47c5892a2b8c3e2847915a51f1656e87c520122b2236ac0cd0da91f1624a847f15c51d6628e921c86df145c4b14347a0762a9209dc7c50fe61e7c55b82790d9a0dc496386330276266405b835d0eb2055c1c481a301ea43f209dd2c706e21c2c09d836f22060a9c1a3503b9eea2a52817c0fd1dd93f767ee8eaea03b0c0c8414ffb83f63c927face3103b6383a207c02f081d3fa631e85fa96031b0458091810e793f6e70781d71c613f360ea8e0e9f830b8c83d486790ce46747ba4fab836a41ec36588729f53455c1c14f9f86ea2662315c5770cca18a20b0c5e90cce18aa048c16101220f8c0654f978af644927c4c02b00dd3aee2c985b51d763e223bfc77f00dd0ee601c83b8854703a41514853905a214a104c20905212eae0fa907e973303a48eb4b9789223a4a5c8c04507a2208c7e24b8d8ce23fea5bfc03f24151ff602091588e071ff4079408b8c5a18ac291870301152166248803901d221625bcc27f0939014e388805290af1af417c88570d712d9e7f283ce96af13540904b118a46403a57cc279070d1f561a487d5070d061617c81848c33015c01e861895430d6c1b08ba48e031c043644a378d8244421dfc6ad077d26ee270831f024123e603b812091ef))) (q (q (ReplayFast.packedGroup 6 0x2db486287370e6204040aa887b052e0a6418780950332008408a821482ab057c1c7850302ee0e0c3988737218a006c0588155098a319c28584c907b1140e0af92411fc905561c1815f071e1cc439b90c5003605dc26284c90a1e0552264c68d099247c442f88ce89930a643b3879d061e1bd20aac35102be09cc1c7838302ee13140aa84c91c8217fc467874d16862f4c9228c0682ab05dc0aa409580c24ad40ad809500be11520aac38302be0e3c398873704e60d4405884c502aa13264e4901913a50556720815523e2233a239c3830036057c1c783510162140c0a185170a42148c28e85dd0b8e0a5c14c86cd0ece1e7495b92bd03fe0c3c1b886f5129e094434685fd09920f6423984c596561b1c5f8447382aa11d44ef4155898a05540968bd308e62ec2262c79720661c6437e847b17a50f665eb8c6713fa302c6258c31098a0f641d99106899311e4264881d0a5e03345e089ef0db74204598452f903a207c06690330e3213a40aa852e8b8f17740af838f09de0e0c9208b6d0cda452c3a685230a42145c1b888c9119e203428b8523119e14842e384750db5233e5ea8b4513f631cc9228c08919311fc29088c88bbb057c1c785170a4213bc1c18b6d06ee1cdc8a585ad12721774465c47f119311e460c80e513b1177628b852110b611d42ee8b71185e277c9538b1e8b5b231c2d684751425231e23c8880899314ac7a984c91825220623f8483182d219e368885b10bf39040bc480d93be390460a46db96561b1e4f48c4b248a2eea35bc4c52159171e5d189d31626302c84090271fca2fc42888c0088a3452c81b841b2451113e26f807b206d0f8e23d848318290e0e0af801b24820e3c5b6838309e213ec39c874f07c50e0e14083831b76113c18d8291071a191439d86770d961b1c305444f85020e0c6dd81351406114432282970532218c0cc82bf066a030c22744518e7612bc25e84b9101a0082227c2c70c8a1924323921b05324abc5079295042a4a34128438386ee43145f5889b060e191432486471d8a3c1c14b829903320b1c15f82e9055608542af928d0afe094202fc4b3089e1402010d24102421d3c914401b96da1144950815f16da0e3c22886710cea19ac44085c724820d44058802109de13ec27e841b083248a4062801b00be226c140866b0cea19c42d5827313764acc93180af068a0a2c15382af0896408c48c85c3095e1adc2bd86b302420bd41c186db187e27cc7208c6487070e0c36dc4790db629a459789ed10ce2e0236dc0e50a5d0e0e42d88c7070622f426386db10be3dcc2888f7f17c922f623a8c2e870705e445e83830d221c547a08c2e918f11d461848bd98161a44604438387061fac3f680cd1ee628345b88b930a222e5244dcf8506ed00860af8451050219ac9208b6d08aa0f8c031802101123e9c5b684510cd6115425c867509e21cea440c41307c602243adc521088517769508be48b8f1494862887a8a5f276423f89e889b3006400f80c4899f133c20d80c4899f017c03185dd0eb511461c7845109560a64105820d096e0482228c451071e0a64105820d02be44d4100829716da171c309913102b603145f588970112024c04a92bf04a222f422a445182be0e3c22882990402082c1068297099e17247bc84bd17d6017c43180c50112024c95f82510f2a44ca267c4cf08a20e3c14b886302be0dc426c852f10b72cac5f889e918924a9c5be480d89de1152267c4cf02be0e3c228880d09fa0242406c297112e136429785ad988e120460a452f8a5e154e24189ea8a5f039423f8c1889b311e426c8c2f08e631ba26cce4113be11cc4fc44cf871e0a5c2cc8ec50e72216c0568141028617c2228c38f0532082c14b87b902be49045b685170e9e031402f880d095e136426b84cf06ee0bc42ee83e908a216642d6885a899f203426784d90a5e057c92085170e9e0e3c14c820104160a5c5b681352566154c12384fb0e523e0a406c15f2482145c3a780c500be018c3adc4bf0e6a14c23a7c0170042008c0448fa68b5b05042a9c3e30e72140219cc5e504ce3c747db8222866f0ce419b453784f24a22289c3ed11050076011801d018a191422e415d91fa0572288c691101905761d583af0aae154c2a588d911a6057446590d30a2610fc28889730a6e40e446485d30e921d5c46d85ad0c52231c1238e548a23234c0b8828082bb234c4aa815d11b605c4440415d92aa234c1d586c115c60574464874f0a22233a0aec00507560ebc0118f6b254a0574914474f91a61d3c46c875b11ba17fc2a585570842189c1d58f408eb7234c3ad88d30e9223642a9854b11b6226c467851509ae23242e985ad0766256244dc89b11a52566469874907563cfa4aac8d311b2145c88c84731191234e469848311b122067208880918f2554495827d118d2556142827911b1254e338925e8d2b00e434a41b9897a06e24a8c99b133d051e0a38a8e8db7131c36d48838076220a4a7c093152921662b88858929b1c247f449358ada2ae216dc6c105b5238601188e0922b08fc7e5462b8bd218aa488c16d19950ee62b883b891df05d4477487b8e8e21ea140c3af0501240612191fa8a8309242a048fda3fa001247ac279156d23b60a0922491c300848b5428185020012466c1fb1eb9230e72e8e79038e38e244cc12d0a120d2457748858a42) (ReplayFast.packedGroup 6 0x32dc06f80d918f232041238cc10cb61f742da8cb10b1a07c47df41558b320a1a048c18f0122055414b8cc7012219cc150415582aa331c3af837c82ab331c0c781550ae602440048cb703f2082463b802d06f6082c65f82931e9a1eac409830306fb02440c7829686f7331c0fc820918ee00b40c781550ae602440048cb71e9a1eac4098ff3197e0a4c14d83038c9a3ba2104c18f012200241048cb683f307e4663818f02aa1a3404884f709da06f48d7872a83f307e4150ccc102aa04ec38a8cb8853f0b8c79e41f9801232dc048818f198e07e465f86730ece18b436882a108420a7c65e815506061ffc3d48a83191d0c0e1dd8c8e853f331c048867305420a7c0048cb7031e0a4c0aa85730b0218a42f48cc30caa4742149c5930b1e32c466181f10cda0a4a150c18f012206f414941f98dd61e520c7c09102b700240ad8cb682ab055404882a1198a002465b8155090e331c373872117f1056e1ca8c9c82ab33040048c8f006e20643d3878f196e331415c8cb51156323a048ccb3012232fc0eb8009196e0c6c08b40919972331c0048cb7012232c40df8117041e0c5463b8ab7005a0df465d87371986097450387af0f460642048ccb9001232dc0fc811703aa31dc88d82e319760df41818ab68013002465880911966074c0aa815b0f4e1f640c74287891612242bb916e84bf0e4c663418f9966036c6408cb919660e04030859f03760b2417f415b812232cc0e9819103260a7c2b78cc082ab024465981d319720e040048cb103120bd40c78cbf0ad2064c3d187c702aa3304126865d156e045c1438cc7042e097c640809502b5097e12f8c9d072632ea14fc487007600cc65e83d518f105560488cb3090e05541ea815a82ab32fc65e8c8f07da024465981d30ad2064c3d487ff001232c40c4848b09123b6c1dc8cc3198a168c8b8409182aa0a7c6618cb907320dec0484399801232c414f8cc31e3631dc2d1818905ea122c24484b3096a12ac1cc85e90abe15dc2bf8581197e331437a8cbd08121b4c1f88be887330024658829f19863304663866d116e32fc1ec865b001232c414f8cc31e3631dc01681d903221eac3bc856f073214f430043d98966063c65c8ab704a20024658829f19863c6c63b81d9198e19b445b8cbf005a06443d587791982121c2558715198a196c1cc8d970842498465e840907e22f9a1c7c667054717a4325429f89ea12cc319829f02a20a8c22a80ca85470554663800919620a8c65f8675116d0a8e25984f50c66117464083d902aa331c2c782990c9a19cc22682a30bbe330214fc4b309ea18cc1c7845d09ee12d414f8742871f0e3c63b81d907b2331c3198009196213dc25a87430722113c65f867523b244544ba897b0c6a2602227c38f18ee07641ec858f0732106e3268298871f0f64319800919620bd40c784f7096a3cf41c7874287b3002465881f5197e06f40f9858f0caa0e6663b802d1f661eac40985691dd10e3e17482be8547076c2b48a6b0ce633040c987ab0ef2204c3b185b482ab055464e42a18ce6331a0adc0e118f1018e0f98f248013002424380630aea15bc2b48cbd198232fc1ea86a5054631e2031c00900c6056c14fc01b1939056e0ad82a1059a32d424582c9091a0ad465c83250f4e1f9c4228cb280c707040ad829f197a00ec6408a911986018c00442a1854232e21c1c0e318ed0a8664e815b0f4e1f640e082a105fd0d0e335820d05310a860ad829f197a00ec00481c105410c3e27c84ed02990a861c08cb3198e006c6408a9106850a7e3d588130012070414f8c79061e0a8c24584870d4a32fc2c982a107ce16d42db865b0da21b4c6638cc1198a1c8439f42a189ea121c27682a086871cdc661430f80120104151cc7701a203746408c9d003632ca150c4e3079d0a7e3d588130f521df40e08487008a0a7c65f86a515ae31dc1f3802d009e01ba14fc48707aa330402285930cb616d42d983e70da6430c662415b82b6070424382a08013070424380090f5e1e8c14f82a18aea15bc65e8cc107aa3ad463c429f80121ebc3d1815b94da00dc647400999760b3c0e0848700121f243d0815b21f206b465f853914da00ec0168cbd02ef1a9463b415b8382121c000804f14da3ecc63b8575197e1a9465e4009997232ec16784b505ea12dc0d182f3038213e427b848b091a0d0c15a8cb5064e0a7c15080090a7d05561cc8cc6812b00f4244848d01121c8a048ccbb00c71cdc663405f8b2a3b5453b863a80430a8c3bd401b96da00841c1801b02be137c2278fe308a100861c187310706057c1c78b6d08e6008436084e100be024403184b30129045623c8aa6812b1cdc22a4063897e1404031815a812312dc5f5813518ad017e27a8fec8043057c01088cb00bd0086239838316da0e3c2098021012a024414b8ec30ecd02463988737082602444af409596da104c23983830e6e024408a402182be0e3c23984e1012a0ddc5f58313004102561c783830e9a218c14b405f88e60e0c5b6838f02be02541bb87350e6e1cc409a805f022a05540bb84e108aa13d420d8fea82ef22f442d415582be0e3c239809506ee04d408a850307061cc4920827306a21b4450c885b1c8226e44e986bd05f23dfc346886725661cac3a79248822b2db41c1873100be1cdc0af845509ea133a04ac37108e60e0c0af801b071e)) (q (ReplayFast.packedGroup 6 0x1c2c2c189150c52390c2f492c702de3a34304826704b238b472881e91ced086e1b48e90834f069c7fa8e28834f069c73881c11c35069e0e281cf1c2903ae1468289062e03ac2d9839f06d216dc6548e791d0a32b41b5836d04e63acc44f8a35113a22844518a2512fe29147ba80b7025a1e6c3cf8dbf109e032c82084d9089238e416681a71cd20ad42a485510aaa1a0438386890d0e1f0c264873b1d46392453e86330e261c5438b821b043a11ec33184eb0752159441545b7a43e29e22d9c31701d60e7c1b4836b06da0d4414682890906229445386f31302291c0969055174229ca2d5c2430b1b047c07d92228aff1e940c942ef85de0baa1c8c871258e0a9c177c5a305dd03ae1c88317051248e43f488bf100623bc7c58243245e451415f9223003203ac863807c8ae716947ae453f848e22fa29ec2bf2446052400c8a6e8a73120c23c8a6685df06d40db86cd05dd0a8637c8aab05420ca471e452f890628d228cc0ff11190abe157868a8a071894220436381fa05b408e423198b226f41a989cc845f194432c8e56827f08c48bc822f027e14021afc99b12a20d8c1af836513810d8e1b189b089c70c6c47c44d3825a0d5c4258384899f1374360874d21cd132695790cf207912d6270831f21a11226327903e88e715b401a83b688a3193c40b444f81260322204c40901b6038c67f44099a2a03646d843e98e8619b439e43d98ad207747a643cd8f063e547e943998bca099c11143398106070c19c43938a3e110a1c1cda70cb6368a1bec18b07d247921bdc4d3097d0cb628c90e8860715f410085d6860315f410085d485ff11e459642cb8b262c0a150caab1cc10a4e7978f1f065a3bba143c64f0e3900761d6801d0009097e26584c318d9087e24186f28413004403e41fd86ae0d6c5ad41f98ade2a6c30141f18ade3aa440c41eb8a9e3efa0d6cc9519d21244672419783d63f020bbc5e90afe1c8431440f38ae6065a052c2590bca00ac32b858f0f7e205431c409197323f1c10f40518f761f345cc402b84b23b9a010d1270b6900261878cb9004232cc0048caf09f213dc2438c8f005601441c08349196e0adc15e8345198a1c54660824907aa2ab42488cbc80a303cc0048caf251e00ac0798009195e0c3c0218cb9004232cc0c38489091a15046608715156e331415e82bb035a0284013805b070500ae079830f197200846598009195e061c27b84ed00a205dc65b8381156e06640cf80910e561ca415d81ad03e232fc0f080a5005631dc1f98a4c814b00246578043030e1224243848d096612ac02d802700fa0294930840283e317e42cf8af6812300846598009195e061c52c81df012105de6478051001232bc15b8cb509ee0af466284ed0e5604ec187800903f232ba028cc8f061e0024657848707aa32f402882b7057a32d442c8cc480a30c3c0048caf0a8203cc65c8021196612d425b8cb70702014415d8cb503e207b465882f1059a05dc5b541f1896e12ac09041778e42331a028ccb7061e121c1ea8cbd001232bc2a08249191e12dc2558cc5092215c402840f3991e0024657830f096e12ac1bc81fd196e07c415d8cc501e605dc65e84910ae20824124854100a304840de830f004232cc0048caf030e02548ea81ed190232fc65886d300a2214c34c4209991e002465781f1057633141bc81fd196e03cc0bb8cbd09220c3c0c384f7090e12dc27684ab0e5604849178173012a27dc64080b7168105de0048caf057633141878cb9004232cc2458487091a3f3c1ea8421198215ac32f8607107e21043eb87e7069a0c9415a82c905fe07840ef8177197d024663b8095012103ce66281fd196e0de41878009195e32e438a8cc1090e0f5465e8491007215040de8cc70e2203cc3c9877510021f6c1dd830108421b4c934866f197d07c665c8c8f06f207f465b8cb503e20b2c193876b103507f61878009195e13dc27682b7057a0c5465a8cc50a821cac65c830f001232bc2a08cc10e2a04ec0fcc48710b232f40568fce83e3327412f8cba835b32dc65a8021196612d425b8cb105e2071c1668a2c805712cc255840a8043002465781f9001232bc27c84ed041200848ed814c804307c463b8009195e0824647802b037a07a40fe8201196232dc65f804f0b26008465e83f100de1dec41681ad059a0aec65a4021809e00246578c8f0056121c3c883e7057601bc0108cb4841333140048caf09f213b41048cb703fa0a1c65f91dd02990a1e6478009195e082465b81fd1f3232f424881f118ee121c25984ab0b560fc42048ac2841307c425b84ab05ea04820f8c009195e13e427681f1191e082465b8009195e07fc24384b509562dfc8ea8f990a8a161c65f8cbd198a1bd424886d314ea073c7ae8cb08413002465781ff057a3314647820916fe3e642c182b7197a330465c8cb50e2a2162104c009195e07e627c84ed03e3090c0a640518b2601420c7c0411cd5056e2b481c50b2616d2048c0db190100260488009196e13e427681130291024663b809101b23202048cc7701220e0c65987b91962070c0ad802d03221eac3bc87a90ffe002465b820b09ee13d42458489090e12cc14c86710cd6330466184550bf615bc49a8a8718aa170c65e84210799056e1c1815b1965024663b8cbf07e632fc63b802d03ba06443d588130ad20e0c65980910012) (ReplayFast.packedGroup 6 0x3c2c7c289fd003613ec27f850f1ed6453438b40bb934e27c406580bb1be11bbe1428f0b0036091c34dcdf10b4303546cd45159e363b62262c5ef01323fdc11a44238846131426d85148a170d7c38944c582de108c262852309c244e450b86c10dfe338c39487270dde1a6c8958beb06ee485425f83310b423d82262c16f0e323a1424fc49f1c822fc45dd850b1655127e6048bd50a162d12211c16f0846487c38c4423a43e131402a8423180e2f4c63892451685108e21187311e6e127c6398bd5050a0d5c4b0449f89c2127a398c5ff17ae04b45048b468847302c5d1842318111c664fc847b13d118b631687191e6d108e670850f0bfe45a479b886f22b61b04899858108463cca391cf291d6e2f0c0ec8f1b1a9d1c864fc85ff13d11c6638c813a8e3b3eb4015471995be17fc56646b78d6e26fa38bc9fd02f2406205cc0b701724b5a154c2a91f250b4e0d282d28e270ddc797470d84f2289a384c35711311c1e2ca8b6084c300e413046f9a4024a6a244c56309111bde007874e8d9f195436741b9896e06e2378c1d10fb90f6601683d888e710b423942af8e1a0aba373c02f12690b6e3a882da87af01841eb4641802e238231ec6410c7a1914002855e8117028404546d9863a1bc2369c13511d91b3e1358fe088a3163c22846cba54e2d2a363cd59133a035c3e2453f850a14fa35bc35913590e2e13f82fd07151a6678680d31be50f8636783e0827f0eb41d7813e861b0c347c34689850a09e459e46738c8a47c2331c6c506121bd231ac6f31686069453c462b96562df40d28a648c47067415f460f84de3b02304c2f10c0f12fc2d287e08b4f15ec2eb42279fa20404153813d05e2009c7ae82270b4e2b241a245f9834a220a2eec6451ed912763118ec884eb0d6413a849c86ff3cbc1bf8f288b8f09e454944c9851613221f4c6cd0e160dc41f445c5841607d487f45b79c0639f42488e828b671c243e145ab90e6183c82845a99c4a39540e88d14812f0cfc76280968aff044c7424555866247dc89d401d875e00722a8d035234113662a884d88a7f09e44d4416589f20592275c9cf06a626fa26cc5550c95133e1ae8b428993185c2e2867e894b0be4252449f8d821bbc899445d8b321bda1f8c3951e510ea61aa8af886d71cdc7404365a02a4a7a190c359034a0bdc5bc87eb0fe21f447eb90130a5505a62be85870de904fe22e8004822b05a461f811513ce0ea45f78321177240a462180e5022a279c1d48bef06422ee409f811513ce0c845dc8a0316520d945bd4321822a279c1d48bef127a24ec19283f118861d442708321241e0b6c580836b159605d445f85ab07450fc608a89e707522fbc1f88c4502d230fc956881d019a44b41858b7a87e3136408a89e707522fbc3a586ff02d230fc49e893b117e148c0ba9255093d05be0ba8e84822b05bc5f78b1d177224f449d83f1188204541a4929b18890fc60b484ea82df05a461f8b4d0eaa13220b4c4cf0eae2fbc1f889e702de31140b4857e899f14fc2678bef07e2279c0b78c450ac215fe5dc8349022915867af84bd222514fe1f8817113cd133e1f8883d13cd0fc690f83f10eae2fba0b7c749243d045608a8495187d0456594853f17720d5413c83870fda1fc48198fd7022a31142418c4116222b2a08ac1150a12416c95684830d1a310c2678c4082d30dcc385812f0a2e05c422b816f02d212dc2f8453f87522c744f3450b825a28221d4c3a918820fc4275c483187d13668728c4287530fc461f84d918860ea40298c4487530ea45bd86cd07e230fc43d846d1871136649d893d22750fc61d4901116f50ea624a8c3f0752310c1f884c9890631021f8c0f902b2298c17b928716510ea69538b28873f353c75b81dd1e690e6e2798344872f0154570436d895a12bc2d4431589de13cc04d42d9875a0ebc22a8004859b46640d0428d8a161ada10ecc2b1cb9025e04b816484371b1417941778a8a3fc209fc369027e385c0bb8315073607fc08d413f86d239ec1b4813f1d1615bc0bb81bd043905de1b4813f1d163da481481771c2e0b6472882cd043639ec1cd87570eaa0bd41468e890cba2a0453c8a7f0e2a4ab42658821100e1b6435e87690de50a361b481771c2e0b6472882cd04361d5473d813f1d160de4192828d0af615e47438e8f02fe1c547f342cd837e075c0ea82cc85b30da40bb8e1704360e5c73682d9069b03ac08b42d983b607040ec82cd9d1238b47928d1c82ef0da409f8e8b06f20c940bb8e7b059a08dc1218e431ee235cc0418e8f044a1c547d742cd82ee086c3aa829482ef0da41cd83691cf604fc7458379064a05dc15e8e8e82ef1c541a687e50f9a0adc7028b991cc504fe1b4813f02ee385c11f82491ead05de09f821b0eaa0da40bb8e890aee14fc1cd8315051b40a41b485d51f861b2c8a7417786d204fc73d8177072e39440eb8569043b0de4192857e82ef14fc1cd413f86d2328c7b4870b1d221d543168421043a385c0bb85ef232e04fc314905f1ae610d42b08e8900663a1c7e983ed22bd05de1b4821d1c2e3da474887550c5a1084721828d0bd218ac0bb86291d12160474382cd1c5a071428942cd86d23a24385901d1cee0b640de805b11060fc468e428d86d23a443ab90290e164b1c0b78e8d0c12099c1358e2d116236e210ec3691d221d543ab8f692052))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc41887b70f4600ac0018f4c837309047778ce305a23ccc0dc8f390cca231c1fc840107c606f40e9861b1e520ee637183b887c7231c1f382d106763cca0dccce303720f9c1fc84010676074c0df8f291db22a141dcc111097d0cee23c8882837300f40b081bd037e01f402d8ed882c317cc3d0882d0f6e252c7f78ed91be207ec9154075874e091c03a85411202160c0de81e91e6a058479c86551e723b6402191ed015e3bbc71f80890bca37c4226805e80eb3adc03a8f350ad20e7c6a783a7048e338c44a888f0372101c02285810ca6221488583dd0bd6433c31741b987e614a446385dd07c6199c7998f390b1e16d441887f908f2103a03ac3a7048e338c4a98b8d0a463eec0a08e84809b0b8c797400b87fa0074005803d00ea01340ff8243250a02bc7cc8f3b15163ccc1f38e0d09220ee401c8702809b3cdc6718eb7009a06f40dc8f3503b607147948ed90222016c08c83071bdd06e675b81bd0ade0b44799803b084e06e41f38b8883730b447998427007a498c77785e3118e48ac326866b1be2180c8428f38809b3cdc2b7804d1e6a196c0dc83e7084614e433b8f1b1db20cec0ad44238ade108c19dc8310f46064a0dccf351e6e00f49318eef0bc62b04463828b0cee48ac78d842b1be101d61fe800b1e6e00747858075037206f419d8f3503c212be2bf8f288677197c16891d51e6608f42b684271dde178c301883b107e1edc7ce82e51be248ac1f383b7007238320dccf371e16197c01e91ed1dde178c0dc83e706763cd433f856307ea14e40f68ed886773c2c79b82d1040e3ccc29c84270cf6095c51041b9918e19fc292820708fe296a03acf0b00163adc03a81d303ae06fc7948f351db20c1c88d40759e6e3c2c75b800b07fa00740dc83e70cbe12bc79982d10cfe01d423c8ace80eb3cdc75b8f0b03720f9c2578f3305a219fc29c8075075600f412680a10316009c7bb833b0bdb036c6f8433b895e3ccc1688f3519c611e42288e851e72050c76285f1251a0cec7c944af884e220a0dccf371d6e013433f88c6809b0b44799842708fe220a005c3fd1a9e06e402183a70486240479a84af037a07440f291db1f32068476c8f291e763ccc2a28447056e0e940178fbf1dde3c7c7068df1030602140748aa5009a002a257cf3712023cd4121804324c602bc77780890bc637c408b81e908570b2c76c43f584aa164c2da88130f650e9e1d38f0a8373353c00e83fd0372038c78541b983723cda173c58f0c6d06e675b8d4f19c610ac7998045095e06f41cf81c303b23e5c1fd83f51db23ca4916859f03723f64173927a895f01142b78d4f15ea1eac3bc84790906498c377860288573adc2b78d4f005a458437343fd9b361cc479983fd0b0217b4215874f0e2d095e12b82551be23b640f68eb888573adc3988f330bda0b4479a8d9b07fa063c28e80410756007438b85691b3600cc05c842b0f063e547a681db038a3ca476c818900b63ddc089814a885711e404f43fd8e623ccc25783e71b363cdc2f683fd05a210ac79a865b0ac61cfc38b875f8b12266477780830bc6383430180311f491cfe79a8f370cb6366c75b873f1db21d7c129867f159d1d7e67180d51be207cc7df90410202169239fc1c502b646b45b147318e6205bc78547318e7e17b43988f370eaf160c3a7c24516fd1cc639f84af07ce366c21584730ffe210c2b68731150e020c0408f391dde37c411b91028e7f366c38b8d9b095e1cfc79b80b91d6e15d41f384290e611d366f88fdf1fdd1cc601a87308e7f3adc2ba803507ce458423940d181a21ee46f8473583da3bca257cd9b095e1c5e0708f0a8ddf178c77744af8bda1c5c3fe8f330bda366c3778717095e19c479a80b9006a0fb42b3873197fa0eda38bc6ef0bda1c5c6cd47218226051238bc4af003a1c5c33b847f08da19146084717803a083425780d508fe37c47428a5b00ae1ee4089807d007e2f0a377c5ed1b36007425788808173020c04080b91ddd17b61d98d4e8a4b3cdc33f84270a4917762c091248a4b3e5c79944af885610a479b87fd1e65127e6a78eb7073e070c2bb8bab1db1108e1f3820d03e63cd476c865b02b5007690f801c8767037c6cd43a781c6353a0b7c0e11b3502ee0ff8201093d0076211801d02da158205cceab1be10076211852501763c2c0b784af026a007438580b91b7637c492080cb074e19148a68b6712723ccc38b8279076512be4d3827913a505e65958055168902ee139816f1d0a17b400d83e91be202ec05cc0b70c9a2cac02a80b912722d1205dc5ed003a1c2c6dd929b06a204d44f480bb13a612bc2ee838702b245344ef87ed13e605e47b9828c8c5b006c74244af92fe269c67189b9034a3b6483d927b095e112a292c42302de14947858537180e09f4589452582de17b4742801b0a4a37c22f6cf2f0bda40149458a370e2d17b64d389d306b240144dc45258a4a02dc5a1847b16551496742816f0bda27e44e986ef1e6e149439089fc8bdb338c2f6862c8b73057c742450ba59a2fc2211c42302da3a121d9cb2b163e0ecc59d449f91523cd2211c42302de487c24f81590e62142c19891f7219217042dc8f0a8e63249c494913a8e2728fc53d449f9d0a127c389471996fa01545c9471797e2015460447139d0a274c4e489e90a161b344d380bb06aa09e4322887b1e5e) (q (ReplayFast.packedGroup 6 0x4005867100c606040de829483033bbc79c8117041a07d46a78ed91c7e0ce478e8d9b0f5e10e43d1817f1e65018e00080030ce23adc045800b19c617bc755905f1be20604031820d022e2f0c0ca85a083573e5496241959ff20a6c1ca81948303353c00080031d5604ce06c8df08117000c79c800100161084123823b0c3a366c77780b90bca05bc3c187811f2a1edc1118fef1c7e09a46f88f2f0f723cd42b48ea5037a076c1c68f2880bf073c79482b700be3832001cf391e6e177c000800b0842000c79a858f0c9e122441d883f0f6e20447ce808b0266353c0c08ed903563bbc71f8fef073218ec6f880830892015c8d98d9a835726642c385891e763ccc1dd8e0c830300fc0ff8ce3088e016c7778fef1be23efc03e8f3d0202137c2d2413381163ce400584210912210c3c2883f1f3a20cc2078f3302661bc476c41338002002c21081e9088e3e6477782431b36020c014809e81173ce400584210912210c3c2883f1f2a20ec3db882d00023adc1ec8d4f01163bbc7f78df102de366c0998ed9038a252a0b7c0331f3504ce0f980572366423c915408b80161084244883f1f2a3adc0998ed9038a022a099ceb707b2353c00081f3200604947ea8d9a824b08e48c440039e6e3ce4000800b0842000c480857d0402366c0928d4f13323bbc0418f251db20e643de8785013e00c47064125800224046cd8f390016108401481250402177c22382371db2045c7cc81810b2a07347998e0d1e520e942b682bd056e3cec02fcf1f00570eec341854280073cdc79c80010016108475b80031a9e00ac6cd803300be04967778083013e1e043db8fef217a37c43dc8e3e80bf002c0008f391e6e000c6a7802b1b36017c068c0d51be1017e1068057089e423c886807c8057083475b856f084200ac777805f0ade48ac1f383ff1e66028e543803b0ff60eda02fcdf11fde18c4543402b99c608e404685210249000e75b856f1e72000c6cd805f00563b6202fc00103863abc3d0882d1e3a3b541368df10c5a3cba015c0d10001000e2b78f390002000c777802b1db238fc02781c30b2a3f740d5402b805a15bc3dc874c800715bc005842100063b640e18eaf0f561de45434003811a000411c800b03ea045c11691d903b23ca417182e10145000678581b91e6a017c0158003074e002c0b78f0b0cc2108421c85411e6606f40f6856707da3b6409985931dde16d412b882f106220b43fc81ab00020eda0dcc24100bf3adc785805f1e6a075c001800b084206e202fceb71e16002c1d380030056017c777816f1e16080c76c81bf0cca16642108ce308723ccc0bf88830f420f9c790929d1be20f94270928d0d8247ca02fc00300be3c2a101c5991199017e8cb816e80573c2c79c865900060e9c005802b04823cd402f8eef0bca05bc21c85411e6606f40f683ed0ace0fd476c405f9e7200ac120867d0006160c1d3803f030e3c2c32c82d90016338c11f89150342147c36c820315ca3ca402f8b9f0e3e08cc95f8433066d090600183a71e164754124816e8057000c785800b08423adc0158f3503ae06e60708d9b02c310e42898f3280573adc78585ed1e163ce400183a7001610840158ed9037e03846cd8439232e3ccc777888307ce0582015c02b074d031e041871d013d00ae0fd8afc80073c2c0b78f3700563cd42b18f0b0cba000c1d3800b0842031c39a8ed90396164c06d82411be23bbc11e9102818f3cdc79c85df05b200ac7858f350cba0e9c001803f030e002c21085ed0912022402b883b004e20440638ed903961c1c2358450818f015c01f8ce303da01f484784df01f6031c1548dee826708f4803408f9076204431c402b80060e9c00582070056023c2cc84410d4a0efc484408f8056000c1d38207001619ec22086a507fe0efc2ed402b874e000c01591d480073c2c0b78eb71e16000c79a81d71e6e197c2b7800b084204cc76c8593011e036c79c8df103723bbc120c5e304aa464c3d941b9815a440a099ceb71e16000c79a81d71e6e0e9c02d81330372093408b81f701b6017c2118df08373168c2fa9007240e40140dd41339e163cd40eb856f0016108479c8a87107e3e54045caf3006e3832001cf0b02de3cdc785865f00163adc2b7842101163b640df808f1e72036c6f881331dde178c12a8603107620fc3db8f95217a000c57941338056440a047c1bf0ade2a1c12e883b107e20b47ca8ed300022bca045cffb074d01d67b7864a80bf3c2c1bf839d156d00ae056800a803b1c44100830306023e641f386d10d523ccc79d86951c19002e00e83fd001601d4015805f1d6e07fc2a0405f99c600ac1238075007a02bc0458f35011e022409992631dde017c333925f0a4643aa02fc5691be23ce432a844d0bca09ac30f88491066017c0ed84ae80bf163c02f85b51db20f9c0f98a8a811719c42bb808a805701d401582491e1600f40dc402b80ea3c2c01e802b037302bc04485ec805701d475b8f0b007a090477781b91e6a19840eb802b0bd20f8c1f3833b1e660eac1ea8581110a056c76c81890b4610ac411855f0d3e189a0adc1d704aa056a215cce300b610ac2f6415b8ad2164c0ad882f106220b43d181ab00023d32215c1890b463ddc30588230d0a17c2211c5b925190f8e0eb87fd1e660fb419d402b9e6a15a478581d71e7219f446383e71dae) (ReplayFast.packedGroup 6 0x79e1ba90f4809301dc024406d85f61a5c2d8806d10ca1ed40f3426986a60be41c242638d1a1a44851899084bb11fc23c8bde84af03347ba8b0a848307840e38e30846b02dc13e8de084670c1c0808079024108b689686f2842338245cb8ea284071b14080831305e1080614b821083df345472a81dd1c2507a635e86b88373036c0708cea8357037c6b041a98a2e05c422b84b10a6506560ca8d08832f09ac1378d2e832b340c0e28d008327036406f8d668303037c06c8d5e82e70f9c2ec416781423ddc8dd41378a4241f2081c103026d058e2908834826718842d5412588f2293a033c1ef0afa01968ec859f1e46019c03240d1956a1b3a034c4bd00d102ee37f91a4817304442cd408b89e6450a040c431086d01960328bc880ff01fc79883f31a9501fe1f683ef1a9901d6243837a80c70adc345405f80be09dc2e6405f8e1a295a026c57d1f8500be3208863046900ae0838f7c8007050c20f8002805321841784021815a477200ec81104ce18ea005c7b71295001e1f383d08007050c0a085008003000400180070cce17a40108757048a160c6a78629003a3cd400581bd03a2068476c800d1de1002e000800700421d5c6a7800b00520eca00ec599003900a63ab8d4f084210e448085411e663cd40f480bb005e103c76c8801009e1dfa010c0030002001c333800b19c63adc01081bd0e4600a46a78f1b1db2071479a85771e121bec30d8401077100a675b85e90cce01ac0e1839f093e3b642cc87b900e9008675b80070006000400584210042353c0148eef0056366c019816f0f063e547a6817f0ad23ccc79a820d07fe1bea015ceb708723ccc2ba803b048e199c14a820d1e6a49b40314029800e000475591970d35008675b80030002001c005806b00523b640108eef076600b433384210872091c799857507de0edc3fb882d01b237c47428297009a0fc2010c00700023aac8cb802080533adc00180070002002c2d1838f08263ab40db81bb03ea401479a883903023bba010cd9b0eee37c2003c0030002002c2108f3700423cd42b180291b36001c0158d4f0882196c3af402b801600040018f3700423cd401483b2800f008479a800300023adc003839f038a1452003c00b0002000c79b80211e6a00a46cd803308422d8c3d087a9105a1e1404f8007010237c406f8d4f1d0a3c6c00d8ed902263cbc87c82cf1e5100a62b1842100563bbc0c185e300523adc121807f037a476c7cc8f3b1e660e940458d4f1e363b642c9805e811706f47cc8f3303a207942078ed91e521fdc0cb82b70f92383478f8293173101fe0148eb7048600ac777856300fe353c78d81ff1db23e647998291052a19341f68ebb1be21a9c946407f80523adc03f8ed9009e1bc41f988370efa3e24706407f83d23ae4099402980563bbc2f184210052353c78d8ed9038a00ac77785e30ac6196c301883f1f2a064a014c56308420f643d587790cb6180a010cf3700060004005866b0b32008476c807f1b36022c0688303024a000400181bd0afa02e477780830bc61664335830307ce0c04005842119c600a40e68f9b1e521e0c3c086e31f3a1edc2398829044a42f47998df1064a098c7bd8f2f06320c240b1837681a3022c0de800b0002000c0108ed900fe19ac0688251052903460108ed901163adc0e18d4f00160004001807f1b3600cc39181bd0b3219ac21085f702ce37c47b780810bae027c2bd878301a23cca0b3c5f70826015c0498299018a110c1ca911c8117002c000800300423b6403f8d9b0b3219ac0458eb70606037c092cd4f07fe110205cc2370bea0b32045c00b0002000c0108ed900fe366c2cc866b1e6e10845b187a90f0a05bc77785f7065a110406f86a51a9d01fe2cc866b1e6e240475b802b1dde178c03f81bd0e46070c6a780b91be220a43dd80d101163cca068c03b035502e6335805724564a341c6829923660ffc0b3841309e610f203fc9011d6e00ac777856f0b3219ac03f8df11e421e8457a817f1a9e3ccc106808b87fe169a03fc02b1dde240475b866b00fe3ca40458d4f041a4a3408b829902e603aa045ceaf0f4220b4026407f84160a641ca834c809b013c742801b1e5e098c16781a8805717d4092402180061664000866b0016338c0fa907b036e005c0338065179215f4802833f052a02b412840038002002c79c8003009a1d5c6a7802b1e6a01fc76c81d10766163c6a7842108723ccc45486550ace0084207407f8002000c02687571a9e07a42a083b280570004001804d0eae353c1228f390016108448082011b363e6405c80291e6638341d2807f1dde060c2f2808b1db238fc2ca804f01a21ebc78e81cd1e520af415b8f3b1e3e15c401540d183060e943fc876d077603a48498f3a8117013400089011b361ee4068407f809a000c00089011b363aac06840638ad2108421c8f33007623c2026ceb70006002c21080631e6a15a403f8eef009a3b640e2808b1b3605860b7919b1d49022e2108160809b000c0c08d4f1e7217940458001001610840f9811703b63ca40ca8d9b017205bc3c087b71fde088c6f88269009a41020cac05b031200f416c811322810606005842107b21ea43c287ff02de103c0c0407f9d6e018c045807f0005060679984391b3501fe75b8f35001610848cb8fb51b3601fc01983cd013d018e75b808b0006))) (q (q (ReplayFast.packedGroup 6 0x51a012c013002a056401281a1801a3d4c956840f079905660068ab3154604b41b09055079a11e423f8ad120122b1a00ac013001a0c2c55b815904022acc00a812d027643041e681a11ea508060ac830b156e004c00680e500a642d409d83cd212e3d4c09381a1903a03343b9814682b3040436683071e0e0c2c55b8013001a21fc4c589970342209c3f9815905fa045c95b8987131a0ea41a4813b253611f44ca41598d9a068441387f310fe04041838f0706162adc0ac834902764a6c4ca90cb116906860068f5308f211fc1b483cc82b30ea44c34025903a03348408146802b0054006401384020bc40068499079a3d4c40e80cd0d82138418f86dd02d20dac18c822d2276056400980250342488a116c22d15610dae18f86dd06d60032178c00d04021c2c6dd82f106d721fc89d82b482d31aac0b482c685e3003458c836b001a12641e68f53103a03347ba82f086d7003423c8a88840308040088ab684030dac0068499079a3d4c40f903304010dae0068a030aaa1aea1b4c98f201226321b3c58502890cb682591a08633120c00642f188f22a6216dcfcf24c20b1a15ac483132904ae23c8ad0815f147426a8497062e22fc0ba86d5029e0eac08f860d214d003624a800c80870dac742400d808605b4817800d01120512021c12b156e010c55788b91176264c0578a9f056a0d2409d90e525362b8456f92c3022e4adc56242b580862abc0958ab7025a282454740af80862abc096812b156e3d6406687eb06ae02bc09d8349030a0e1c570828505e22b7a057c043155e04b40958ab71eb203343f58357117222ec872929b15c2222456f400da356051400680ae84030c4c2708101093226ec1e682010d1a1aa494b813a84030b1c8ea8662825705d409586a7132504ae18b9145025604ec100875d096904ae45f800d10060c5c02188b911761c44185801115c201545669141013b03fc03882b48087010c1b48175025622fc7d1800d220246fa021c2db15c2010c56682f108f62b7a021cb1d013a010a16dc043163a264c1ea8ab6813b148495980a9013908065708201159a01544748992840322fc29180a9216e45d43a586af21160c5c4018b7f0671010e5018a9e802340a418c875102ea200c27082db07462dfc196400d802202a4021803d008a2b344018497156e0f340068aaf04020bd4183831f153e2b8402a86bd132603d4097816d0785080608d922302da04044c989bb072d003601e8803156e003408b8a03153e0bdc1008b1d132508065018a9f01f20d9a006c0a9159a00f44018043001a454418d816d1406264c02a8ae10026080204ec993156e027445c88bb0e162f8c5478f75254e02dc47a879b15c21e1c89489ba881f430409d43e58a120d2426942af863a0aba1ead2a7151d0f361e6849515b10f3623c848308fe045456d8ac308da424456a43c3a12e04ea1a6c6610699051e0a38a9281ef02b407b43b987723c4c3288f148773196c32a8f16869b196432f8f44866f105422142fb89aa21aa16bce4d03c63462144c6c308b900660ba801881d70ec40568502803300643a590b7062e0e8c1448fab01d6148c93a8245081d08d650e8b4a8413130c50e40198616203c00c41a58262488a09fc3c3214d006600c90290ea20c5c0ba84e1117e0e8c121832c81d70c5c07583a2804702b444b861d0115006640186d5117e05d418b8f8b20de4a3400c921107461cdc09f833702ea0c5c45f88031f1600641d1875520de4a3405683cd004608240d2819923460d3420f41a587ca3cf41d083b9034908266398c6f18922d1411a89fa834b0f5417d8ecb1e0218d42ff862a80330c5c1448243065a488c26f801880470c5c45f83cd02ea200c837928d1f1602b41bc921107460d443aa87370046066405f834d24c9008e79e8023034a2a3457d41a585ae2154104898313fe26ac4f68283034a17fc76643cd84924a52104c535151a2cfa011c3cd043e08240118114841314d401182091345107e93285d3253a2242179c2f3199e181a1bdc37b11a1103e71c8e21038239e21fec1cf1c490fd6283850502290fc621289ea879b120c1e643e58e3226e21f1c47917810f1e0d2827700d90f0e1e183c687a32f541e889c887b311e462643d593fa015462543d180aa2eea1e6c42517790f1e3d88f76877711e42a941efa39a3c9a0eac1ef03aa343c0f18e1a877309dc1418b42876737f40e58e06846b17fc11a43a793fa312c02a8c7287431c4c4bf439f88f227ba011c4830849007e0118017001e007c1ce41d583de075c0ea8d1e873b239c5c3429b8d1a0a6a1bec479177d08264da897904ee0df200cc01904110e5626a87f509c6472a1c8c47f11c90dee37090de856b42cc08d837b0032488c8e98549056a0d021c7c5db09be3d921bfc3a120c90df60d282fb1d950dee08f84df00fa004401f922282cb41040b2927a858306342a681870aba1ad4160434d82ee0b1a19fc547033e185c903410b82162bc219dc5f506f90ce67d1853c866f05d45d0432d9e9e1632157c2af0b7a1bd2169c2fb05a508ce26f8232861b2f7407289ce86071a44136430188da2fb2178c8b9117644ea00ac5c70e11004e009801522750b3e35586e516010b362488e5285531a34136429b8a121542136c50904d90a5e1b88390852b1a7436442918a420c32136c3c72369) (ReplayFast.packedGroup 6 0x32114c23f0019086611b800c842b08ec006419f847200320ccc229001905d6115800c81430284006416583320032091c28b0019043e129800c81ef188400640eb833e0032059c24b001902be312800c815b06340c3831f057d02a601280a913f21c6c05740a9815e043c05486f3180e4a9c5a140a9980e02bc0068055188e189405680a90d1a03ac29192b312ae05145e98c63112e2d0c29b812d2102131c2c880b7140a1e5c1d882fd0fbe3dcc2498a7909ca066420a821901ed02a605786ff001a148c39380b30e8a02a2087d0e518dd03ae2678c06815f31c40578b43180e003439289f90932318c286831f248a0d745e98a0310c61bcc6238f7501f21e5c3cc92871ee61f4c17b8a7903320ccc30a868d053a0a3461685d100f61ac48d18215021e068c25082dc815f00346388c0718de00645a180af01d61bcc95389f9025e225c2d640eb980e280c5e9834906aa4914797837513f102be5a18c0709be02bc7a78a0302da2f4c92289f8815f137c603853716861bcc95389f921ea03f40b69025024605941c686351da102a66378055188d02760088725002241bc38d8019892a1d9a008c0eb1116275400889f90ec240443b2817500320a3c18b8803117e0274829803d0631004e05483f0802303ac4ea874b0a5203ac4ea8803117e00f418b80af02ea0064445830b00223e2c15a809d002503ae13a871b04ea1d144ff849513f2222c29190c113ea3d4c07588270fe642744e589a906aa2e14006898122a201c41d440eb892a27e413a874513fe3d4c40f88271ee61fcc1c3841f135214fc1aa8379170a0e2400686f313020bd408081990d620b1c4f0868d08e2294407589ea870f12544fc82751ea6209c3f9874513fe26a429f843706f30d643a94275892a0de43b3843302da27e45008509135214fc1c389cb026a0eec40f88271ee61fcc24c89f50986003420888630de627ac13a8981066611c437289e1021e1ac21ddc47f1ea627844fa900907750e1e1aa8349070e14243f687f120663f5c8da8f5324a110de50186f288670de43ce8f4f086612544fc8a010a120de43b386f313520c844c08323023601ec23f89e088670de424a87250ecd10c62919236827304e4013442b8d520cca211c2c306f5107e0b689ca801720b400544158332103e18282be83b30764037d1cf00dd04fe2fa82f0800b001409f40ab800a02aa060c00501810e560028394873b00141ce42af800a0aba167c005059d059e002816687e300148a04163800a058a014c005005100ae002802a844f001411343d5800a1272099c00502650cee002833a820f001408343cd800a2f8a1e1c0050c310ebe0028918875b00142e143ab800a4a6a1d4c005227d0e8e0028fd0872f0014505436f800a45721b5c00522750da600290f086cb0014507435f800a406a1a9c00520a10d06002906a867300147d34319800a3dda178c0050abd009e002802685df27cc02a8c6485d70f9c2eb41b185d606c417742d989c21bd2161ccd121ba324215ac3f113fd098e140826308ca11b4623428188de11ec2418c3a84c7316c23c8c3c849f0d64460424d96220032100c70b1b7506ee93b800c8353093400641718e0a36ea0aec0050376005c030802a82b3145c0b890a882af15148e241478fd61fc40668fd70946055a002c36f000904ae056800c800b001490f800505020b6439b81a8819f18740064005800a0ebc01280cf028e056448f847112362094100802502b224bc095892d124a1a440a3891f0ab6152c35a85570c4e1d9c83c892a82b305740ac82d8830b05b40a2415982b2098c2ab812b004a08043b3854b028e189c06781850ab61ad41d582b5049e250c7a184271e950ad626591a1104e1fcc6ed84a508ee241c80288ea84c7033c0a3820112e211dc4a44185819e04ac0a38479128905663228004828f00141d690750aae152c1008159028d033e0678185028f051c0064185840206142a580cf0aae05660ac8628830b06140674251900a0032067c8fd128204ac4b48201019e25ac012855b0a961ad42ab89650c4e1d9c83c424f840204ac161896e845b04bc0b8911e840347fc14041a186a21cf4366835e830b00141d69074828f02b40a3415987560ebc7c8415386920ea20a3c5210c7d04ee127800c8257214414040258032003200ac2510019004e29091410292156c5378340801b0034012813b0a12005455b8013025e05b486d90a721120d441e684c302561a4439285c718c228a2095c00d002605b409790a7079a3d4c40f90332112009409d8509002a2adc82d91ab08f22aa208bc4cb06ca4ab2012c71b002500568378013802a280c08b8013001a009400a814702a604aa0a3c013022e2a8c0128015026a003485383cd1ea620740668146822f009400a81171f162ada08bc00d01ca04d402983c2804b00543858dbb002600344cb89891f162adc012813b0df20ad2012c00d09964ab41318364802b004c0068015004a21f443f898b132e262426581a11042209c40387f302b204ec131818521aa2adc08b80af02ea200c1e691a308a601c44c69141157a263a0acc013004a265c0d088270fe600544c4898b10fe21f494d899504022adc0ba815884030d4c44441598a46051493a874b10060c5c8458757007a0ce2012c013002a05640d0881d019a009454b81479eea)) (q (ReplayFast.packedGroup 6 0x1c6c618832517ca1d6439282ed185d088e082816d205e088c0c243ad814e0eb2257c4950956128c4ef44ab892a05b43ac90f503ce422450c835105da12962528349169e215c5d744a5894a2dbc1818b4e894b0be4252904f175d129617c832c85db2ec45b882ed1849128e236847788ee125460e41438dfe050a23bc4a51846128c5d68477163a276a251c02517c212ac61084cb09464682255c4770e4a276a251c8270fe6054c58d4477804a2f8423b8bad094a308c02984a31841129649883ab0906307a23bc025026a2f8423b8c2101ca014c84b8c22894700944988be10e120dac1428c1e88ef128c60f8b1908ee3042251c93106d5128636087370c8e19241b285e6859b396c1668dfe893f00f401f810e893b04d493e43a986320ea2180c0250a1611e41804431813204ea1c2c0250bc1080e1c286f3040628ec44983aa870b14bc1018a3b070a10c45ae897688630e1451885291f1a015451c438588621bcc1018a3b090243cc51742038406125451a4203804a28b4101897700a6127c51c420384061274515890b043d080e1018025145a0d2458e8a2a840700945168a39255a209c3f9820305ea24841c24203893a28ac4498185027a05b4101902e893b009451683490dfa127451c88090d1a1a448518a32893b009424c8a33098628b4250849d0fa912860128a2d06aa286a24fc89309060dac379449d84f2286a16ac0fb02410b0e18f82d485131b7437f85230e4e44e4270828905850dde012837689232d6407289ae891b3c2c4b18d9a8917105c9414473813a2a8437942c5831a0b1208ec8af0239023e2ef8595011e180a231c20d087b009414c40c388220414061443b81fe017409041d189aa053c1e6419583a207140ca82651a5110be2178e6a835b00f404481ac81a303447f7442d8cbe397220dc54d0ab2189c17244059a623a9a12dc25b08c50b2e0e282ca873b06f40b042d986260b621b3c4cb01f20d6c4268b7886c322bc08d435f86a61d0a1a2c68d05b90cc676e8ebd0f5a3be2037c02d00dd0b960c3818b035101de03b8318800b428c24b800506cd004e00981448587148c2cb85e906bd09de0a28149029e0c6210dc3090435050e291872a8007050c7dd843b000508c61a9873a844f07447074125824a2952112c2250462275c1b08b68844b08c45d34223860e080e044846b023606b602b8026830713e402e8318812b1384362810113760cc415383d5040607b401f805b044d0026004804b890e3f3c27c8242801306b415e84b71ef213e42768009047a0532004c4f909da012c111800880970f9c0d6858704ee0594161803f0576061c2468183061e476c04a8c9119a233246698c8301d200e41d2832b010a08943dd876f00960eb2161c02519ba333466f8237133215b463e8009085a11cc2f187ff1086106c3014277835a0f9c0c3849f05ca00241878095047a09dc6498cdd1912337c01c856d058509de00482bb04ee0cac06d8c8484ef09cc0b2802509ee13e415d8345057a09dc1c08c8684ef28f413b8afe85cb13e42768223891605320d6c4b30956101411181ad19ce0c3c245800919ae08f4674856d192e00e41f38187012a3234161c2e50f763e7421383b6844708dc18741ad861e10f424381ad0586334408a823d084e334a0d6c30f091600240c384f7096613b425581ad19ba009411e81650e5633942b5871504463d8c41d87b705ca322c04a840484470a141418a58835b0c3c0d68187096612ac202809501b632220d6c30f091600240c3823d044606b42488715093e025463f82e50f7e1de4213839c891710f436b4223861e10f40c384f5090e009411e823902ca127c04a849d1ed6088a1d6c0a1004d088e27b84f50916121c25984ed0956100c1d685fb0cd214c4111449f896612ac202449d893a09fc1418c02893b294c1428a72887b13d4276843d047a10fa249d2b9172911f66eb86551ba511ae01e811a88cb032c47d445d816a4b4222bc68d022d1146956904d06f109be0d1826e83fb07f427541ab81b206aa227c03b258910460c48410827f062c09f417182e21be2223c18d0d0e0bc221bc6ff0e8e146a113c307044d059e053816684eb1b1413a439b89e20e6a219d245164510c626d9108885735dc0708e5a884b05bc0dc81ab1a0d107e72b84271ca505be06c816e882b344468a81bf1a1d10460448061004d0fc61d183448373038c0dc413f8b3204fa19fc2a7067d0f561538307057d0eee5d38ba301ca270216cc6c505b109be222826504de391a111c11508f2119462941ab81b6035467a416f81c606aa019c033010605bc3c187811f2a1edc7a6853b04450ee623c847b01510ea60768026873b15b4302434d869a0ee21aed02d14a1051e1ae80b7028e2be21c6cbf3084a3032006c43100190e1e215800c867f1054006402380460032199c59d001902ae055800c803f007c006432f873a003218bc33f0019059e0b3800c817702ec006402f805e0032185c62300190b76199800c858f18540064227844e003215ad1a500190a3e1ea800c826704cc006428b8992003205fc0bf001909d636f800c84a7218c006424ba19a0032124c32f0019091e807800c848b48d40064243912e003211fc611001908f6124800c84770914006419d833a003211cc23d001908de121800c8457091c00640a7814e) (ReplayFast.packedGroup 6 0x3d6c911832f0c823f3a096cb1905fd017e36080a9052e017c95b80ef88fe03d202fc4e1256204140808499015a02a402f847f01ea08cc28c8183004e1904077812d18d62f6c1048c4e825b02a42369245178e2dcc276828881df2d2c3848b08816b1324860809d016a02a2073c0a9013a039c26490c1016b02d41258243049202bc346859101ca0ec41ae8c6881cf027407786f301f20d6c054874501ce04f4385809d09324a1c59e853709863d4c8f0881f00be3dcc16340ef8e8a02a404e831309360a5c0778bcd1ea6101c58440ef89360f941ab812d18d614145a5884b1e91039e23986f3013a039c24c8bcd20aa11e409382431779039e1f2846711ad02d605483d90152132404e838d055243041fa86ff0a46132c072852b028a3e8c0a4881d0ee2049c0668f590ee61bcc18386dd1c0239bc1f983970072039c07783a509be235405a878a8553148c1c680a905ea1b741ec80e505fa0be43798397068e0aa4533847501e9101e8268f4887e7132c295881d250e03348188b0885b7148c16d87210226052427f90c10ee10b6e0208b6700e6148c36e833921820b6a1f7cd1501be35ba1f6c3ed07e634da184cef507de34e2157c40701ea0abc1f683f31a7d0abe20380f51a820fbc78742a786120a5e1b88f5103631b3480292c7054e40ac26485f5061206c493582af052d031e01a8429018d0d861b081448a870c5c0b28759243114fe095844089bf3d3c6da811b028a137c915429f89be03d20fbc1f7053d14f672e86611d35112e7708dd91dfe0344781442d885a3a7a1bbc44b06ee1d02289ce4f1a36078c73f41439a36344c3808d1f1a4a34842f1865d059d00a61bb8513005104e60a184c8820719a402640898ada109c7e486e6802f005c044810280ff101c03f80f48207040c09c43358c9a10f2197c0270336488a0d2c24302ca0692163c31f015a184c0b282c705ba0eb434692b314a20ec4024832f004e0cd4059801b062914ee1a488f28a73094c1218641244613e40ce843b004d14de056853589ce051466c82bf81fe0eb213ac23b08810026189810109c21b1415f8609001209d2299c12b027514c680480f487b70f6c07a42778a3a13548a4827689af135c07a452fa14203d2154c2a9051114967b780f4859f15ac38a8abf0c010b0e360831f05860b3c2f345178d82191c32482af86ca0aba1a1c10507590096012834288e700942394225804a0892092c02502490eee01283ba8033009400c438d804a0e320d0c0250341017e012805e8a2b009444d4513804a4312286c0251189142e01289268a0f00945274503804a2fb227bc02513a113d60128bf489e700945af44eb804a2fca272c02517e1138e012891c89b7009458744d3804a2fea267c025180113260128766896f009460744b5804a302a258c02517ed12be0128b9c895700945d144a5804a2c32251c025143d12760128b1288ef009458a4465804a274a229c02513a9114601289c08867009460643e9804a30221d5c02518050de60128ba486db00945b2430b8c860db2113cd4903ba089a181c51d04ed06463d0819085db101c07a42c5815a15340c3855d0d6a0b12154c6dd0a320c64119849d06150a26082814d075a0c1c28c42879d360fb4749407b80f603d212ec41304a3452c07a417182ca085a0b5c27906f103d607a825102e2097424a827102d60a1c4e189e309960bb44f283490512277415490a285db093407a4289892a05ac07a827104a20a1c4f184cb02e2270c12e834906050a1e07a871b050e43d41a881e702da1d6412e849502d609c40b891ab0512132c252428988f23062143c16d092a05ac8d58479183503d6128817105da09745d989e1051230cc14386f30d7a0be43ac8c2701ea1c6c61a428985da094439289e0850f094417681e713c1094612882ed02e22ecc12e8495050e30d41ab816b025a1424425815316410a1e24a82ed04a205440b8828718660a241c2428784a20bb40b5825d01ca148c0b88bb3025a0d5c49b90c1072e309c3c48a5e84a30974143849502d6093413883ab0996014c2368477164a28741288c1a8757093412e8287086630da143c25d092a05ac0b888ff06d62ed402983ab176d05c624a8b1d05da05ac0b889e1163216b20b8c25d02d62c7409a8171050e278c5918b19229a306461484611ea611dc40e8a5d019a3dd45ba439782924544229839685db1254176439780e20c62144c3130e8a0a221c8c3490001052e0a5822b1cb90bb6241816a84bb009424a816b11c6009424a816b05da094412e42ed804a12541c8816a8533059490c428782d61c2c33984a284e302b41b54171963a1b440b8827102d6279425781a31366268413dc27908a109c60b5815100a605c41388b7706e229741f48465164909c602992a71649068e012900514ba1d9a0b5c16b1762068c58e89de83472c7c0128be502d62ec40d18c2f254e280c5b841a392660dac0b58bb104a616b20b5c1a3186205ac8728c2e82d7068c618852302d6277c02a8c15043704ac05791430485068e0128be5069205ac4ef812d14122c7a0b5c02517ca1c6c618816b095630ba0b5c02517ca0bb40b580b112660dd4084871b18621264184821b184a0e5c0d1850d01520a1458f802506ea1bf41a4835504f63c143f587ed053217143e090331e5a0a1c13842ed804a)))) (q (q (q (ReplayFast.packedGroup 6 0x91c009405f80be00240388bd1049a004a038c009209e120c1ac8011049a2c2a02fc00900be2434127904e80bf002402484830022017c4e3805306d62f3a02fc00909863d4c8ca882104e2201c0f489cc809305b487a8351209e11e48d58114801301245aa8009148a12ac02f8bd505f21af458392a713920c6c38d921d204a1d645eb8521053e2f2c2668bba80bf1c940248b55160e12645e58009148a0c7448789c91eea1e5c0b28f7309c2017c91182dd00ee2eea024c009148a0124080827122620044240807a8093079c1e880750a4204140048a45060a243c32080710156009c0a6819b009213f41e580af079101c60389135021501d60048a45060a1b3403a81af1eaa015c806801b048901d629086f70189002600487eb0f8201d44e4902f21ea079c058835116aa2c1c22c863301522f5489c809c815301d44e481e716aa1d645e580090fde201c156871b17ad01d600487ef100e12ac0a8807517aa0f4417e9293094e443c346824b21462f5c35c8bca80eb12ac0a880090fd6033413f81bd121e1b04270827100222c1c897843d1eea02dc2378b5509022f14080831307b60bcc8fa807519062f2c0b480ba801312ac05489c9225e12ac05489c904fe06f44878b79170a0e245aa8bd505ea1b1408084e104e212644dd816917962c1c21e8009016e0bcc17480bb1bca371c64181cf06f6377a05dc009055609c421e810113761264270928d0196015c199916d06de03140ce82bb0a2a19047e2842305b102a638d809d960e079c5aa8759179643d41a880fd205e05b44878bd709ce05145ea82ad078e217414f87d106c60b4c14e83c2812f048c008407785aa1a34146807a80bf0c8c2708613034a090c03b92bc808714740a640138906004624a80a90022004c8178185115e0d8c015c47f053d004e008816d002204bc84b802b03160044077837302a2027407e902f0eb2244474280970b663e043e18013226e3a7c2a39267028a2e441088ea30e2a31aa015c01102da0514021801101de0dd4379837306a204bc02f8495015205248d584ed09e2147405080a7017600ac139843d01823d4c41387f307121c9417c8b4918ea054c5ec40c184e6004409781490a3a03bc1b9835100be12540548c6b179a256c3ea810709822a72015c011025e052428e91ab00861254054841b035200ac08380c11f9e03b415d813308f20b3408a4133802204bc0a4851d01de0dcc02f84a912461a241a485b68177029c00880ef06ea0dcc097805f092a02a42fe83b5045608f42178133017612a44918689098614ea05dc01101de0dd437984950152384c7298e2508f211fc2fc80ba8087148c021801101de04bc24a80a90292057c23f80f787b6116a021c6ff0a46004407786330e6e192432387290e4e03dc223816d0dfe148c394801101de0dcc097805f0296010c7248e690656248a05dc495017504b60d084be81df43d400840bb87722cb202fc01102b2017c0088095825e090a02fc4eb08f202a2008c01101761254054805f096e025421992ad103a03341448495015202ec02f84b7012a10cc956881d019a0044264900504120de204ac49500be004423b8095103a03348408f75044e0de204ac4950152017c23f84791ea613ac29883aa80bf04b402f80bb012a2f6c24a80a900222d2c0779080825b004402f80bb012a2f6c24a80a918ea03942658249046a313a04ac05f092a004405d8095099231d480286cb0de5025624a822700be125400880bb01f22d2c096928680bf1254054801100be1c2c1008095200a1bcc07c846d06ee0b0c51b9137250e0a9c59a4377892a0044054805f00a62c641ec4227844e1bca02fc011092a02a4029805f248a0f945a482c3892a004405d812c80bf125404a8011015211b402980bb12262f645e386c1063e0b0c153805f06ed0f2619c819b079248620d2c25303490a9e18f84a0800705040014227a02e0a9a0f6c1ed0ae501ae035822687bf04c491840178e1e1072007c00f002d0e4e290848a815f02bc1c9407d87ce01f21e9c3e707a50f3e1f383ce87bb0f9c2ed40f5881603d21e2c40301e90ef61de80f487830f0407a43b187f603d21d2c3f701e90e5e2e780f4871b172c07a43578b7e03d21a3c5bb01e90cbe1e280f485ff172407a42c787f203d215ac40101e90aa61ff80f480e701cc07a407980f203d214bc4d101e9098e1ef80f483b30f7407a41a189ba03d20aec03703b104ce0c4815c81df033440e849921dd004609980ef002202ec500850908a6068437989a904f60c844ff88f7130106860d080110001068605d8a0108a60d2450189ca817702ec37f8495012a0ad4872838c817702ec3a48094817745cc34686a10d5e1aa405d8133892a02a205dc6ff0a3602ec0d0896d189a148c099836f08c2317a0d0c3f5099614ac4108827100e1fcc94f86f3200a3e140d08b8504c60dbc0c68187081e2292131c52904c504ce09985968467193426440e789663caa05ac5d101e9025605a80e7013a02a424c83ab1ea62074066823306f20254144c6f31eea11da119c49907563d4c40e80cd0413420423b40e7813a039c05a8745025b0bd4054849900be1bcc17b812d1eea033440e847f1ea611e407a8a73022a2c64104412d8de6126423f80f5025a08245398467148d082628c8499015a1ac42e884bb01f6) (ReplayFast.packedGroup 6 0x1d411c8f5d0d8d024602880c5011a02440a2823903ee01d2048c051018a00c404681bd0a26024409d86c7012641047df92b50a9e410c3e1409184720af40a181e31d2a3a6473280d11c8901460468031018a024415e80a5013e06f41d980510396389c719865d01a202b471140d18656178c16740519d2a38c473281450472391412a832b00a20882048c2bd014a027c0de8541076608a406881cb1aea3914732808304aa0cac04840d19c4e388c34180e906560a943e487e304fe0d2a062c2b70119029671b81cb1d31027e71581cb1cfd00c60468e55014a16a471281c51c260af472d81bd015a38ec06285411ade0adc0418dff1c9646a4074803117321f3c3c28775013e03c4210848f031e0b32062c1bd038a384c0568e3b057a396c2b28e4f1cae178c38a82b71c9646a434182cf069e16bc34940a5811a06f404d80a505c601d405681d500b63bc404280bba32e0512056c72d0289029604d8e4f011a06f479e907b208207543638e590a821cb415e8e5702fa46a472d85df059d026e04681bd05c20adc79e81d4811b02940468e551c9a079404d8d14811b023429340a5814a090473881cb1c51029672a83fd1c99026e293809b011b023411e81448137149c01f81bd00b601f414f8c9f1e7a04040f6408d8a4e06f404d81e105ae00fc0e58e2900b6328403e829f011a06f404d81e1039638a47ae82d6813739c40ef81c71a3e38c404ac05b036e168c042408d8b4a040479e4087831208f4363805b007e0fc41d184fb013604f40134085869a021a030d04100c200240428db7065636ba042c061001246a404280d70e010216004911b010a402c73f408583ae446c83d8009010a023419580d11d0102367088e470a82195c043c6790021021604280d31ad90216004832b01a635c203ac2a1067a0022030c0871c7a392c00482a100c236cc0428f5d00e9021604285a30b3e399c0528e6480c339840308eb91f7e399c2cf81b304b239941718e5f070207842514087810e07ac3e140878312021c02d8145007a02341ef8026810f36cc725807581ae345a038c4ef20b90176067867880830f6c839402b878a0b6c07a400d89ae3ee2004c00d092a0022009c67508790036294804100e20034009872500ba021a009c071001a1c94038807500e20034056834308f2010400680130a5201744e24013815a058a006c02b001a004c111810508fe01cc03c80270c8211e4073402b801a00ac7a74013860e1b72006c5290082004c04a85230e36124400688df028a052401e812b0262009c5a8847500e50256294804100262d645ad805308f20252038c5290082004c03880c516b203ac5ad8053255a02544d7881f0eb23dcc5a98511017503ae294804100260314126821e81cf2efc07289c4818b00ac9584071818a14a40388040812b26bc04a8b50818b138429487252562021a060c0fb057d01060208479049212ba020c0c108a214a41dd8479008212ba060c09508f212ba05dc29f06c502c626a92b0815f033c008408788a2004c4d7407784c612fa02ec009008201c402e901f00ed01c6004804109c2004c95888b280bb0024020810d00ee0174004831f015a13840a886c5020a05a4038916d061e0a5425f843b010e01e40ec8339004e0bc40ba80cb0629021e23f800880e301d41d6405d8012010418f80ad09c201c401e80a100ee1b1408281ad004e016c02e9281054e039a03bc01311660022038c0090082004c18788b309c21b1400484bf08fe0f6a020c0ad09c204ac01c8243049245b408086c525620a5427c808703060f84020828f0881004e00982c900e21c9403b8385139d01de038872505920e14004807109322f447a98257103901c6004807109aa28543ac891717ba0c344e7836704ee292a038c00900e20d6c03b80af179e4154093824306f902be1ad8009059203941b39097028a092409386d320aa290a03bc07100122f445ee825f1ea60d9c4108a4b100e2e3c16e4071801201c45e889cf17ba097c7a990f51042209c1a888070fe62de494f83451495017e126801080271c4400482c9002614840958243243a049c01c805f09aa419c03b868d05ea0c6c08b80af07d609fc524405f8012017c1ad868f20aa2f3a02fc711139a2bb40574039848604c40958521093202b4270831f0a72488c25e86bf0d86067407589bb051e0ce429f83d300e5004e009800900be1c5405884990e4a02ec4828903022a27147a9884706ba0d6c40e803920aa0334094845d141902ee2ff80b784e20042058c0090026017c38a811706f9017e004805f01622efc347827b022e27143488759160902c602f80090a1212643928115138a130c7a9835b01f2213440f8b7920aa40cc52084e910da0b7202fc4790011004e004801300be11fc14b843709323e848fc868d077a0df4004811707c502be4e68117139d02a626a90a3057602a4181810d02cd02a628e84d5029e125c039809d8256001a03bc0090dba135428e82c9029a04c491191c9067203fc5ab807588fe01ca02fc075124201d402f82f705f20bd403b8009179e292426185050e3628a424182730a86004203bc72500eb002402f807505ee290c17c8bcf070e2f444e38147160901d6004848300220bd436e807106d6002426182f705f20b244e6822517ba292482a82dd09d20a6a038c5230012)) (q (ReplayFast.packedGroup 6 0x342421e8215047607d40de804d1a02340c019c267006501ae67d80d51a1901463288d0a809b33cc06a8d04807f184c89880fb075900ee24082ec8063076407a401d846e048c01286750cda0074532803b1c3e3a5c65381db038a077473a8e35010e348a00ec0250cda19d40918237033e0284236803f009a0074530845508b613bc90e928c803b02840cf82370246009433a866d007e00740188e1f1d2e329c04381c51c690136050819f046e048c01286750cda00fc23684ad097612e425983db0c0e2c9c53088af003a09bc71a403f88da0a7c07a84bb097212cc13183db0c0e2c9c53080c900d635240ca8d108077009433a80a7014224fc01d829f00a20da201dc12314ca24fc012866d0cea08dc0cf80a7014200c401f804d07b600ec02b845a809b2cac61d88af089a111201fc11100b63cf417083a8803b009423686750246193411b819f045600c401f8c991c3a384470d80870bbe163c2448e0f003a20ea01fc2370246009433a8031045600fc74a8ca5038a021c7194031834e016c018403f8c9a15bc2ef8603107e3e5441d8811004a19d401f88191c0d00fe23682e68077029c18c808c80631b7414f80930759009675980251cba00c407180db01c2349c6df8d79007a04ac01d8e9b0a7a00fc0089197047a0a2c33e8e491c4201d40ad80c31c7100ee72e80e31a4e0084103820f05a238845758e9302fe15d401d87a90ffe01341db83970771013623a847f09c9009604881451d663a7c012801102463a1411b812b014e067c7108e490bc601bc693802d01b202240268dbf1d263a8c9308e090a3a05240f88131025e1ab423c841114220e82037c0a7004a0044091806f1b7e4a3402b88af025e01f4046c14909de0102037ce9f033e39242f182371c4215bc0958025002201bc75086771fde0b443df8e930ef21d8c046406f8cd63c6c74d82cb1c7100963268481012205ec74f865b1d36009411b8e210ade118c01282371c42349c06c8dbf0f7238e4508804f00dd00966bc80df004a349a048c22b028902362b78427014501d6003828680c315840044059a4de0022028c26301e901362b78715216203ca01fc53d0cfe004201bc397002100c601b8021028a04ac018827908ea288201bc021028a04ac006812504f2170423c8a20806311d428340218042038c0108075006200dc01f8009056e0e6c7d1403f806e00c40108075056e46a2018c02100c200c40e481df1c5100c601080611c4a07347264021809a00c401b803f035215f40108011037a01447e1865f00b21b9472e404d809a00fc0308e331cae071c73940598062025401081bd006e00fc0d4857d002201442cc82eb05523f0c368865f1c9e396c72987150d2a37fa026c037007e06a40108011006206f402686eb020601461178e590cbe3a72026c037007e06a40108011006206f4028804d02f5014601f80310dda02440188037007e06a404a81bd1956023201fc02100220a0c0de803f0a82026c04a80310aee008464f8e4d00a20ad472e86eb01721752028c0210902004201fc0310aee02540108037037a02cc01f8051193e027c1ee82eb00fa138402c859a813f00dc71d8d6f010601847128031037615dc0de82a91ca610a404f83991cb2186c2cc85e90da20d94178842b0d0209846ff409f806a00dc71d80831f1d025668a805180a200860de803700c219340108d13013e346c68a8d11015a071c2a08d191a420af415b8d2501a2345a010c0210129023e1728341115a0d4a010d09f006e00c4337813b00c219a41bf81bd0352193401082d1017609fc7128e591cae394c20f856d011d02ee24e8479094902969638008812b018410e81bd006202542a08665019e0b4401b8e5d1c9235e475080c71d25025632680371d0a392474f8095057a0adc75180d11cd100de0308037013e08e405280ad99da038468a40a5806e018404f8239014a389406e8d6a814b072401b8061013e08e41f7409f882a01d603a81c30392384a03ac0611f9a389201bc06100ea026c01b809f023238a204fc03700ea0464052403780ea00c40de8037013e029437580ad1c2602ec1ee82a91ca600ec2ba844f0f521ffc1db841f0852465c6b740bb8062384c326866f0cd2395c72c85df01761084168841e817707c46ff40ad837a00c404f8075006e029437581bf015a00443378669021e127c70e8e1f0bbe3ee405d82d11c3215b42138a8710762044383844904fe0c0205dc0db1b56015c03e82c7211a22ba056c6590cbe387c30d8e1c814b026c55d8e14813f01d4030821c806f01d4030821d006201d404d80611c521bac71281bd006e19bc30d80110cb238d201bc03100ea026c0308e290dd6383c71281bd1c66197c00886691c6a177c64d81111bfa166c01b890903f2109c717409b80c2026c71281d31c1d026e0e381c11c25025603088c2812703ec08f4091871a1bac2168010811b04442be859b063e05ca03ac1bd0159018601880610062167c0de8fbf081101862cf81bd1eb901461418010806306f4018805103aa01847ed8095017601d2043c03d00b606241d683192462046408882e11bdd01d602881d5006201847ed808d03ee014401880611fb6026c03a4061839606fc70d4051811a03140288091037a08a403a82e307ae021c030409180a2031404681bd012205f42d18fc11d72) (ReplayFast.packedGroup 6 0x29c008808b010604ac00a80990eb5004609580108107240404140a98b321484095805d0112019c20980c9015100c614f809d002600c2042c51f04350046042801080cf19340334047864a011a035c06b002101be326806e803b0074008404180820042027c64d009d000e32680028013145c00440ed801219340d84017802e0022075cb1d001103a6844800881cf0044192854281bb193409c40db8616004206bc1a3001103567d8800881a70f5400440d1867e0022067c32503f90066326801881930804004401f803e0022063c011064a0c5a062c64d0521030e19284c4818318f400840bb8c9a3ffa05cc3250f8502b64a6801081570ebc00840a9881a0022053c2530011028e4738008813f4acc0044099864a026204ec13d0011026e3269000812b280c00440938e1e0022047c70b0011023633a8010811719c40084089826a0022043c2b3001101e6158800880e71484390807300f21b7419c4085819e018a041c02304e902060cc800880cf055c26c8599027e0a8c033844080c7018c220406780460052031c023021d01462cc872f0e7201441a0405d8a4204ac11f8336808742fc00440398072010a02dc3470021011e004834903f900e6022809c806b011409583ce8047008c7e78589008e001c01a80231f9e16240238007052e061c442878d01060ce40608120806b061c03983190152010a014c39b0011008e02381870a4200e4011807302560ce2011c495007214842c48047006a021c0b2818707a6430485283bf010a0aec09581850672015c02d8023099210f4320812b001200a4033404b8046004201cc12b00c601742908589008e00d404381650096061c9588339007203fc131838f01e9018e2908589008e00d40c3806280bb14842c48047006a061c02e806387a6021404182d501560ce202ec089019e021c02e866d011901760488089008e033c2908589006a017411b82190cea110c456841700c501760488165008e033c29080870b12012c0c3805d068e0e34040808b04720f340478ffc8103012c04084310a01024627f82428113033c04380890cf6023629982391d8a1092044c0cf046e022c1214063830e03d401884b904c60bc401382d5057a018a043c0470b1204ac44292b2810b0af48334083808e162401a80ff214a0af4090407786e2002203ac2ed07da0c22035c66d08a9019e2468067064e01aa037c12b0c4d01ae34c8d9c80cf37a477e80d31b3101966bf80df1a5901460c6818b11ce0024149805106520c9c7754051831a062c473800903de0a4a027c0110772120c49f404d9b2a037c6a34035853e13541e9402d863600b2009c079002500ce25d810d01e900b603d8170802701cc013400b81fe01da001c011090211bc23d80f70016000c21e822b033e08dc01a8013005a118c0fa820b006601346fc8dcf1b8a37b4027856f02ba36a2026c6511baa099c6e6403380a23432009c01108de11ec24080f70016000c01a8237033e08ac21e80d9002600cc02686510caa09ac77b404d9aaa196c6a84033837a07d40cb8d3b1a561eb46994003802211bc24080f7009a002c23d800301b2004c6a286511a86465c01a826b1a69000e008846f090203dc026800b08f600b46f18c830ca200cc6f091970aee3744204803504ce3b040c4859f0682000a026c28504fa136a019c6590ca237848cb8dd100663c946e38267006900ce1548ddd037a081c019402d8016004401686590ca219546ef822b1be900b600580111bee198432d8de3045637e2009c00b0022120407b847b01b600b4009804d1cb2021466a8f15232e3c640328f1100ce1504758888303b6044c22540679e2206f411e88831d610196008847b090611bc2c0843918760b6c29681411f790136008843d046e07cc11581bd033e013432d8330809b3afc76f87ad1df5004e2318011090211bc23d80db009a0aa472c801305523c4411c8eb1110606f47928ecf0382044c781401399aa3b940d480671d9e0994009404d855208ac788823d1d6215d45cd402d81b6002c008848101ee11ec23786510caa00b48cb8065045601ac0fd804c80d7465c0354065a32e03dc21e806500d73b8c135803480cb465c07b8f25009b183c01ac12b164d00b607b807b087a021415480131e4a096a009c53f164d002e008848108de11ec241800b009a004c06d80d5005a194432a80351b3e118c6c8403581ee00d421e8d8f18f615dc0328469092a2cca01ac1bd006a363c15482071b1a220c6bd4035837a07cc10a820d1b06361c2ca8ec6805b035406d80111b2610f40f981ff037a08346c28d7d1b42196c3d68da5042a3622009c0110016013423d80131ace03846f1843d03fe06f41068dc51bee196c2b48df902c2085423e40138022002c02686590ca219540168dfb1bea37841068012805b004432a86590902002c026847b005a10f46ef8c830aee01946e38d610552377401a806b1b8208a46e885e50106099c602406b8aea2e22016c1bd005a377c15482071bba00ce4418dc0805b06f400881f303fe0854106847d1b86358c0198dca8017004406f80d902de064c21e86510caa06f46b28d63042a08ec0fa81811ab63574016800b03210136008806b0ca2195403780d5035633e467b843d042a08ec0fa81bd009a33bc3d68cf080df004432a8651037211ec6838ceb1a16))) (q (q (ReplayFast.packedGroup 6 0x4005800301fa40bc0b68007000a48740c2871b09de12c4238800e8017001c005400f853e010408e400b8002000c07580b70e2200143ac816d092a06140058021018e049418d82988017000424a847908fe0072003c005000605b43ac800b0e2202dc075801b0692012417a8003205e05b490e8185000e046c1b084ef08d612b414f805700fa01ac073400b80020014001875907ea017c0f380b704be14ac41387f3001600b4628400b88f2001600180b7000e05b4005811b053e0c6c3ac921d0a460b141118145000a40bc01a8011046e067c0078013002a02341084015a05e1d64002829f243a148c162800b02da046c111831b028a00d40088237033e004c820822b09de12b42c5801500d602b406d80aa802b000424a807f01d20d24625845f18b9004e8208523092a05dc15c8029002a01fc03a8349065629f4249840480231d640b68145006a4874291811b0636004c0088177055e00562bc81728027001424a85c0802305b408d831b0eb2487429182c50446001424a80e9001e382c1a48a7d18e62e54249806c801f12546328a7116760f1c5c5400ba05e05b40a2921d09de0a7c256800521ea015c08c803d00fa025c575873708aa22ba003c00306c605b40a2803d205e015c812831b00fa22bc90e84ef0081001624a83e9000a001c14f9024800f000424a847509c900160008759092a133c272816d05ea48740028523053e12d426686bd20420db2002c00105ea1d6424a84cf0a16139487a80fd205e05b41b1921d028a015c2778523001e00f425a83a905be0db435e88af099a0102001c003016e00040028011092a001c4f480130002004424a800713d2312404a8033254e00ba003c0010e22004424a800b00aa259c00a800700320e8400b80950065006618d80bf02ca025c16e8213042e05dc0689256802f03e417b9287005d0056005801100274914017400b8002143c0088495110e27ec00a82ef090e125c851851d09aa1acc34680070692416c43c87f304d2011c4dc40078002135435990a30d46147424b808900860114003800b05e2016c05080308017011404e84d5090e153c04980170a0207441ca80270026106400592b1036a032c0344015802a000424a89fb0d22131c0088349252e21dc43a88791016201c3f9828d253e0a7c4dc92b100f60e2c1d04015892a27ec34884c7002202544dc929f10d21fcc0b589a6800b000424a805f016e0e9a001c01908f2000405b805f000600446288947002a132c00283f50a56207441380cd0fe6008c04a802d970605ac59840238002017c36d4019800202dc001801100a611e4016800100a602dc284809517022cbc23f8321003229a2001c0b7000200ec26580230006121c24b90a30a3a135435186b3218200e4023c101060e02c417d8007074a47d201cd0a30d1a0d4400880390146023c02c80c101020d7a01cc04704da033a001c05f0002008c001803b099600441fa852b104e1fcc4108807012a1adc01c804b08f226d2025c16b055a2692001c0010076132c00883f50a56207c819802306aa000c00880bd1349008e01d84cb0022008c0268349065a09b417e868d0d22428c025404d800200ec02690c1073d013600084cb00220fd429588270fe62e1402f89ef00ba2612011c0010076132c0088023009a0fd429588270fe6014202ec4710031014602f8095137e05ac4d6404d8112429c86084790029008e01d8011255a209c3f98b85012a00e48518457004500e60088039022e1a34348804b85ba25f201cc001136a26dc1018abd0031008e044849709aa1acc011803901a60064101403b800211e44f640338002125438c402f800212540bc4011892a00bc05b8010805f00bc23c8001016e13d2017c001005e125436884cb00660fd4295881d019a11e42528f75210213cc02f80d708da140a01bc29f1e9d00ce00080e509960014853850d09c62874044402f800211e427b402da48a2cba00dce850692018200cc097006e00b2008c01108c900560008c5101ca27ba008c00109ca01541f4400380be26b2000c04b090200040958072800304ac001842100220054032800119fa354c07085690cb601346ab8335042a0e7469e40018006005401d80010256038c06f80d9004a01341c18d69042a10d400d8d8b1b3a0ca404f40158022125404282330256000c02e802f028a02cc27083352262120401940118006008c01d400380960044001812b002a018a008c003010a02bc00886eb0031004605785770a42000c0088599025600540dd81550682014410280b3018602a2028c0110bd215dc057812b000600540dd83530b320d0439e815507260a3c04d86e90d160cec15b80b2802302bc2bb8003010a00442ac806f037600561058334802302442bb823f0461000e008808b066a0044240812b002a00440428357016a08cc11680510196019c0014051802a0214008823309ae04ac290841304ba1494874843f0e661cbc1de83c1058205540624015802211bc2418099014e0214000801509a60d2462e40158256022c041805d014e03240088481066a02e400a80b505fe0d5c29080850826097421f8051077a0f041d882c102aa0d4c062c0c50f960c62064c011090211bc2418099014e021429284d30722317204cc52100221204297408b8256022c0598023026d022e02e802e8023) (ReplayFast.packedGroup 3 0x462c06e400d8002000c272837500ee4b0c4f4400b8006120414f807b2579001e0008003090611ec240828116560f6c272804f0d9a1c44003800b001a0d2492289e902120dd47978cdb025a08ca006c3db0d9a023c05280d700ee035400f86490c8e068418880b5010e01e41788f55078a0cbc013400b80060004595800b09c9001e00180010e22120c23d8b2b09ca013c003800b86a20d5407640078006000423d848316560cd404a8003000211ec24184e5050a0d249228f0506ea27a2002c003000211ec2418481001a13940128005213643944f48c4916564a9c01b8b7c800b000c0008481001a08cc02785348007)) (q (ReplayFast.packedGroup 2 0x13945be800918924a9c59540098006000423d8483092a001c5be800502da27a45958003000211ec24184950502439462580f909ca013c240829f248a4a1c17b8a65001201ec01f807104a1001e24a800100061b34241848108f60a041ed800718961bfc8728c49001629940069095090a192414f802b0176) (ReplayFast.packedGroup 0 0x60004002848308f6001c0b6849513d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27446 : (runProg 6 (evenMask 217) (s27446,get4 s27446 0) p27446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h64 h76 h78 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1028,Z5308,Z1028,Z1028⟩,⟨Z1883,Z5774,Z1883,Z1883⟩,⟨(R Z2756 u22 22),(R (R Z7178 u16 16) u74 74),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4200 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,Z5413,Z1219,Z1219⟩,⟨(R u40 (R u8 Z2068 8) 40),Z6118,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨Z2893,(R (R Z7367 u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4520,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R Z1439 u12 12) u26 26),(R Z5534 u87 87),(R (R Z1439 u12 12) u26 26),(R (R Z1439 u12 12) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6733,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u109 Z3137 109),Z7648,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5204,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1636,Z5684,Z1636,Z1636⟩,⟨(R u113 Z2554 113),Z6947,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1064 u22 22),(R Z5332 u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1943,Z5799,Z1943,Z1943⟩,⟨Z2778,(R (R Z7306 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z281 78),Z4295,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1276 u26 26),(R Z5450 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2213 43),(R Z6254 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2979 90),(R (R Z7396 u16 16) u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4564,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u76 Z1458 76),(R Z5555 u87 87),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6775 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3195,Z7705,Z3195,Z3195⟩⟩,⟨⟨Z932,(R Z5226 u87 87),Z932,Z932⟩,⟨(R Z1675 u94 94),Z5711,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2613 113),Z7028,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,Z5365,Z1131,Z1131⟩,⟨(R Z1992 u104 104),Z5824,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u127 Z2818 127),(R (R Z7323 u16 16) u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z341,(R Z4378 u87 87),Z341,Z341⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5473 u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7489,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u78 Z699 78),Z4632,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1515 u94 94),(R Z5575 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2499 49),Z6824,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7829 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨Z991,Z5258,Z991,Z991⟩,⟨Z1770,Z5730,Z1770,Z1770⟩,⟨Z2665,Z7070,Z2665,Z2665⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z5390,Z1158,Z1158⟩,⟨(R u40 Z2051 40),Z5850,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2859 40),(R (R Z7344 u16 16) u94 94),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4472,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1388,(R Z5500 u22 22),Z1388,Z1388⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6597 u64 64) u94 94),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3083,Z7568,Z3083,Z3083⟩⟩,⟨⟨Z764,Z4684,Z764,Z764⟩,⟨Z1584,Z5665,Z1584,Z1584⟩,⟨Z2522,Z6889,Z2522,Z2522⟩,Z3306⟩,⟨⟨Z1007,Z5281,Z1007,Z1007⟩,⟨(R u107 Z1827 107),Z5754,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2687 49),Z7114,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,(R Z5317 u22 22),Z1032,Z1032⟩,⟨Z1887,Z5780,Z1887,Z1887⟩,⟨Z2762,(R (R (R Z7187 u16 16) u64 64) u74 74),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z4236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,(R (R Z5423 u22 22) u87 87),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6134 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7372 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4526,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1443 90),(R Z5538 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2332 45),Z6743,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7658 u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5210 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5691,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6968,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5338 u87 87),Z1077,Z1077⟩,⟨(R u40 Z1956 40),Z5804,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2782,(R Z7310 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4314 u22 22) u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1283 90),(R Z5456 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2225 43),(R (R Z6289 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2985 90),Z7406,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u45 Z631 45),Z4572,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1468,(R Z5560 u87 87),Z1468,Z1468⟩,⟨Z2435,Z6780,Z2435,Z2435⟩,⟨(R Z3208 u94 94),(R (R Z7740 u64 64) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z957,(R Z5231 u87 87),Z957,Z957⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5715,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2626,(R Z7050 u74 74),Z2626,Z2626⟩,Z3495⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3821,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1140,Z5370,Z1140,Z1140⟩,⟨Z1996,Z5829,Z1996,Z1996⟩,⟨(R u127 Z2830 127),(R (R Z7331 u16 16) u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4388 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1360,(R Z5479 u22 22),Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z6450,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),Z7496,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),Z4644,(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨Z1523,(R Z5581 u87 87),Z1523,Z1523⟩,⟨(R u113 Z2508 113),Z6834,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 Z3293 127),(R Z7845 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z995,Z5263,Z995,Z995⟩,⟨Z1775,Z5735,Z1775,Z1775⟩,⟨Z2670,Z7087,Z2670,Z2670⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨Z1163,Z5394,Z1163,Z1163⟩,⟨(R u40 Z2055 40),Z5857,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2871,(R (R Z7352 u16 16) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),Z4482,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z5506 u22 22),Z1397,Z1397⟩,⟨(R u45 Z2311 45),Z6694,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3093,Z7584,Z3093,Z3093⟩⟩,⟨⟨(R Z774 u111 111),Z4700,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u127 Z1602 127),Z5669,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2526 49),(R Z6900 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3317⟩,⟨⟨Z1016,Z5287,Z1016,Z1016⟩,⟨Z1840,Z5758,Z1840,Z1840⟩,⟨(R u113 Z2708 113),(R Z7127 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,(R Z5321 u22 22),Z1036,Z1036⟩,⟨Z1913,Z5789,Z1913,Z1913⟩,⟨Z2770,(R Z7294 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z231 65),(R Z4258 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5427 u22 22) u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2175,(R Z6186 u74 74),Z2175,Z2175⟩,⟨Z2958,(R (R Z7376 u16 16) u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z599 76),Z4536,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1448,(R Z5545 u87 87),Z1448,Z1448⟩,⟨(R u109 Z2356 109),(R Z6765 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z7670,Z3158,Z3158⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5216 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1660,Z5698,Z1660,Z1660⟩,⟨(R u49 Z2578 49),Z6978,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1091 u87 87),Z5355,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1976,Z5809,Z1976,Z1976⟩,⟨Z2786,(R Z7315 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z300,(R Z4326 u22 22),Z300,Z300⟩,⟨Z1292,(R Z5460 u22 22),Z1292,Z1292⟩,⟨(R u107 Z2230 107),Z6350,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2991 90),Z7431,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4594,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1490,(R Z5564 u87 87),Z1490,Z1490⟩,⟨(R (R Z2482 u104 104) u111 111),Z6795,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨(R u127 Z3241 127),(R Z7777 u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z971,Z5248,Z971,Z971⟩,⟨Z1731,Z5720,Z1731,Z1731⟩,⟨Z2648,(R Z7056 u16 16),Z2648,Z2648⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1146 u94 94),Z5375,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2038,Z5835,Z2038,Z2038⟩,⟨(R u40 Z2843 40),(R Z7335 u16 16),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4402 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1371,(R Z5485 u22 22),Z1371,Z1371⟩,⟨(R u107 Z2270 107),Z6466,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3052,(R Z7511 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4660,Z724,Z724⟩,⟨Z1572,Z5655,Z1572,Z1572⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z999,Z5269,Z999,Z999⟩,⟨Z1780,Z5741,Z1780,Z1780⟩,⟨Z2674,Z7095,Z2674,Z2674⟩,Z3572⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3874,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1173,Z5403,Z1173,Z1173⟩,⟨(R u40 Z2060 40),Z5864,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨Z2879,(R Z7357 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4492,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,(R Z5524 u87 87),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6717,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3100,Z7607,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z807 78),Z4716,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u127 Z1611 127),Z5675,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2530 49),(R (R Z6923 u16 16) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3322⟩,⟨⟨Z1020,Z5293,Z1020,Z1020⟩,⟨Z1853,Z5763,Z1853,Z1853⟩,⟨(R u113 Z2718 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z5325 u22 22),Z1042,Z1042⟩,⟨(R u109 Z1930 109),Z5793,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2774,(R Z7300 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),Z4272,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5446 u22 22),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2204 u74 74),(R Z6234 u16 16),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R Z2972 u26 26),(R Z7390 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u76 Z611 76),Z4554,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u90 Z1452 90),(R Z5551 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2360 109),(R Z6769 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3179 u64 64),(R Z7686 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u90 Z920 90),(R Z5220 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1671,Z5703,Z1671,Z1671⟩,⟨(R u113 Z2602 113),(R Z6991 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,Z5360,Z1124,Z1124⟩,⟨Z1988,Z5817,Z1988,Z1988⟩,⟨(R Z2809 u63 63),(R (R Z7319 u16 16) u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4350 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1337 90),(R Z5465 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2238 107),(R Z6414 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3002 43),Z7463,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4624,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,(R Z5570 u87 87),Z1507,Z1507⟩,⟨(R u49 Z2490 49),Z6813,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 Z3252 127),(R (R Z7795 u64 64) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z986,Z5253,Z986,Z986⟩,⟨Z1755,Z5726,Z1755,Z1755⟩,⟨Z2659,(R Z7060 u16 16),Z2659,Z2659⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1152,Z5380,Z1152,Z1152⟩,⟨(R (R Z2046 u104 104) u111 111),Z5841,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨(R u40 Z2850 40),(R Z7340 u16 16),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4408 u87 87),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1384,(R Z5494 u22 22),Z1384,Z1384⟩,⟨(R u107 Z2274 107),(R Z6490 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3075 u64 64),(R (R Z7538 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,Z4676,Z750,Z750⟩,⟨Z1577,Z5660,Z1577,Z1577⟩,⟨(R u113 Z2517 113),(R Z6885 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3301⟩,⟨⟨Z1003,Z5277,Z1003,Z1003⟩,⟨Z1807,Z5747,Z1807,Z1807⟩,⟨Z2678,Z7108,Z2678,Z2678⟩,Z3585⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3879,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u8 Z1209 8),Z5408,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z6050,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨(R Z2889 u104 104),(R (R Z7361 u16 16) u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u43 Z531 43),Z4500,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1420,(R Z5528 u87 87),Z1420,Z1420⟩,⟨(R u109 Z2324 109),Z6727,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3104,Z7624,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z819 78),Z5200,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1625,Z5680,Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3328⟩,⟨⟨Z1024,Z5303,Z1024,Z1024⟩,⟨Z1873,Z5768,Z1873,Z1873⟩,⟨(R u113 Z2726 113),Z7167,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,(R (R Z5313 u22 22) u87 87),Z1029,Z1029⟩,⟨(R Z1884 u104 104),Z5775,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2757 u22 22),(R (R (R Z7179 u16 16) u74 74) u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z4212,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1220 8),(R (R Z5419 u22 22) u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u40 (R u8 Z2069 8) 40),Z6122,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R u49 Z2902 49),(R (R Z7368 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4521,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1440 90),(R Z5535 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2329,Z6734,Z2329,Z2329⟩,⟨(R u109 Z3139 109),Z7649,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5205,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1646 u16 16),Z5685,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2555 113),Z6954,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1065 u22 22),(R Z5334 u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u40 Z1944 40),Z5800,(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨Z2779,(R Z7307 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z282 78),Z4296,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1278 u26 26),(R Z5451 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2214 43),(R Z6262 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2982 90),(R (R Z7397 u16 16) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u76 Z616 76),Z4566,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u76 Z1459 76),(R Z5556 u87 87),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6776 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3205,Z7707,Z3205,Z3205⟩⟩,⟨⟨Z936,(R Z5227 u87 87),Z936,Z936⟩,⟨(R Z1677 u94 94),Z5712,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2614 113),(R Z7030 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5367,Z1133,Z1133⟩,⟨(R Z1993 u104 104),Z5825,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2819,(R Z7324 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z344,(R Z4380 u87 87),Z344,Z344⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z5475 u22 22),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u43 Z2243 43),Z6438,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),(R Z7492 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z712 78),Z4636,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1516 u94 94),(R Z5577 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2505 49),Z6825,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7832 u64 64),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z992,Z5259,Z992,Z992⟩,⟨Z1772,Z5732,Z1772,Z1772⟩,⟨Z2666,Z7077,Z2666,Z2666⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1159,Z5391,Z1159,Z1159⟩,⟨(R u40 Z2052 40),Z5853,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z2862 u64 64),(R Z7345 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4474,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1391,(R Z5501 u22 22),Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3087,Z7573,Z3087,Z3087⟩⟩,⟨⟨Z767,Z4694,Z767,Z767⟩,⟨Z1586,Z5666,Z1586,Z1586⟩,⟨(R u49 Z2523 49),Z6896,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3307⟩,⟨⟨Z1008,Z5282,Z1008,Z1008⟩,⟨(R u107 Z1828 107),Z5755,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z7115,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1033,(R Z5318 u22 22),Z1033,Z1033⟩,⟨(R Z1888 u104 104),Z5781,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2764,(R (R Z7229 u74 74) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z4238,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1240,(R (R Z5424 u22 22) u87 87),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6142,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R Z7373 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),Z4528,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u76 Z1445 76),(R Z5540 u87 87),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2334 45),Z6744,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7659 u64 64) u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5211 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5693,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2574,(R Z6970 u64 64),Z2574,Z2574⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,Z5352,Z1078,Z1078⟩,⟨(R u40 Z1959 40),Z5805,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2783,(R (R Z7311 u16 16) u94 94),Z2783,Z2783⟩⟩,⟨⟨Z292,(R (R Z4316 u22 22) u87 87),Z292,Z292⟩,⟨(R u90 Z1284 90),(R Z5457 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2226 107),(R (R Z6290 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2987 90),(R Z7410 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4576,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1471,(R Z5561 u87 87),Z1471,Z1471⟩,⟨(R (R Z2458 u16 16) u64 64),Z6790,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3209 u94 94),(R Z7765 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z959,(R Z5232 u87 87),Z959,Z959⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5717,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,(R Z7053 u16 16),Z2628,Z2628⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R Z1142 u94 94),Z5371,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u40 Z1997 40),Z5830,(R u40 Z1997 40),(R u40 Z1997 40)⟩,⟨(R Z2836 u87 87),(R Z7332 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4392 u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1361,(R Z5482 u22 22),Z1361,Z1361⟩,⟨(R u43 Z2248 43),Z6454,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7502,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4650,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5582 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2509 113),(R Z6849 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 Z3294 127),(R Z7851 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z996,Z5264,Z996,Z996⟩,⟨Z1776,Z5738,Z1776,Z1776⟩,⟨Z2671,Z7090,Z2671,Z2671⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1164,Z5399,Z1164,Z1164⟩,⟨(R u40 (R u8 Z2056 8) 40),Z5858,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2873,(R (R Z7353 u16 16) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R Z5521 u87 87),Z1407,Z1407⟩,⟨(R u45 Z2312 45),Z6713,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3096,(R Z7587 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R Z776 u111 111),Z4704,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1605 127),Z5670,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2527 49),(R Z6918 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3318⟩,⟨⟨Z1017,Z5288,Z1017,Z1017⟩,⟨(R u40 Z1843 40),Z5759,(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨(R u113 Z2712 113),Z7129,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,(R Z5322 u22 22),Z1037,Z1037⟩,⟨(R u109 Z1918 109),Z5790,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2771,(R Z7295 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),Z4266,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1249 u87 87),(R (R Z5428 u22 22) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2176,(R (R Z6198 u74 74) u94 94),Z2176,Z2176⟩,⟨(R Z2968 u26 26),(R (R Z7382 u16 16) u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u76 Z608 76),Z4538,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1449 76),(R Z5546 u87 87),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2357 109),(R Z6766 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3165,Z7678,Z3165,Z3165⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5217 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1661,Z5699,Z1661,Z1661⟩,⟨(R u49 Z2579 49),Z6979,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,Z5357,Z1093,Z1093⟩,⟨Z1979,Z5811,Z1979,Z1979⟩,⟨Z2787,(R Z7316 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z302 8),(R Z4328 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1293,(R Z5461 u22 22),Z1293,Z1293⟩,⟨(R u107 Z2232 107),Z6402,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2992 90),(R Z7435 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4602,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1492,(R Z5567 u87 87),Z1492,Z1492⟩,⟨(R (R Z2483 u104 104) u111 111),Z6803,(R (R Z2483 u104 104) u111 111),(R (R Z2483 u104 104) u111 111)⟩,⟨(R u127 Z3242 127),(R (R Z7781 u64 64) u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z983 u87 87),Z5249,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1742,Z5721,Z1742,Z1742⟩,⟨Z2650,(R Z7057 u16 16),Z2650,Z2650⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u94 94),Z5376,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨Z2844,(R Z7336 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z356 8),(R Z4404 u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1381,(R Z5486 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2271 107),Z6478,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3067,Z7512,Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4664,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,Z5657,Z1573,Z1573⟩,⟨(R u113 Z2513 113),(R Z6877 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z1000,Z5272,Z1000,Z1000⟩,⟨Z1781,Z5743,Z1781,Z1781⟩,⟨Z2675,Z7102,Z2675,Z2675⟩,Z3575⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3875,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1201,Z5404,Z1201,Z1201⟩,⟨(R u40 Z2061 40),Z5866,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2881,(R Z7358 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4494,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1411,(R Z5525 u87 87),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3101,(R Z7611 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z809 76),(R Z5193 u22 22),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u127 Z1614 127),Z5676,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2531 49),(R Z6924 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3323⟩,⟨⟨Z1021,Z5298,Z1021,Z1021⟩,⟨(R u40 Z1856 40),Z5764,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u113 Z2719 113),(R Z7151 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,(R Z5328 u87 87),Z1056,Z1056⟩,⟨(R u109 Z1931 109),Z5794,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2775,(R Z7302 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z244,Z4288,Z244,Z244⟩,⟨(R Z1253 u72 72),(R Z5447 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2205 u74 74),(R Z6238 u16 16),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨Z2973,(R (R Z7391 u16 16) u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4556,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u90 (R u76 Z1453 76) 90),(R Z5552 u87 87),(R u90 (R u76 Z1453 76) 90),(R u90 (R u76 Z1453 76) 90)⟩,⟨(R u109 Z2361 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),(R Z7697 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R Z5223 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1672 u94 94),Z5708,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2603 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z5361,Z1125,Z1125⟩,⟨Z1989,Z5818,Z1989,Z1989⟩,⟨Z2810,(R Z7320 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z310 8),(R Z4352 u22 22),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1342 90),(R Z5466 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2239 107),Z6418,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3007 43),(R Z7467 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z660 109),Z4626,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R Z5572 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2491 49),Z6815,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R (R Z7796 u64 64) u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R Z988 u87 87),Z5254,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,Z5727,Z1756,Z1756⟩,⟨Z2660,(R Z7061 u16 16),Z2660,Z2660⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z5382,Z1154,Z1154⟩,⟨(R (R Z2047 u104 104) u111 111),Z5843,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u40 Z2852 40),(R Z7341 u16 16),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4412 u87 87),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1385,(R Z5495 u22 22),Z1385,Z1385⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6570 u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3076,Z7547,Z3076,Z3076⟩⟩,⟨⟨Z752,Z4678,Z752,Z752⟩,⟨Z1578,Z5661,Z1578,Z1578⟩,⟨(R u113 Z2518 113),Z6886,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3302⟩,⟨⟨Z1004,Z5278,Z1004,Z1004⟩,⟨(R u107 Z1815 107),Z5748,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2679,Z7110,Z2679,Z2679⟩,Z3586⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3881,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1210,Z5409,Z1210,Z1210⟩,⟨(R u40 (R u8 Z2065 8) 40),Z6054,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R Z2890 u104 104),(R (R Z7362 u16 16) u94 94),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4514,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1422,(R Z5529 u87 87),Z1422,Z1422⟩,⟨(R u109 Z2325 109),Z6728,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z7627,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z822 76),Z5201,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1626,Z5681,Z1626,Z1626⟩,⟨(R u113 Z2551 113),Z6934,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩,⟨⟨Z1025,Z5304,Z1025,Z1025⟩,⟨Z1877,Z5769,Z1877,Z1877⟩,⟨Z2731,(R Z7169 u64 64),Z2731,Z2731⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1030,(R Z5315 u22 22),Z1030,Z1030⟩,⟨(R Z1885 u104 104),Z5777,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R Z2759 u22 22),(R (R Z7180 u16 16) u74 74),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z4228,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1221 8),(R (R Z5420 u22 22) u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6126,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4523,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1441 90),(R Z5536 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2330 45),Z6735,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3141 109),(R Z7652 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5206,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5688,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6956,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1067 u22 22),(R Z5335 u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1949,Z5802,Z1949,Z1949⟩,⟨Z2780,(R Z7308 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z283,Z4298,Z283,Z283⟩,⟨(R Z1279 u26 26),(R Z5452 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2218 43),(R Z6278 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2983,Z7398,Z2983,Z2983⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4568,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1466,(R Z5557 u87 87),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6777 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3206 u94 94),Z7708,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z941,(R Z5229 u87 87),Z941,Z941⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5713,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),Z7031,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z5368,Z1134,Z1134⟩,⟨Z1994,Z5826,Z1994,Z1994⟩,⟨(R u127 Z2821 127),(R Z7327 u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4382 u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z5476 u22 22),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u43 Z2244 43),Z6442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),Z7493,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u94 94),Z4640,(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R u78 (R Z718 u74 74) 78) u94 94)⟩,⟨(R Z1517 u94 94),(R Z5578 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2506 113),Z6826,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 Z3291 127),Z7843,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z993,Z5260,Z993,Z993⟩,⟨Z1773,Z5733,Z1773,Z1773⟩,⟨Z2667,Z7079,Z2667,Z2667⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z5392,Z1160,Z1160⟩,⟨(R u40 (R u8 Z2053 8) 40),Z5854,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2867,(R Z7348 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4476,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1394,(R Z5503 u22 22),Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z6638,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3089,Z7575,Z3089,Z3089⟩⟩,⟨⟨(R Z772 u111 111),Z4696,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1589,Z5667,Z1589,Z1589⟩,⟨(R u49 Z2524 49),Z6897,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3309⟩,⟨⟨Z1009,Z5283,Z1009,Z1009⟩,⟨Z1833,Z5756,Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R Z7117 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,(R Z5319 u22 22),Z1034,Z1034⟩,⟨(R Z1889 u104 104),Z5783,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2768,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),(R Z4254 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R (R Z5425 u22 22) u87 87),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6162,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z7374 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z596 76),Z4530,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1446,(R Z5543 u87 87),Z1446,Z1446⟩,⟨(R u45 Z2335 45),Z6745,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3150 109),(R Z7666 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5213 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1656,Z5694,Z1656,Z1656⟩,⟨Z2575,Z6975,Z2575,Z2575⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1089 u87 87),Z5353,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1962,Z5807,Z1962,Z1962⟩,⟨Z2784,(R Z7312 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z293 78),(R Z4322 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1286 90),(R Z5458 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2228 107),(R (R Z6291 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2988 90),Z7412,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4580,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,(R Z5562 u87 87),Z1477,Z1477⟩,⟨Z2477,(R Z6792 u64 64),Z2477,Z2477⟩,⟨(R Z3210 u94 94),(R Z7771 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z960,(R Z5233 u87 87),Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5718,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2645,(R Z7054 u16 16),Z2645,Z2645⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u94 94),Z5373,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u40 Z2006 40),Z5832,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2840,(R Z7333 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4396 u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1362,(R Z5483 u22 22),Z1362,Z1362⟩,⟨(R u43 Z2250 43),(R Z6458 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7508,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u94 94),Z4652,(R (R u78 (R Z722 u74 74) 78) u94 94),(R (R u78 (R Z722 u74 74) 78) u94 94)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5653,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u113 Z2510 113),(R Z6851 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z997,Z5265,Z997,Z997⟩,⟨Z1778,Z5739,Z1778,Z1778⟩,⟨Z2672,Z7091,Z2672,Z2672⟩,Z3557⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3868,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1166,Z5400,Z1166,Z1166⟩,⟨(R u40 (R u8 Z2058 8) 40),Z5860,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2875,(R Z7354 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R Z455 u74 74),Z4488,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1408,(R Z5522 u87 87),Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z6715 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3098,(R Z7600 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z4710,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨(R u127 Z1608 127),Z5672,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2528 49),(R Z6919 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3319⟩,⟨⟨Z1018,Z5289,Z1018,Z1018⟩,⟨(R u40 Z1849 40),Z5761,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u113 Z2713 113),Z7134,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,(R Z5323 u22 22),Z1039,Z1039⟩,⟨(R u109 Z1924 109),Z5791,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,(R Z7297 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),Z4268,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5429 u22 22) u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2178,(R Z6218 u74 74),Z2178,Z2178⟩,⟨(R Z2970 u26 26),(R Z7388 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u76 Z609 76),Z4540,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u90 Z1450 90),(R Z5547 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2358 109),(R Z6767 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3176,Z7679,Z3176,Z3176⟩⟩,⟨⟨(R Z906 u22 22),(R Z5218 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1668,Z5700,Z1668,Z1668⟩,⟨(R u49 Z2588 49),(R Z6981 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1094 u87 87),Z5358,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1986,Z5812,Z1986,Z1986⟩,⟨Z2797,(R Z7317 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z305 8),(R Z4334 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1306,(R Z5462 u22 22),Z1306,Z1306⟩,⟨(R u107 Z2233 107),Z6406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2993,Z7436,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4604,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,(R Z5568 u87 87),Z1503,Z1503⟩,⟨(R Z2484 u111 111),Z6806,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R u127 Z3244 127),(R (R Z7790 u64 64) u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z984 u87 87),Z5250,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1749,Z5722,Z1749,Z1749⟩,⟨Z2651,(R Z7058 u16 16),Z2651,Z2651⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1149,Z5377,Z1149,Z1149⟩,⟨(R (R Z2043 u104 104) u111 111),Z5839,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u40 Z2846 40),(R Z7338 u16 16),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4405 u87 87),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1382,(R Z5488 u22 22),Z1382,Z1382⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6482,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3073 u64 64),Z7517,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4668,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1574,Z5658,Z1574,Z1574⟩,⟨(R u113 Z2515 113),Z6878,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z1001,Z5273,Z1001,Z1001⟩,⟨Z1782,Z5744,Z1782,Z1782⟩,⟨Z2676,Z7103,Z2676,Z2676⟩,Z3578⟩⟩,⟨⟨⟨Z177,Z3876,Z177,Z177⟩,⟨Z1206,Z5405,Z1206,Z1206⟩,⟨(R u40 (R u8 Z2062 8) 40),Z5869,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨Z2884,(R Z7359 u16 16),Z2884,Z2884⟩⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨Z1413,(R Z5526 u87 87),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3102,Z7613,Z3102,Z3102⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R Z5194 u87 87),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u127 Z1617 127),Z5677,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2532 49),(R Z6927 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3326⟩,⟨⟨Z1022,Z5299,Z1022,Z1022⟩,⟨Z1866,Z5765,Z1866,Z1866⟩,⟨(R u113 Z2720 113),Z7163,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,(R Z5329 u87 87),Z1057,Z1057⟩,⟨(R u109 Z1936 109),Z5797,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2776,(R Z7303 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z247,Z4293,Z247,Z247⟩,⟨Z1254,(R Z5448 u22 22),Z1254,Z1254⟩,⟨(R Z2206 u74 74),(R Z6242 u16 16),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u90 Z2976 90),(R Z7392 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4558,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u90 Z1454 90),(R Z5553 u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6771 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3182 u64 64),(R Z7700 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),(R Z5224 u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1673 u94 94),Z5709,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2604 113),(R Z7015 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,Z5363,Z1127,Z1127⟩,⟨(R Z1990 u104 104),Z5819,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u127 Z2815 127),(R Z7321 u16 16),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z317,(R Z4354 u22 22),Z317,Z317⟩,⟨(R u90 Z1348 90),(R Z5468 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2240 107),Z6422,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),Z7480,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4628,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1513 u94 94),(R Z5573 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2495 49),(R Z6817 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7798,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨Z989,Z5255,Z989,Z989⟩,⟨Z1768,Z5728,Z1768,Z1768⟩,⟨Z2663,(R Z7065 u16 16),Z2663,Z2663⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,Z5385,Z1155,Z1155⟩,⟨(R Z2048 u111 111),Z5845,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2853,(R (R Z7342 u16 16) u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z365 8),(R Z4416 u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1386,(R Z5497 u22 22),Z1386,Z1386⟩,⟨(R u107 Z2276 107),(R Z6574 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3077 u64 64),Z7558,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z755,Z4680,Z755,Z755⟩,⟨Z1580,Z5663,Z1580,Z1580⟩,⟨(R u113 Z2519 113),Z6887,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3303⟩,⟨⟨Z1005,Z5279,Z1005,Z1005⟩,⟨(R u107 Z1818 107),Z5750,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2680,Z7111,Z2680,Z2680⟩,Z3589⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4194 u22 22),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1211 8),Z5410,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 Z2066 40),(R Z6066 u94 94),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R Z2891 u104 104),(R (R Z7363 u16 16) u94 94),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4516,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1431,(R Z5530 u87 87),Z1431,Z1431⟩,⟨(R u109 Z2326 109),(R Z6730 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3115 45),(R Z7642 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z830,Z5202,Z830,Z830⟩,⟨Z1627,Z5682,Z1627,Z1627⟩,⟨(R u113 Z2552 113),Z6943,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨Z1026,Z5305,Z1026,Z1026⟩,⟨Z1878,Z5770,Z1878,Z1878⟩,⟨Z2734,(R (R Z7174 u16 16) u74 74),Z2734,Z2734⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R Z5316 u22 22),Z1031,Z1031⟩,⟨(R Z1886 u104 104),Z5779,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2760 u22 22),(R (R Z7183 u16 16) u74 74),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z4234,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1223 u22 22),(R (R Z5422 u22 22) u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6130,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7370 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4524,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z5537 u87 87),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u45 Z2331 45),Z6736,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7653 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5208 u22 22) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5690,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6966,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5336 u87 87),Z1076,Z1076⟩,⟨(R u40 Z1955 40),Z5803,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2781,(R Z7309 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z290 78),Z4300,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1281 90),(R Z5455 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2224 43),(R Z6282 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2984,Z7400,Z2984,Z2984⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨Z1467,(R Z5559 u87 87),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6778 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3207 u94 94),(R Z7711 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z954,(R Z5230 u87 87),Z954,Z954⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5714,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7033 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1137,Z5369,Z1137,Z1137⟩,⟨(R Z1995 u104 104),Z5828,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u127 Z2827 127),(R Z7329 u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4384 u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R Z5478 u22 22),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u43 Z2245 43),(R Z6446 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7494,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),Z4642,(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1518,(R Z5579 u87 87),Z1518,Z1518⟩,⟨(R u113 Z2507 113),(R Z6828 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u127 Z3292 127),Z7844,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z994,Z5262,Z994,Z994⟩,⟨Z1774,Z5734,Z1774,Z1774⟩,⟨Z2669,Z7083,Z2669,Z2669⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z5393,Z1161,Z1161⟩,⟨(R u40 Z2054 40),Z5855,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2870,(R Z7350 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z408 1),Z4481,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R Z5504 u22 22),Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6646,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3091,Z7583,Z3091,Z3091⟩⟩,⟨⟨(R Z773 u111 111),Z4698,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1599,Z5668,Z1599,Z1599⟩,⟨(R u49 Z2525 49),Z6898,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3316⟩,⟨⟨Z1014,Z5286,Z1014,Z1014⟩,⟨Z1837,Z5757,Z1837,Z1837⟩,⟨(R u49 Z2700 49),Z7120,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R Z5320 u22 22),Z1035,Z1035⟩,⟨Z1890,Z5784,Z1890,Z1890⟩,⟨Z2769,(R Z7293 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),(R Z4256 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1245,(R (R Z5426 u22 22) u87 87),Z1245,Z1245⟩,⟨Z2155,(R Z6182 u74 74),Z2155,Z2155⟩,⟨Z2947,(R Z7375 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u76 Z597 76),Z4534,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1447 76),(R Z5544 u87 87),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2337 45),(R Z6764 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3151 109),Z7668,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z883,(R Z5214 u22 22),Z883,Z883⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R u49 Z2576 49),Z6977,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1090 u87 87),Z5354,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1975,Z5808,Z1975,Z1975⟩,⟨Z2785,(R Z7313 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z296 u72 72),(R Z4324 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1287 90),(R Z5459 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2229 107),Z6298,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2990 90),(R Z7414 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4584,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1489,(R Z5563 u87 87),Z1489,Z1489⟩,⟨Z2480,Z6793,Z2480,Z2480⟩,⟨(R u127 Z3239 127),(R (R Z7775 u64 64) u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z970,Z5247,Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5719,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2646,(R Z7055 u16 16),Z2646,Z2646⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u94 94),Z5374,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2035,Z5833,Z2035,Z2035⟩,⟨Z2841,(R (R Z7334 u16 16) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z352 u87 87),(R Z4400 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1365,(R Z5484 u22 22),Z1365,Z1365⟩,⟨(R u107 Z2269 107),Z6462,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),Z7509,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u94 94),Z4656,(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R u78 (R Z723 u74 74) 78) u94 94)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5654,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2511 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z998,Z5266,Z998,Z998⟩,⟨Z1779,Z5740,Z1779,Z1779⟩,⟨Z2673,Z7092,Z2673,Z2673⟩,Z3560⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3873,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,Z5401,Z1167,Z1167⟩,⟨(R u40 (R u8 Z2059 8) 40),Z5863,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨Z2877,(R Z7355 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4490,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1409,(R Z5523 u87 87),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6716,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3099,(R (R Z7604 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z806 78),Z4712,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1610,Z5674,Z1610,Z1610⟩,⟨(R u49 Z2529 49),(R Z6920 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3321⟩,⟨⟨Z1019,Z5290,Z1019,Z1019⟩,⟨(R u40 Z1850 40),Z5762,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u113 Z2714 113),(R Z7136 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,(R Z5324 u22 22),Z1041,Z1041⟩,⟨(R u109 Z1925 109),Z5792,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,(R Z7299 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z237 65),Z4270,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5443 u22 22),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2203 u74 74),(R Z6226 u74 74),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R Z2971 u26 26),(R Z7389 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u76 Z610 76),Z4546,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R Z5549 u87 87),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6768 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3177,Z7682,Z3177,Z3177⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5219 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1669,Z5702,Z1669,Z1669⟩,⟨(R u49 Z2591 49),Z6984,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1122,Z5359,Z1122,Z1122⟩,⟨Z1987,Z5814,Z1987,Z1987⟩,⟨(R Z2808 u63 63),(R Z7318 u16 16),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4338 u22 22),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1335 90),(R Z5464 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2234 107),Z6410,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R (R Z7460 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4606,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,(R Z5569 u87 87),Z1506,Z1506⟩,⟨(R (R Z2485 u104 104) u111 111),Z6811,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,⟨(R u127 Z3246 127),(R (R Z7793 u64 64) u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z985 u87 87),Z5252,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,Z5723,Z1754,Z1754⟩,⟨Z2652,(R (R Z7059 u16 16) u94 94),Z2652,Z2652⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1151,Z5378,Z1151,Z1151⟩,⟨(R (R Z2044 u104 104) u111 111),Z5840,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z2847,(R Z7339 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z359 8),(R Z4406 u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1383,(R Z5491 u22 22),Z1383,Z1383⟩,⟨(R u107 Z2273 107),Z6486,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3074 u64 64),(R Z7534 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4674,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,Z5659,Z1575,Z1575⟩,⟨(R u113 Z2516 113),(R Z6880 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z1002,Z5274,Z1002,Z1002⟩,⟨Z1784,Z5745,Z1784,Z1784⟩,⟨Z2677,Z7104,Z2677,Z2677⟩,Z3583⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3878,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u8 Z1207 8),Z5406,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 Z2063 40),Z5978,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R Z2887 u104 104),(R Z7360 u16 16),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u43 Z525 43),Z4498,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1418,(R Z5527 u87 87),Z1418,Z1418⟩,⟨(R u109 Z2323 109),Z6726,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3103,Z7623,Z3103,Z3103⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5196,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R Z1619 u87 87),Z5678,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2549 113),(R Z6930 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3327⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1867,Z5766,Z1867,Z1867⟩,⟨(R u113 Z2725 113),Z7164,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1063 u22 22),(R Z5330 u87 87),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1939,Z5798,Z1939,Z1939⟩,⟨Z2777,(R Z7304 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4294,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1275 u26 26),(R Z5449 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2210 43),(R Z6246 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2978,(R (R Z7394 u16 16) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4560,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R Z5554 u87 87),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u109 Z2363 109),(R Z6774 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3189,(R (R Z7704 u64 64) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z927 90),(R Z5225 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1674 u94 94),Z5710,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2605 113),Z7027,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z5364,Z1128,Z1128⟩,⟨(R Z1991 u104 104),Z5823,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2816,(R Z7322 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z320,(R Z4358 u22 22),Z320,Z320⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5469 u22 22),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6430,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3028 107),Z7483,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4630,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1514 u94 94),(R Z5574 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2496 49),Z6822,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7826 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨Z990,Z5256,Z990,Z990⟩,⟨Z1769,Z5729,Z1769,Z1769⟩,⟨Z2664,(R (R Z7067 u16 16) u64 64),Z2664,Z2664⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1156,Z5386,Z1156,Z1156⟩,⟨(R u40 Z2050 40),Z5847,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2856 40),(R Z7343 u16 16),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4470,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1387,(R Z5499 u22 22),Z1387,Z1387⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6586 u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3078 u64 64),Z7561,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z758,Z4682,Z758,Z758⟩,⟨Z1583,Z5664,Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z6888,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3304⟩,⟨⟨Z1006,Z5280,Z1006,Z1006⟩,⟨(R u107 Z1819 107),Z5753,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),Z7113,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3591⟩⟩,⟨⟨⟨Z194,(R Z4196 u22 22),Z194,Z194⟩,⟨(R u8 Z1218 8),Z5412,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z6102 u74 74),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R Z2892 u104 104),(R (R Z7365 u16 16) u94 94),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4518,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5532 u87 87),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u109 Z2327 109),(R Z6732 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7647,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5203,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,Z5683,Z1630,Z1630⟩,⟨(R u113 Z2553 113),(R Z6945 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3359⟩,⟨⟨Z1027,Z5307,Z1027,Z1027⟩,⟨Z1879,Z5771,Z1879,Z1879⟩,⟨Z2748,(R (R Z7176 u16 16) u74 74),Z2748,Z2748⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27446 ok27446)
