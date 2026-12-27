import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s31802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 113254932578332) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967755) (lf 1044951123436044330) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 9003083058147849257002) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681342992) (lf 783713200071098398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134705007206597) (lf 7674584199774221926408) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 8781532987974186729532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600842271574514024582) (lf 95668451147822) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11658900736126696718380) (lf 927837187193028654) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6510321741) (lf 7674584206371291693076) (lf 6510321741) (lf 6510321741)) (lf 2089211)) (node (node (lf 999903581552427150) (lf 79169132609552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 44535120453701) (lf 139646433427520) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 8707709969688055742500) (lf 7449944167) (lf 7449944167)) (lf 3326217))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 139646432886812) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434573) (lf 127558314950704) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 140750105313328) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1400971) (lf 86863767650332) (lf 1400971) (lf 1400971)) (node (lf 33538661834773) (lf 1144001175226941470) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777863) (lf 1044909887320358920) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 1153035866567475262) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358941237384) (lf 116561319460928) (lf 114358941237384) (lf 114358941237384)) (node (lf 12819226783) (lf 112156629106740) (lf 12819226783) (lf 12819226783)) (node (lf 778271) (lf 7674647256766074994708) (lf 778271) (lf 778271)) (lf 139105067180221)) (node (node (lf 1351843) (lf 954842292282884112) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 1135023662652194900) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044900) (lf 6936741474914936373286) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 1135017065582231580) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 1062952873400885308) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735727) (lf 1062977062656868400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112161729888388) (lf 113254932439068) (lf 112161729888388) (lf 112161729888388)) (node (lf 12819341483) (lf 954857684640104492) (lf 12819341483) (lf 12819341483)) (node (lf 8120901717) (lf 1153025967338799112) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 9003074085033454960744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237139) (lf 113262784675918) (lf 1237139) (lf 1237139)) (node (lf 46734412161093) (lf 131948912312374) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1153012775078117412) (lf 1925351) (lf 1925351)) (lf 9445872510601273245884)) (node (node (lf 56628540203047) (lf 86869471903772) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772278987) (lf 950362885400789012) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 9003074048749571244070) (lf 16846266603) (lf 16846266603)) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 1080980466318344220) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080978823360086160) (lf 1099008065611399276) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946257) (lf 1153025970157371442) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113809185431687) (lf 139651063988252) (lf 113809185431687) (lf 113809185431687)) (node (lf 1126004373065187482) (lf 954857685445673004) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1827037) (lf 6936741461720796839950) (lf 1827037) (lf 1827037)) (lf 1693419988264583256)) (node (node (lf 10671579283) (lf 927820693310242832) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 113257751363648) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 936838887815643172) (lf 7315693605) (lf 7315693605)) (lf 141304359002353)) (node (node (lf 15637717129) (lf 95661001654300) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323589) (lf 1062965521542905892) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 1153019372550635562) (lf 62129722466349) (lf 62129722466349)) (lf 3440961)))) (node (node (node (node (lf 155655) (lf 3440975) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 8053489692) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 1098994318964588586) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590605) (lf 936846584397054000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (node (lf 11216124835161333678096) (lf 86867861471262) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834406084) (lf 6936723444023752441864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 8707800054874742849596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361898505) (lf 10939531316) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 1080959575597514798) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 765693303735009300) (lf 8389369941) (lf 8389369941)) (lf 68727329366109)) (node (node (lf 6509813789) (lf 954842291477413904) (lf 6509813789) (lf 6509813789)) (node (lf 44535120437257) (lf 109959216627784) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 9002866882067200196644) (lf 6912794663) (lf 6912794663)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 116553870213148) (lf 1433647) (lf 1433647)) (node (lf 44535523123217) (lf 134155384815664) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438094895) (lf 1071961172301299760) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624500363) (lf 107213926793244) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 918821191845249054) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 7674647250169005228040) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 9003074065242245660740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 13087014976) (lf 12013723795) (lf 12013723795)) (node (lf 139650795946142) (lf 8053850164) (lf 139650795946142) (lf 139650795946142)) (node (lf 6510288977) (lf 7010609506107596963860) (lf 6510288977) (lf 6510288977)) (lf 141304224653533)) (node (node (lf 1351717) (lf 1143993478645809168) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 138546787582048) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 882796790993518630) (lf 15638257865) (lf 15638257865)) (lf 3227943))) (node (node (node (lf 1613957) (lf 3178861) (lf 1613957) (lf 1613957)) (node (lf 61026049777679) (lf 112156629106716) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178595533) (lf 1071972722408276028) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 1099008059235991600) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789811215) (lf 116559171977244) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685041819) (lf 94562295398444) (lf 12685041819) (lf 12685041819)) (node (lf 14564368585) (lf 8707800026287440527368) (lf 14564368585) (lf 14564368585)) (node (lf 138554908754132) (lf 1153052362329145452) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10671546503) (lf 138549404860512) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 954873077803057216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 7010528450110397169700) (lf 1990891) (lf 1990891)) (lf 14093884496544365527102)) (node (node (lf 11745419399) (lf 94561490010140) (lf 11745419399) (lf 11745419399)) (node (lf 59928820162629) (lf 140752454844436) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 801734195516145706) (lf 16040943819) (lf 16040943819)) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 131948912312348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728707) (lf 140753864646772) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 1153035865762168882) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 96217938911371) (lf 107212987432990) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548349) (lf 95661807009838) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 7231970431693979353102) (lf 1810587) (lf 1810587)) (lf 2056315)) (node (node (lf 1269899) (lf 79172890492944) (lf 1269899) (lf 1269899)) (node (lf 4899528711) (lf 1080980466318344256) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 1098968476816900132) (lf 15906709733) (lf 15906709733)) (lf 141304291885296)) (node (node (lf 10994466657705893576714) (lf 918829986595848220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832738501) (lf 1099000915631702052) (lf 14832738501) (lf 14832738501)) (node (lf 110016824881924623630630956) (lf 8707709972986590625834) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 109955995058204) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125297862) (lf 122607492284464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 140749434142768) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490069641) (lf 3506559) (lf 13490069641) (lf 13490069641)) (node (lf 63225610018867) (lf 900806791725056030) (lf 63225610018867) (lf 63225610018867)) (node (lf 729159) (lf 7231889363602151653384) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 8781695117560772362300) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957257) (lf 109964249595968) (lf 5435957257) (lf 5435957257)) (node (lf 35738356146207) (lf 109955995140148) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369885) (lf 846758097833033748) (lf 8389369885) (lf 8389369885)) (lf 14020088513050675216444)) (node (node (lf 4362313745) (lf 1134986279256588304) (lf 4362313745) (lf 4362313745)) (node (lf 99135754527527676485877828) (lf 954876377143345230) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 9002947946860493013028) (lf 15638257831) (lf 15638257831)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 61026184060971) (lf 138546787123228) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750395977) (lf 1004406082942500914) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332299202606) (lf 1062957271447273520) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11611021445) (lf 10939187228) (lf 11611021445) (lf 11611021445)) (node (lf 64324987297813) (lf 927828392710619166) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 7231970428395444469768) (lf 1826967) (lf 1826967)) (node (lf 68727329415221) (lf 8781695128555888640080) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801187861) (lf 13087211584) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575921) (lf 112155286831158) (lf 4362575921) (lf 4362575921)) (node (lf 876647) (lf 9002866873271107174420) (lf 876647) (lf 876647)) (lf 139104664527037)) (node (node (lf 10773348927598900822020) (lf 86865042718748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443769480) (lf 1004417075240370184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145161) (lf 7010609516003201613862) (lf 16175145161) (lf 16175145161)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 1144026463994478620) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 140751649865788) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 140753863868464) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81605370723237347941498886) (lf 6442999836) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819259563) (lf 954857684640202796) (lf 12819259563) (lf 12819259563)) (node (lf 761931) (lf 8707908112678497615880) (lf 761931) (lf 761931)) (lf 8523817079)) (node (node (lf 1777813) (lf 711647907975233552) (lf 1777813) (lf 1777813)) (node (lf 125908377215173) (lf 927853678659469376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 8707628904894762926116) (lf 1990819) (lf 1990819)) (lf 141304358953151)) (node (node (lf 1368229) (lf 918828887084204060) (lf 1368229) (lf 1368229)) (node (lf 12249124504285601153092) (lf 122606552743972) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 936842186350526506) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506487))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62125695688749) (lf 131949449314332) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 7674485120582419595272) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1153055656971763762) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113810124955783) (lf 107212987695134) (lf 113810124955783) (lf 113810124955783)) (node (lf 35738221912093) (lf 918829986595995694) (lf 35738221912093) (lf 35738221912093)) (node (lf 1728715) (lf 1153024868229808142) (lf 1728715) (lf 1728715)) (lf 8523833459)) (node (node (lf 2080563215) (lf 711647912404434960) (lf 2080563215) (lf 2080563215)) (node (lf 13893181639) (lf 131948912312384) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 7674647265562168016932) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 96218878664843) (lf 1080959575597105180) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 116009885630506) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1153025969620500522) (lf 139104396091627) (lf 139104396091627)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 6442893340) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092016033906830) (lf 116011630624816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298226494919463764140) (lf 1044938474622779440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2885804043) (lf 89619861864464) (lf 2885804043) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 86867861569566) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 581655) (lf 846751500763267080) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 9003074060844199149628) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 113260637044800) (lf 9731956873) (lf 9731956873)) (node (lf 69823216672815) (lf 8053588020) (lf 69823216672815) (lf 69823216672815)) (node (lf 138553297895628) (lf 1098959680723877908) (lf 138553297895628) (lf 138553297895628)) (lf 141304224768237)) (node (node (lf 303139) (lf 918813495263854608) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 113257751511118) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1153051257985663012) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994319) (lf 954873077803057180) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395921) (lf 140752455090226) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 1062963868517138480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 94567664795780) (lf 13086752796) (lf 94567664795780) (lf 94567664795780)) (node (lf 34638307581975) (lf 1134993975838244894) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002143725928598) (lf 8781496930589865377800) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306044981) (lf 1153051260938453072) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14295408773) (lf 139651063988288) (lf 14295408773) (lf 14295408773)) (node (lf 1614019) (lf 131948912050230) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 8707908119275567382548) (lf 1925349) (lf 1925349)) (lf 9445872513900345131196)) (node (node (lf 15369281669) (lf 927828389891653660) (lf 15369281669) (lf 15369281669)) (node (lf 5167996939) (lf 1004392886789505044) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 8707709970787567370278) (lf 7315742763) (lf 7315742763)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 113257751363612) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178546321) (lf 1062965523690389572) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762097385646) (lf 8707709977384637136946) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 96216999387275) (lf 13087211548) (lf 96216999387275) (lf 96216999387275)) (node (lf 12013887643) (lf 1135001672419377196) (lf 12013887643) (lf 12013887643)) (node (lf 679963) (lf 1153052355618258952) (lf 679963) (lf 679963)) (lf 17114783975)) (node (node (lf 2080612379) (lf 79168461307920) (lf 2080612379) (lf 2080612379)) (node (lf 125907840311429) (lf 112158239719488) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 801730896981262372) (lf 7852597349) (lf 7852597349)) (lf 9445881521099733975230)) (node (node (lf 1908903) (lf 1080958476085461020) (lf 1908903) (lf 1908903)) (node (lf 130305886871749) (lf 1004406082002976804) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564993069) (lf 1098971775351783466) (lf 59930564993069) (lf 59930564993069)) (lf 3162431))) (node (node (node (lf 1188989885118226436) (lf 3187075) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 35737416605713) (lf 139646433427484) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 8559955857719852957704) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 1153025970828460092) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 107213927219244) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 68723570810925) (lf 1080959575597252654) (lf 68723570810925) (lf 68723570810925)) (node (lf 1663131) (lf 738671705970737172) (lf 1663131) (lf 1663131)) (lf 16980599019)) (node (node (lf 105014031999119) (lf 783705504295010320) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893165191) (lf 131949449314368) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 7010609514903689986084) (lf 16443547813) (lf 16443547813)) (lf 3178761)) (node (node (lf 11745452171) (lf 3624304668) (lf 11745452171) (lf 11745452171)) (node (lf 100948774286038799349235726) (lf 1004406082405629994) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 1153035865225297962) (lf 139104127639725) (lf 139104127639725)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3539277) (lf 90117) (lf 90117)) (node (lf 33538393350187) (lf 116553870114844) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858300559) (lf 1062965521945559082) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 1153052357899960362) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13490004103) (lf 3441021) (lf 13490004103) (lf 13490004103)) (node (lf 11216124835161333678124) (lf 783713200876404766) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510330671253) (lf 8707601867903835865096) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 9002893916859104002108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 107214061436974) (lf 1187857) (lf 1187857)) (node (lf 11658900734476825231388) (lf 954858784957300782) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 8389402717) (lf 8707601874500905631764) (lf 8389402717) (lf 8389402717)) (lf 2056435)) (node (node (lf 8191210140077751713934) (lf 900799095143661584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 1144052852273938496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 9002857874867945439268) (lf 7047274535) (lf 7047274535)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 109955995140124) (lf 15906218149) (lf 15906218149)) (node (lf 44535523155985) (lf 129756532932656) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856700463) (lf 882809985133166640) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1663115) (lf 89620801110044) (lf 1663115) (lf 1663115)) (node (lf 64325524299827) (lf 7600959365160463040542) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023641) (lf 1062924286098276360) (lf 2023641) (lf 2023641)) (node (lf 16846348531) (lf 8707908142365311565886) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 6442975267) (lf 3422724115) (lf 3422724115)) (node (lf 17114325167) (lf 113256140750900) (lf 17114325167) (lf 17114325167)) (node (lf 1827023) (lf 8707664924895688933396) (lf 1827023) (lf 1827023)) (lf 141304224719085)) (node (node (lf 1368227) (lf 1080943082923098128) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 1144030862041153620) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 9002776811174164250662) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 1144024264971190300) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 1062965523153518652) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191861423) (lf 1071984262045827120) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 112161729937540) (lf 113260637044764) (lf 112161729937540) (lf 112161729937540)) (node (lf 12819341467) (lf 94564442865708) (lf 12819341467) (lf 12819341467)) (node (lf 6510288969) (lf 7674728314962298044424) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 1153051262549065832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302679) (lf 116561319559252) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 8053850166) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 765702099828031524) (lf 1990887) (lf 1990887)) (lf 2089087)) (node (node (lf 10846928735012479320070) (lf 1134993975837704220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893197963) (lf 1044951121959649300) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 9003083055948826001446) (lf 15906726091) (lf 15906726091)) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 116556286296092) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1080978823225868432) (lf 1099008066416705644) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856946225) (lf 8707746006181656166450) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938927759) (lf 86865713848350) (lf 96217938927759) (lf 96217938927759)) (node (lf 1126004373065121946) (lf 954857687056285740) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810643) (lf 846754799298150414) (lf 1810643) (lf 1810643)) (lf 13872496543863466164312)) (node (node (lf 10671579275) (lf 954842291477118992) (lf 10671579275) (lf 10671579275)) (node (lf 1630279) (lf 1135020364117164096) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1044925280483147812) (lf 7852564549) (lf 7852564549)) (lf 141304291885296)) (node (node (lf 1908873) (lf 95661135872028) (lf 1908873) (lf 1908873)) (node (lf 14027432133) (lf 1062972118612672548) (lf 14027432133) (lf 14027432133)) (node (lf 68726792429645) (lf 7231970447087142141994) (lf 68726792429645) (lf 68726792429645)) (lf 3506497)))) (node (node (node (node (lf 548871) (lf 3457359) (lf 548871) (lf 548871)) (node (lf 59927477723179) (lf 138546787024924) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 140751649718314) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 1044932977064558640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 11216124835161333661712) (lf 1080950779504132126) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8117540287063797563540) (lf 7674593206973476683784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 8781587031169715273788) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3288473615) (lf 13087014964) (lf 3288473615) (lf 3288473615)) (node (lf 35738356211759) (lf 95665565466670) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820701) (lf 8707628896098669903892) (lf 6241820701) (lf 6241820701)) (lf 68727329366077)) (node (node (lf 4362330129) (lf 79171280175120) (lf 4362330129) (lf 4362330129)) (node (lf 48933166948361) (lf 954875277631717452) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 1153025969217847332) (lf 16040927463) (lf 16040927463)) (lf 3277077))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 6442975260) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 17181597744) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 140750239547440) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11611021451) (lf 95668450738204) (lf 11611021451) (lf 11611021451)) (node (lf 33538661720085) (lf 9371864810638310735902) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728663) (lf 8560090965708674318344) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1153051260133146692) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 131952334995520) (lf 12013756563) (lf 12013756563)) (node (lf 35738356260913) (lf 138546787385396) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 7674692292762348781588) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224653501)) (node (node (lf 10773132750418740527108) (lf 774706000279355420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7969930299079227113608) (lf 139646433427552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 1044926379994775590) (lf 132506789388489) (lf 132506789388489)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 1080976068271767580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858316945) (lf 1071979319478042684) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452463) (lf 140753326932016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43433863553039) (lf 116561319460892) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845873331) (lf 900814488306450476) (lf 16845873331) (lf 16845873331)) (node (lf 1777877) (lf 8781587002582412951560) (lf 1777877) (lf 1777877)) (node (lf 134706416615636) (lf 1153055660864077932) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237141) (lf 138551552344160) (lf 1237141) (lf 1237141)) (node (lf 97926681115943859833552900) (lf 109957605818432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 7231889378995314442276) (lf 1925315) (lf 1925315)) (lf 14093884494345342271550)) (node (node (lf 15503581351) (lf 94561624227868) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947140) (lf 950352990869733412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 846770192460939306) (lf 16040943787) (lf 16040943787)) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 8053850140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990867) (lf 140753864745076) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 8707908135768241799218) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113810124955787) (lf 86867861331998) (lf 113810124955787) (lf 113810124955787)) (node (lf 35738221977645) (lf 95663954493486) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827019) (lf 7674692289463813898254) (lf 1827019) (lf 1827019)) (lf 8523849851)) (node (node (lf 4093878293) (lf 1134986279256293392) (lf 4093878293) (lf 4093878293)) (node (lf 6912860231) (lf 116556286296128) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 140748494602276) (lf 16443580645) (lf 16443580645)) (lf 17249059056)) (node (node (lf 10994736874783114616866) (lf 927837185984806940) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15906480325) (lf 140751649669156) (lf 15906480325) (lf 15906480325)) (node (lf 110016382146554406048989228) (lf 8781496949281563050026) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 112155286749212) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 116011093688368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 855787287454646320) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13490069641) (lf 3539327) (lf 13490069641) (lf 13490069641)) (node (lf 11289650596080848748562) (lf 918821190502973470) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 974937) (lf 7674611221371986198536) (lf 974937) (lf 974937)) (node (lf 1153054011731837136) (lf 9003056046445689634876) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44533509398537) (lf 112161125400640) (lf 44533509398537) (lf 44533509398537)) (node (lf 69823350956079) (lf 113254932676660) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832804045) (lf 936830091722620948) (lf 14832804045) (lf 14832804045)) (lf 14020088513050138345532)) (node (node (lf 6509797393) (lf 1143993478645547024) (lf 6509797393) (lf 6509797393)) (node (lf 99135164195684672269221896) (lf 8855392031758801862734) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 1153035864822644772) (lf 16577847527) (lf 16577847527)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994343) (lf 139646432968732) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418185) (lf 1062972119552196658) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 1071964470836232240) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758505093) (lf 4295254044) (lf 13758505093) (lf 13758505093)) (node (lf 11363716799950764670996) (lf 954849988864278558) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023623) (lf 7674692286165279014920) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 1153049061915164752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801122309) (lf 138549404860480) (lf 46732801122309) (lf 46732801122309)) (node (lf 1441187619047702576) (lf 113254932676662) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942187) (lf 1153025968144105492) (lf 942187) (lf 942187)) (lf 139104664395965)) (node (node (lf 88255274414894044026257412) (lf 86865713807388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262142083443753096) (lf 950352989393338382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461640) (lf 7231970444888118886438) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 954876376337989660) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178579145) (lf 140750105600060) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 7010609522600271380530) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723245044590043146) (lf 13087014940) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12819259547) (lf 94564442964012) (lf 12819259547) (lf 12819259547)) (node (lf 1007709) (lf 8781695088973470040072) (lf 1007709) (lf 1007709)) (lf 8121147447)) (node (node (lf 1777801) (lf 774698303697944592) (lf 1777801) (lf 1777801)) (node (lf 117111478853765) (lf 954875276826345536) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 8781415881189735350308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304358887615)) (node (node (lf 11208532105) (lf 927836086473162780) (lf 11208532105) (lf 11208532105)) (node (lf 12249124504285802504260) (lf 950357388916310052) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1941613) (lf 1044928579018031146) (lf 1941613) (lf 1941613)) (lf 3178813))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622097) (lf 1135039055815114780) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 9002650693891923230728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 7231979464182001549372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198697607) (lf 94568939257900) (lf 113811198697607) (lf 113811198697607)) (node (lf 68723839311917) (lf 927837185984954414) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056403) (lf 7674701296663068655630) (lf 2056403) (lf 2056403)) (lf 8523833451)) (node (node (lf 4228112399) (lf 774698305040252944) (lf 4228112399) (lf 4228112399)) (node (lf 15503794375) (lf 8053850176) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 8707664933691781955620) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 129204361732267) (lf 95665565057052) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028331806735) (lf 122606955397162) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 8707746001783609655338) (lf 132507057873101) (lf 132507057873101)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 12684992683) (lf 131948911968284) (lf 12684992683) (lf 12684992683)) (node (lf 1712209) (lf 116012436029488) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 1062952873400696880) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5033287691) (lf 107212047908880) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 1080950779504230430) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038938879508502) (lf 855758700152225800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 1153051259596275772) (lf 7852679219) (lf 7852679219))) (node (node (lf 14026940559) (lf 113254932701248) (lf 14026940559) (lf 14026940559)) (node (lf 69823216672799) (lf 138546787123252) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 140747420860436) (lf 794719) (lf 794719)) (lf 141304224768189)) (node (node (lf 319523) (lf 8855355968876922372112) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 1135020364117311566) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1153052357497307172) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 61027123601455) (lf 109957605818396) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843418129) (lf 950373883201585212) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 1071971067906097200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112159850840196) (lf 109962102112284) (lf 112159850840196) (lf 112159850840196)) (node (lf 11437512784544503578646) (lf 1144001175227203614) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1153024867827154952) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 1153052360450097232) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558232961156) (lf 109964249792584) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630403) (lf 8053588022) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9003074038853966594068) (lf 1990885) (lf 1990885)) (lf 9445872513900345000124)) (node (node (lf 1026915284114751620) (lf 954849988058529820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 950352989795991572) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 1153024869840420902) (lf 7449960491) (lf 7449960491)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 1135020364117164060) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080978823360118984) (lf 140752455237700) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372022478413690945710) (lf 9002857882564526833714) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113809185431691) (lf 138549404860444) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845791403) (lf 1144008871808335916) (lf 16845791403) (lf 16845791403)) (node (lf 1007691) (lf 1153055654153191432) (lf 1007691) (lf 1007691)) (lf 139654554599654)) (node (node (lf 1946378259) (lf 79169132396560) (lf 1946378259) (lf 1946378259)) (node (lf 7822338331541218279556) (lf 954876376337989696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 846766893926055972) (lf 7047258181) (lf 7047258181)) (lf 9445881521099197104318)) (node (node (lf 15637733513) (lf 94566053412892) (lf 15637733513) (lf 15637733513)) (node (lf 13758980293) (lf 1004417077119418404) (lf 13758980293) (lf 13758980293)) (node (lf 62129722662989) (lf 140748897255466) (lf 62129722662989) (lf 62129722662989)) (lf 3350935))) (node (node (node (lf 9731907719) (lf 3219847) (lf 9731907719) (lf 9731907719)) (node (lf 62126769446957) (lf 1144052852273938460) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 6272631650169745866760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 7674728343549600366652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600842263877932630150) (lf 107214061076526) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570810909) (lf 95665565204526) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056347) (lf 6567779561946705330196) (lf 2056347) (lf 2056347)) (lf 2072827)) (node (node (lf 999886538786652302) (lf 783705506442493968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503777927) (lf 1135039055815114816) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 7231970443788607258660) (lf 15369543845) (lf 15369543845)) (lf 3211529)) (node (node (lf 15772016811) (lf 4295393308) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465358) (lf 950363986388828202) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 8707908131370195288106) (lf 130307900154029) (lf 130307900154029)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 59926672416811) (lf 6442876956) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858267791) (lf 1062972119015325738) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 1153055656434892842) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13490004103) (lf 3506557) (lf 13490004103) (lf 13490004103)) (node (lf 11216124826914795126800) (lf 783713203023888414) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 134705007206549) (lf 1153011673687425032) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363537) (lf 1153029269363392572) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1140973577) (lf 10939269172) (lf 1140973577) (lf 1140973577)) (node (lf 16980091053) (lf 8855392014166615818286) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 9002749779680795328532) (lf 6510321693) (lf 6510321693)) (lf 2056427)) (node (node (lf 2080612369) (lf 918813493921579024) (lf 2080612369) (lf 2080612369)) (node (lf 57729796874311) (lf 8855355999663247949896) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1153024869706203172) (lf 7449927719) (lf 7449927719)) (lf 3293455))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 15906349229) (lf 112155286831132) (lf 15906349229) (lf 15906349229)) (node (lf 53331750412361) (lf 129757338239024) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 936853181466918960) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476787339) (lf 107212987154460) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 900806793335734302) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 1098953083654111240) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 1153055657777070142) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 10939531328) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 116554675683380) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 9002812830075578630164) (lf 2089183) (lf 2089183)) (lf 141304224719069)) (node (node (lf 1400995) (lf 79172891050000) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 9372026969911710318676) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 1153014974235623462) (lf 132506789404873) (lf 132506789404873)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 61027123585067) (lf 927853678659469340) (lf 61027123585067) (lf 61027123585067)) (node (lf 101553901283135817486237712) (lf 1062952873400983612) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773485263) (lf 140753058463792) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 113254932701212) (lf 1171471) (lf 1171471)) (node (lf 16845889725) (lf 1080958476085526572) (lf 16845889725) (lf 16845889725)) (node (lf 8120967257) (lf 8707745983091911983112) (lf 8120967257) (lf 8120967257)) (node (lf 1135041812513980628) (lf 1153052362060709992) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237127) (lf 10939727968) (lf 1237127) (lf 1237127)) (node (lf 42336097181701) (lf 139646433230902) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 6567806592340562624548) (lf 1892547) (lf 1892547)) (lf 14093884496544902529118)) (node (node (lf 10847144912193109418018) (lf 1144001175226662940) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8634004080183119200394) (lf 1062965520469164052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1153052357631524902) (lf 15906726059) (lf 15906726059)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 1135023662652096540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 696403) (lf 140753327874156) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 8707800049377184710706) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113810124972175) (lf 89620801388574) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126003272882405530) (lf 94566053838892) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810635) (lf 1098956382188994574) (lf 1810635) (lf 1810635)) (lf 1693419988264484952)) (node (node (lf 1302683) (lf 79171279880208) (lf 1302683) (lf 1302683)) (node (lf 5302198343) (lf 1144027563506122816) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 1062939679261065252) (lf 7852564517) (lf 7852564517)) (lf 141304291885296)) (node (node (lf 127554490237064) (lf 95661806960668) (lf 127554490237064) (lf 127554490237064)) (node (lf 14832771277) (lf 1071979317867429924) (lf 14832771277) (lf 14832771277)) (node (lf 68726792233005) (lf 7674692304856976687146) (lf 68726792233005) (lf 68726792233005)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 33538393350181) (lf 139646432870428) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532717199) (lf 140752455024682) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 1062947375842476080) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13490004101) (lf 3441023) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 86865714003998) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 765686706665242632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 1153035866433257532) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44533509398543) (lf 10939269174) (lf 44533509398543) (lf 44533509398543)) (node (lf 35738356211743) (lf 1135002771931267118) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369933) (lf 1153014973027663892) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675347548)) (node (node (lf 6509813777) (lf 1080943082922835984) (lf 6509813777) (lf 6509813777)) (node (lf 57729259970569) (lf 112158239883340) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 8707745998485074772004) (lf 16577798375) (lf 16577798375)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 34637904994347) (lf 131948912050204) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750412305) (lf 17181696048) (lf 53331750412305) (lf 53331750412305)) (node (lf 110620845065368920025317422) (lf 936856480001851440) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13758505099) (lf 107214061027356) (lf 13758505099) (lf 13758505099)) (node (lf 64325524299813) (lf 927828391100006430) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827015) (lf 8707664918298619166728) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 1153055658179723332) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 131948912074816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592317) (lf 139646433230900) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 9002857866071852417044) (lf 843877) (lf 843877)) (lf 141304224522429)) (node (node (lf 10773348927599370608674) (lf 783713199668314140) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8560226109437932765320) (lf 950352988990685192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145189) (lf 1098969576328527910) (lf 16175145189) (lf 16175145189)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 112158239719452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595529) (lf 1099000917242314812) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407143362735) (lf 1099009158747635760) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 43433863667727) (lf 6442737692) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684976283) (lf 918828887084367916) (lf 12684976283) (lf 12684976283)) (node (lf 1777865) (lf 9002947931467330224136) (lf 1777865) (lf 1777865)) (node (lf 138554908639444) (lf 1153055660998295662) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1237129) (lf 139648916504672) (lf 1237129) (lf 1237129)) (node (lf 117111747322053) (lf 1080973869248479296) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 7674611236765148987428) (lf 1925283) (lf 1925283)) (lf 141304358985967)) (node (node (lf 15503515783) (lf 94562295316508) (lf 15503515783) (lf 15503515783)) (node (lf 12249052440094493458500) (lf 1004396186398179364) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846250155) (lf 855777391849898026) (lf 16846250155) (lf 16846250155)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 138546787385372) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 6051171642093026263048) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 9003074055346641010738) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113811198697611) (lf 89620801650718) (lf 113811198697611) (lf 113811198697611)) (node (lf 35738221977629) (lf 1080959575597154350) (lf 35738221977629) (lf 35738221977629)) (node (lf 2056415) (lf 8560136005003482988558) (lf 2056415) (lf 2056415)) (lf 8389615731)) (node (node (lf 10478164998020038606868) (lf 1143993478645252112) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5302181895) (lf 1135023662652096576) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 6936777502612443775012) (lf 15638241477) (lf 15638241477)) (lf 17249042672)) (node (node (lf 90068884478223274941366282) (lf 954858784151683100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611405) (lf 140752454975524) (lf 15906611405) (lf 15906611405)) (node (lf 110016824868412175078228012) (lf 1153024870108856362) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 103915460059301) (lf 113254932594716) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297806) (lf 122608163455024) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 882808885621522480) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1646729) (lf 89619861569552) (lf 1646729) (lf 1646729)) (node (lf 11289920813158069854242) (lf 927828389891932190) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 729111) (lf 8707628889501600137224) (lf 729111) (lf 729111)) (node (lf 1153054011731804368) (lf 1153049060572987452) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5436219409) (lf 112163272884288) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956063) (lf 116553870213172) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 1044916484390125588) (lf 16980353237) (lf 16980353237)) (lf 14020088509751603462204)) (node (node (lf 6510092317) (lf 7527172381168909221904) (lf 6510092317) (lf 6510092317)) (node (lf 99135754527527676485877768) (lf 9371900865823608832078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 8707908128071660404772) (lf 16040911047) (lf 16040911047)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 918844280247222300) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388905489) (lf 1099000916571226162) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 140750642249776) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13758734481) (lf 10939269148) (lf 13758734481) (lf 13758734481)) (node (lf 34638307680295) (lf 1080950779504492574) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 8560136001704948105224) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 8781713142954398154832) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645553156100) (lf 138551552344128) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 565315) (lf 116553870213174) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 9002947938064399990804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139104127525053)) (node (node (lf 11611185285) (lf 900806791724777500) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1004417075643023374) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7674692302657953431590) (lf 1925227) (lf 1925227)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 105015105904783) (lf 113256140750876) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724066449) (lf 140752455172156) (lf 114912724066449) (lf 114912724066449)) (node (lf 8855513644349823500462) (lf 7674692309255023198258) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590043142) (lf 131952334995484) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12819194011) (lf 1080958476085624876) (lf 12819194011) (lf 12819194011)) (node (lf 680011) (lf 9003074032256896827400) (lf 680011) (lf 680011)) (lf 8523800631)) (node (node (lf 118757323341960) (lf 783705503086903312) (lf 118757323341960) (lf 118757323341960)) (node (lf 125908377247941) (lf 112156629106752) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 9002776810074652622884) (lf 1876069) (lf 1876069)) (lf 140204310388927)) (node (node (lf 15637733541) (lf 954857684640038940) (lf 15637733541) (lf 15637733541)) (node (lf 130306155323595) (lf 1004400584444756004) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 1062942977795948586) (lf 68727060930667) (lf 68727060930667)) (lf 3244349))) (node (node (node (lf 1188989884648439812) (lf 3506553) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62126769446959) (lf 1144046255204073500) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762089264516544363790356) (lf 1152999579059339272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 8560145037491505184828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198828687) (lf 107213926957100) (lf 113811198828687) (lf 113811198828687)) (node (lf 68723839311901) (lf 954858784151830574) (lf 68723839311901) (lf 68723839311901)) (node (lf 1728667) (lf 1153035863346249742) (lf 1728667) (lf 1728667)) (lf 17114833147)) (node (node (lf 86441664369572064459407374) (lf 774698307187736592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512007) (lf 138546787385408) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 9002812838871671652388) (lf 15906676901) (lf 15906676901)) (lf 3293443)) (node (node (lf 11611234443) (lf 1135002771930857500) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 950357389318963242) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873069) (lf 1153029268155433002) (lf 132507057873069) (lf 132507057873069)) (lf 3408201)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 15906218155) (lf 8053506076) (lf 15906218155) (lf 15906218155)) (node (lf 44535523156041) (lf 122609505796144) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1071960072789655600) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 89619862126608) (lf 1171595) (lf 1171595)) (node (lf 133052920774802) (lf 86869472182302) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777875) (lf 882780298319101960) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 1153052359107919932) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 113262784528448) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823216607263) (lf 139646432968756) (lf 69823216607263) (lf 69823216607263)) (node (lf 778319) (lf 6936777493816350752788) (lf 778319) (lf 778319)) (lf 139105067245805)) (node (node (lf 352291) (lf 927820694518611984) (lf 352291) (lf 352291)) (node (lf 119311039013061) (lf 1080980466318442580) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 1153055656032239652) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 61026184060943) (lf 1080973869248479260) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192777) (lf 1004417078730031164) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 1098992666072973360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891648376964) (lf 112161125400604) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 11437512784544503480342) (lf 783720896652492844) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 7674701293364533772296) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 1153055658985029712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 112163273048140) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 138546787123254) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1153051256911921172) (lf 1876163) (lf 1876163)) (lf 9445872513899808129212)) (node (node (lf 1368103) (lf 86867861291036) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 116008409235476) (lf 15772262603) (lf 15772262603)) (node (lf 7181262891) (lf 1153025969352065062) (lf 7181262891) (lf 7181262891)) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 1144027563506122780) (lf 131404458746023) (lf 131404458746023)) (node (lf 941365585509941392) (lf 1062977069569114216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1974385) (lf 1153024870645727282) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365063) (lf 138551552344092) (lf 87420906365063) (lf 87420906365063)) (node (lf 855787295240175770) (lf 8855355984270085161004) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007643) (lf 738668407435853838) (lf 1007643) (lf 1007643)) (lf 13872496543863466164312)) (node (node (lf 1946378251) (lf 900799095143366672) (lf 1946378251) (lf 1946378251)) (node (lf 8412634141899923931268) (lf 113256140750912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 855774093315014692) (lf 7047258149) (lf 7047258149)) (lf 9445881518900173848766)) (node (node (lf 1351817) (lf 1135001672419213340) (lf 1351817) (lf 1351817)) (node (lf 15906480331) (lf 1044951123033391140) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930637) (lf 7674647268860702900266) (lf 68727060930637) (lf 68727060930637)) (lf 3375425))) (node (node (node (lf 9731907719) (lf 3375485) (lf 9731907719) (lf 9731907719)) (node (lf 62125695672337) (lf 774706001621647390) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 738665108900970504) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 8560172059089269456956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7600842271574581174410) (lf 95668450885678) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 68723570745373) (lf 1144009971319963694) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956932425629850) (lf 6936714443421567451156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816755)) (node (node (lf 999903581552459926) (lf 79169132593168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 1144046255204073536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 7674692301558441803812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227913)) (node (node (lf 8633859947400709554314) (lf 109955995041820) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 950367284923760682) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 9003074050948594499626) (lf 139104396091621) (lf 139104396091621)) (lf 3391821))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 131948911951900) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 1071972721200316458) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 846774590507466800) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731907717) (lf 3359103) (lf 9731907717) (lf 9731907717)) (node (lf 91882494649641645491191824) (lf 86865713987614) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 134704470204565) (lf 747672308155727880) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 8560226102284798001212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175854089) (lf 13086752820) (lf 26939175854089) (lf 26939175854089)) (node (lf 16912982188) (lf 9371900848231422787630) (lf 16912982188) (lf 16912982188)) (node (lf 6241820749) (lf 1153011674492731412) (lf 6241820749) (lf 6241820749)) (lf 2072701)) (node (node (lf 4362330141) (lf 927820693310537744) (lf 4362330141) (lf 4362330141)) (node (lf 57729796874309) (lf 954873078608461896) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 8707718976887310499876) (lf 7986798631) (lf 7986798631)) (lf 3457297))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 113254932676636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843434569) (lf 134154579509296) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291503) (lf 1062953972912341040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624270987) (lf 94568939094044) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 8855337962174994251806) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 140746615554056) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 8707908145663846449220) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 6442999872) (lf 12013707411) (lf 12013707411)) (node (lf 140200551768223) (lf 131948912312372) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826975) (lf 1153019371074240532) (lf 1826975) (lf 1826975)) (lf 141304224719037)) (node (node (lf 1466531) (lf 1134986279256850448) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 131949449314400) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 846767993437683750) (lf 16175145191) (lf 16175145191)) (lf 3211559))) (node (node (node (lf 1351813) (lf 3342697) (lf 1351813) (lf 1351813)) (node (lf 61026049810447) (lf 954875276826345500) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858317001) (lf 1062972120223285308) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485231) (lf 1071986461069115440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603766799) (lf 113262784528412) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685041835) (lf 94566053478444) (lf 12685041835) (lf 12685041835)) (node (lf 8120901705) (lf 8560226073697495678984) (lf 8120901705) (lf 8120901705)) (node (lf 138554908754148) (lf 1153055660595642472) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10671546515) (lf 13087211616) (lf 10671546515) (lf 10671546515)) (node (lf 97926681079912863791333380) (lf 927851479636181056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 6936741473815424745508) (lf 1892515) (lf 1892515)) (lf 14093884496544902398014)) (node (node (lf 10847144907794593103878) (lf 783720896249823260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 140751649538068) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1153055656166457382) (lf 16846282987) (lf 16846282987)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 1144030862041055260) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1745107) (lf 140753461993582) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 9002947954557074407474) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113811198713999) (lf 86865915412510) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004372394033306) (lf 1135001672419639340) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056413) (lf 140747018207246) (lf 2056413) (lf 2056413)) (lf 1693419988130267224)) (node (node (lf 1269907) (lf 1080943082922541072) (lf 1269907) (lf 1269907)) (node (lf 6912811079) (lf 116554675683392) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 1071946878650023972) (lf 6778560549) (lf 6778560549)) (lf 17249059068)) (node (node (lf 1400875) (lf 900815587817930780) (lf 1400875) (lf 1400875)) (node (lf 15906513101) (lf 1098994318561935396) (lf 15906513101) (lf 15906513101)) (node (lf 110016824881924623630630988) (lf 8560136020396645777450) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 59926672416805) (lf 4295409692) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 116010422517808) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 1098976173398310960) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (node (lf 30240126951443) (lf 86867861487646) (lf 30240126951443) (lf 30240126951443)) (node (lf 9003002017000365523092) (lf 6936741458422261956616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 8707908141265799938108) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3288473609) (lf 109962102112320) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 4295409716) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241755165) (lf 801722100888240148) (lf 6241755165) (lf 6241755165)) (lf 14020088513050675347516)) (node (node (lf 6510092319) (lf 79172890787856) (lf 6510092319) (lf 6510092319)) (node (lf 57729796874249) (lf 1144026463994642508) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 8707800041680603316260) (lf 15638257863) (lf 15638257863)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 8053587996) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 950362887414054962) (lf 62127843434513) (lf 62127843434513)) (node (lf 110621361578709332567638062) (lf 1044942872669356080) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 13758734475) (lf 10939170844) (lf 13758734475) (lf 13758734475)) (node (lf 64325524299797) (lf 8855364983772758523934) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023647) (lf 7010609499510527197192) (lf 2023647) (lf 2023647)) (node (lf 66528306159669) (lf 8707908152260916215888) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220629) (lf 10939727936) (lf 1220629) (lf 1220629)) (node (lf 4362592305) (lf 109955995140150) (lf 4362592305) (lf 4362592305)) (node (lf 876645) (lf 1153024868632461332) (lf 876645) (lf 876645)) (lf 139104664527069)) (node (node (lf 10773348923200854310916) (lf 86864908501020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262138234951729288) (lf 950373879711924232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 1153019372282200102) (lf 15638241481) (lf 15638241481)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 105015105904807) (lf 1135019264605519900) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858284177) (lf 140750105501756) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773255855) (lf 140753461166128) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 81604190059559036492267526) (lf 10939531292) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16845873323) (lf 927836086473326636) (lf 16845873323) (lf 16845873323)) (node (lf 761939) (lf 1153035862943596552) (lf 761939) (lf 761939)) (lf 2023543)) (node (node (lf 1220745) (lf 139651063988320) (lf 1220745) (lf 1220745)) (node (lf 125907840344261) (lf 109959216431168) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 8560054952304818077732) (lf 1990851) (lf 1990851)) (lf 141304358953199)) (node (node (lf 1035923583015338118) (lf 900814488306286620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285802504266) (lf 116009482977316) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15772246187) (lf 882798990016774186) (lf 15772246187) (lf 15772246187)) (lf 3424567))) (node (node (node (lf 40133315338245) (lf 3424633) (lf 40133315338245) (lf 40133315338245)) (node (lf 26941189365777) (lf 139646433230876) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 6936615357632695353352) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1153051258925187122) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911367) (lf 86867861594142) (lf 96217938911367) (lf 96217938911367)) (node (lf 68723839311925) (lf 95663954509870) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826971) (lf 8707709957593427836942) (lf 1826971) (lf 1826971)) (lf 8389615723)) (node (node (lf 1302559) (lf 711647910256951312) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1144030862041055296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 7010564478907416199204) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 11745468587) (lf 95663954444316) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 950352991003951142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623227781164) (lf 8707718980185845383210) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 116553870131228) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125265038) (lf 122608297689136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368015970476) (lf 936852081955274800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 107212047613968) (lf 1138699) (lf 1138699)) (node (lf 11289920812058490978322) (lf 954849988058808350) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974919) (lf 1153014972222357512) (lf 974919) (lf 974919)) (node (lf 1153054011597586640) (lf 8781713131959281877052) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10035389090457605750792) (lf 113254932676643) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638307647519) (lf 6442975284) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353229) (lf 1062930883168043028) (lf 16980353229) (lf 16980353229)) (lf 141304224768245)) (node (node (lf 6510092305) (lf 8855337954478412857360) (lf 6510092305) (lf 6510092305)) (node (lf 114912455614661) (lf 1080977167783559246) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 9003074047650059616292) (lf 16040911015) (lf 16040911015)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 927851479636181020) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192781) (lf 140751649783858) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 1044949469739221040) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758734469) (lf 4496818204) (lf 13758734469) (lf 13758734469)) (node (lf 30239992635415) (lf 86869472444446) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023575) (lf 8707709954294892953608) (lf 2023575) (lf 2023575)) (node (lf 66528306045013) (lf 9003074071839315427408) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14295408787) (lf 139648916504640) (lf 14295408787) (lf 14295408787)) (node (lf 581699) (lf 6442975286) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1153035863748902932) (lf 1892581) (lf 1892581)) (lf 9445872513900345131228)) (node (node (lf 15369347237) (lf 918821190502694940) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 950349691261059092) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 8560136018197622521894) (lf 7449976939) (lf 7449976939)) (lf 3326251))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746027) (lf 1080977167783411740) (lf 131404458746027) (lf 131404458746027)) (node (lf 132505178579089) (lf 1004410481794383934) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762365821102) (lf 8560136024794692288562) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87420906365067) (lf 10939727900) (lf 87420906365067) (lf 87420906365067)) (node (lf 16845889707) (lf 94566053576748) (lf 16845889707) (lf 16845889707)) (node (lf 1007699) (lf 1153051256106614792) (lf 1007699) (lf 1007699)) (lf 17114783987)) (node (node (lf 1269787) (lf 79168327090192) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 1080976068271767616) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1153014974101405732) (lf 7315726437) (lf 7315726437)) (lf 9445881521099734106334)) (node (node (lf 1368201) (lf 94564442800156) (lf 1368201) (lf 1368201)) (node (lf 14027432139) (lf 950362886474530852) (lf 14027432139) (lf 14027432139)) (node (lf 68726792478797) (lf 1071950177184907306) (lf 68726792478797) (lf 68726792478797)) (lf 3326269))) (node (node (node (lf 1188989885118226438) (lf 3539321) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 62125695688721) (lf 138546787581980) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726248130400632852) (lf 7674512142180183867400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 8707718990081450033212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6420178585566483398790) (lf 94568939520044) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661785629) (lf 95663954591790) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056395) (lf 6272631656766815633428) (lf 2056395) (lf 2056395)) (lf 16980599027)) (node (node (lf 105014032031887) (lf 783705503623921680) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503843527) (lf 139646433230912) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 1153019372147982372) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 15772000427) (lf 1144009971319816220) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 950362886877184042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 8707800044979138199594) (lf 139104127639757) (lf 139104127639757)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 138546787041308) (lf 12684992677) (lf 12684992677)) (node (lf 53331750412365) (lf 127557509644336) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 1098981670956531760) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269899) (lf 107212048171024) (lf 1269899) (lf 1269899)) (node (lf 33538661834789) (lf 1134993975837982750) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827033) (lf 936823494652854280) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 1153055657642852412) (lf 16846332147) (lf 16846332147))) (node (node (lf 14026940553) (lf 116559171977280) (lf 14026940553) (lf 14026940553)) (node (lf 11732696719620923834398) (lf 109957605818420) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1040479) (lf 7010564470111323176980) (lf 1040479) (lf 1040479)) (lf 139105067245757)) (node (node (lf 417827) (lf 8855364976076177129488) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 116556286394452) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 765703199339659302) (lf 66528037642313) (lf 66528037642313)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 34637770743847) (lf 109959216431132) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750363153) (lf 1044951124644003900) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 140751447654448) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112161729937546) (lf 112163272884252) (lf 112161729937546) (lf 112161729937546)) (node (lf 12819341491) (lf 94562295382060) (lf 12819341491) (lf 12819341491)) (node (lf 5973385289) (lf 9002866866674037407752) (lf 5973385289) (lf 5973385289)) (node (lf 112434676543674628493180980) (lf 8781713156148537688168) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691241495) (lf 113260637192270) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 139646432968758) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1153055654958497812) (lf 1876131) (lf 1876131)) (lf 9335178535360133824700)) (node (node (lf 30239724199943) (lf 1080950779503951900) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980235) (lf 950357387842568212) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 8707908129171172032550) (lf 16040960235) (lf 16040960235)) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 116554675683356) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823360118928) (lf 1062977070374420584) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856946281) (lf 9002866889763781591090) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387271) (lf 139648916504604) (lf 96216999387271) (lf 96216999387271)) (node (lf 1126004373065187498) (lf 8855364991469339918380) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 6936723447322287325198) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988264583272)) (node (node (lf 2080595979) (lf 918813493921284112) (lf 2080595979) (lf 2080595979)) (node (lf 8412670170696942895236) (lf 1080977167783411776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 882795691481890852) (lf 7315693637) (lf 7315693637)) (lf 9408965512754617893054)) (node (node (lf 1908901) (lf 1144008871808172060) (lf 1908901) (lf 1908901)) (node (lf 121510062301381) (lf 1044957720103157796) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 8707664936990316838954) (lf 68727060930605) (lf 68727060930605)) (lf 3408193))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446929) (lf 774706003769131038) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771093) (lf 6936714436824497684488) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 8707746011679214305340) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600842271574581174406) (lf 107214061174830) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11658630518499183001628) (lf 7822347324439237607470) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 6510321749) (lf 7010501419716539875348) (lf 6510321749) (lf 6510321749)) (lf 17114816747)) (node (node (lf 999903581552459918) (lf 79171280076816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 138546787582016) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8560136017098110894116) (lf 1892455) (lf 1892455)) (lf 3293449)) (node (node (lf 1417261) (lf 112155286732828) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 950373881993625642) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 1153051258388316202) (lf 132507057823949) (lf 132507057823949)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p31802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9443c87bd0501002e0e88c8b0016186c14982190529186e0f781df198e327c0058ccb0cce3b9c00281a1158a186c348400b801632a40ef8cc703a2322c2c1819b1dce001464f85cb0e0631c402b8235038e1e943b787bd0fa61f1412b8cbd03de0b1c659832b05060c0432e866d0e0e33242ba86128e07172c0d080a504b21c0a3e2c21705250a5664f81df198e332433681d1191600146658691046e2bb2149cee7000a327c0d08f2b1579002e0e88c8b00160ad465e81df198e3b9c0028c9f0342085c02380a1037614e42ba81fd1992095c33686911589002e00581d11916066c00281a1052a0a4c34d8c77199a012c2bc82170375002e0ef8cc703a2322c2c1819b193e1f1c3b887a7001632f411982b50389002e0e88c8b03be331c2c187c70ee21e9c79e8c9f03423cbc0e88c8b03be331c2c187c70ee21e9c79e87c50ede3b9c0028c9f157a0b0410c8cb3199219b40054f3d833608a40e281c7056a015c65e825518e13b9e0028c9f034207fc7b285390ade15d42bc8cc7199233341028211192632cc05081fd04523b9c1608ca9197a067c34d81d11916160c15a8f3c9ecb07fc7a9484d90d22132390c7350e423b527b1cf5905113d8619c836187d60d827afc1a1009606ea424c8790f891d062db85810bd214d4424887910691ce639c84e70e813d5e03284b89e9f0ce41b04f4d80d212e2433c7530ca5214642b8866907b212c0dcc87b0f7d00160dc80048fd314d43d3887b106d1dde3bb88508bb321e43d241b98336074464540058fd2085c002400b8f7a3d7a002c7e9000a077c66381d11916160c7b081b91952324c7a78f4d05221ec43b887a7038e002c41e8cc90aae176241ec2230fd3011c00281df198e074464585831ec206e46548c9f034206ec2aa85750af615e46648cc3199a19b419a869b054632cc2ec8c93014202e41608103197a0a1415a87c1038a1ea63b987a88bb320e42dc87b7053314d43bb883c800b327c0d081ff000a3d5c649400583fe077c66381d11916160c7b081b91952327c0d080051996011c0dd85550aea15ec2bc8cc91986333410885b7066a1a6c6598535058220dc65e8771056a1e9c0e24005814207fc0e88c8b1ec206e465481a10b9607f412c825718e232f402b82b503861e943d3876f0ee21fa441f87c7106e3d440ef8cc703a2322c2c181b91952327c2aa85750af615e46648cc3199a19b419a869b0b4214d414c86bb0bb200141a54f619ec207447894f618452327c0d081d119163cbe11b8235199631c42e580a50e07085c0fe41b9834206e463b804b0e0606ec29d8ed29dcf08141088ccf9e5e324a41cc5b903d51c0e0dc8c77024e012c64f81a103fe3b9c64981d103be322c7898cc71e9a160c76987af0f621ecc2a185490a9e1a6435087030ede1dc43b98ccd0f7a1e9c41c8559038e3c9c005805118e214d401785bb0b7205a46658cc9044232cc1718261199e3d7e1988282999f19743298753199d3d762e085c309f93d360ff8f4c9e9f3d3c6494ee7837231dc10c8cc9042a32cc0ff81270096327c0d082d103ea32f41958ee70a9e00bc02881d103be322c66382330b0619b40e38f5b85063d663d288790f793b9e0d08ed2837306e464982171ea615e466682af1e5d06e664f81a11dce06e47abc2051992186e0238575037506e677381df198e079c0e88f13193e06847a9853b0aea06e430d829d19920f1c01285b90cda07ac3d780bd0ede040c7aac7bd05093d4e0d08f51808e06ea773c1e7193e07fc0db81d103be322c7898cc70b063d4466485b90aae19b40f587af0ede20fc42485a11dce1c1c35a8ccd0d421b1a7a8c22119660abc66686a10d8e1c8c6674f4f83fe07440ef8c8b1e26331c2c181c50f4e1dc43d88f4d83d63d2e2dc822319913d2639386c69e8f21ec3d8429382460a4a7a2c339009e15ec1ae4f438ea61daa7a0c339009e15ec1af4f3f90f21eba79ec1c5052a3cee3d3887b0f8d3ce61ba8f37899a0ec279ac04701713cce4268f3190d21e72797c2c719653cb63b787af03d13cae11a823718e2332c0528f298b9607f230dc5550aea33242dc866d03d617ac3d788791091185e30b85390c353c9e0ce80570482071a3c9c8890f253c962c58ede9e4715b42d940ff8ae61cda07ec0fd003a03fa790c6a10d953c7e6408cb3055631da78ec4330b3e3aba78dc0550b06071a78cc0a909f93c5e43788710fc13c5643987f990c61fe2789cc8b193e08ac6494f118a463bb2787c2531e190e661d1839909713c362e586549e171d5432b45cd8b9a07f2351c4b909fa1a8c2a986ff0db53c261728f078e0a1c0c2a94f059dc6060c781c163005d0ece1b98375039d0eb61d984a107593c0619c84870aee0d8277fc7510ed53bf62e485c709f93bee4148ef99102204277bc88110513bd61db83cc9de70f8c6894ef187861062223c52306e20eec22384129ddf1bec0f7830505c53bb61b884169dd71c043ad4ee98df61cfa32cc3bb07dd195e32c85410cad20362e784fc85bf1fac43d880c85bb0b7c27d82dc9dcf16e42f44ee58b0216ec3164ee3828e05840c14ee184be073a76fc56b0b653b762fb86090aa517e62fc860b0aa53b6e0b2817c9db30cd421e8437068d3b5e04781549dab027c05184fc848b067412281ea9da7049c14e4ed1833206ba767c0450175) (ReplayFast.packedGroup 6 0x35da3e7c8710f9d2a0654088869e7b1bfc37e85529e7711ac37e86a89e5f149438083250ebd3cb607284129e57119c289848c9e53119c2464f1f869a1222789c5690c253c062338488905f20c441747218b7e19ec3904ef786ea12e2773c6470c96154a769c6330c72154a576c16301ae05ea408caed1021333e2e281fc9997209c664c889110d331e37d8cc38a2e180c39e4cbd85ea23ea649c51f0daa0c3c3a34c8b8a3e1b5418d874698ef1b541878bae98e30dc41d84bb1910221fa409c883102611da3fac81111021fd2409c87110252ebe28f86eb11f61d1c43f8aed9102222a562cef710fd1e3e440878e957b20bc4188874950322243ee48fb8dd61c42433c1431db506be01d81ae9087144c1a6848a907302841298f288f4b01cc2cdc7a510f21de22ccc59b0b3212e241ac5cb0ca51fbe02280c08fab028405c47c9808a3b5405c47c583de0c1a3d7c577090e1b32390c5690c2916461128720837306e43cd40c38b221eba05fc0bf002a030a3d7c063039d1e762dd8247013207b23b9c06109711dc604c824103d91c8602280c10e420c1a3a0c4fd1daa0f6c06045ed834e1a8414e45d5904a1fba1b0c5d90f310bfe060824587ba0fb427e423b8b7217b20f5c65f0e8107a61ba802e836f0cd42388348801f327c0d380051902066417f81b7045208ec649820103d20d841228cb303b21dcc1658cc703d6153c34c829b0d4233342ea879910f21ebc41a8771001e0264665825f18e117560028c8103322ebc5d881ad035e0ac4018803b18ee00bc6618ed5090604ea0f5c0051902080411481a703323b4c0f58c77199600dc12f81af18e21e6404c8f2c86c3001464085430b2e16446658cc70aba07aa0f4cbaf176201a4033806306c231c435286a1097207a4666423b993e0bfc0db8229000a3204129824f058e332c65e8cb3041a1f1433381d9198d06de0d38005190206dc1b081cf03b2165c6638ccb0aba199c0f58c93058e0b446598cbd041a08ec3e241eb834e00146408199040208c42dd81eb0f6621a43ce81af006e3b4c63b4361834e007c14e41b7834e2ebc5d885430d4a1a840e78ccd00d2019c03184b918e207a464982c705a20b640db8cbd030608e40b98a8083d300146408565033208bc100809903d21ecc434879d035a0ac40a88c76801f16ec2c0800e848b00146408201034e0d843cc88790f5e175404c8c711dc2096c6658cbd0b7609123e2c36106561e6c0dc82828bab00143b88c8085ff327c64582ff1e2608cc1688cbc85ff327c0d38005190206645d78bb105fe21e43cc8361196617543b981af006200ec01b8cc318ee0ce4093813b02a2052c24187b10a761a9c3528ed5097200bc1ba835d07b60b2427e47b1834e3b4a3b9c0051902159466686a10ee517560028c81040217523b9c005190215542b08cc90e621b1a1b0c00519020664174820d0ee633343508361199215840d681af1e3e00ec6618577090e1b2a1b0c1a70d420014640819906c206ac7698f1e86c315c40028c81006200ec01b8cc318ee0ce424383608ee706642b282ad035917561638c9285ff322c64f81a7000a320417f829d0a7615243508ccd0ee6001464085650f5e06643e28c9305a20b1c65e8cb306560ab40d6879b0f3a21ec43487bf0faa0a0c2ea83010cba1ec466447c58f5e1e940f581e90a62001c0e347b18e0e087430945d5800a32040cc883919260b441638cbd19660cac385830085ff1ebc64f81270baa001464082ff0ee708341008cce85ff00146408c77006e06640f58c9305a20b1c65e8cb31e3e0cac0d5879d10d21f540b582fe8bab0014640812718ee00dc00b80250f5e1e946458c9f033214bc29881c7000e1dc464982d1058e32f46598f1f041a0cac0d8879b0f3a21ec43487bf0faa0a0c14083010206175405c821d19911dc60cc820103d11dbe32e8610856b132425c41c5809a3c020dbc1a3000a32046598f1f053e0ab46548ccd0d423b4a002c1d10009003e0f6800f0a6900364348842801716fc309400982d2059c0174005993e002465983311dce002c6498c8b1e26077c6638583001a219c3b787bd193e0a0c3368cc904463b9c0028abe80133b9c002821f157e002415f8c9f065e32f2006c00b192606842dc8cc90aea3d440058f4b1925002664581df198e160c0058f13192606740028ca9001a1ec43d987710ee61e9c3e481c7001206dc2998296836f322c654800b1926067478981df198e160c00687b10ee21e9c0e282b5197a3c9c63887af0ede1ef47738c9f157a06dc1308ccb0cce0a0c1988ac4836f06d40db800b1e26324c0ce8c8b03be331c2c18ca9001a1ec43b887a7038e014400487b30ee61f243e280050342087c47d802f052e1a6434d8167199a0b9437d86c6957b002c7898ee7000a2af4645800b1926067478981df198e160c00687b10ee21e9c0e282b5197a3c9c63881c700a221543d7876f0f7a1f147738c9f04c2332c33382850c5a040c1f8832101f1003664581df198e160c0058f1319263b9c002819d03d607a42998007001a071c79d8296958b087c6594867833a1e943d781c7000e07b23e9c5170e751f1e3d987a91e4d1f1664587c50b06077c66347c5812e002c649819d1dce3c4c0f487b10ee21e9c6458f27013a31c230dc25100c607f42a081ce852b162c34088668527)) (q (ReplayFast.packedGroup 6 0xdc4209503586ca0fe2819c81f108140c6021835aa05f0ef427e502d812616c409083ad009240ae04e80c0a0533bec2394ff189fe1aec7f8502787fa3de43a4502588ea3be4811c8290a351fd628383410fea11d2810c147005d407e368901d8dd61d1a80dc16502f540662ee8674a02f15dc1ae50159f1a11ca809c3bb082140461b283fc8d9b188c1fe46c98d9a14ec36441b99da206e4145500f86ca40361db83f8a01715747684ff18a363bec23b4f51828e04b2782cefd0ca93b8606283f88a6b1bd43ad4011802214d265ec56d06b9220605080c090f7220436e48798ffa21e443d833f0d56123a444c04f0af606ea440c497072121ee2cf86e690f31fdc3fe859f0722125c37248719fee1d5a437c3b707ed21a67808863809a0d7242cc3bb0825215e31083190e9500fe01f80430915214e02f84b890970f2c1fb88050ff5211e2938f04907713347f848318a463d420d7c567035d1dc62888cbc8c37069430d452b83361dc20e1c19b03850a5e0d18ee0833f067c14b41c78336071a0f6c19d03d90d1e19a834686930cd41a4434b866a0d2a23cc46508f106b60cc81ac836706640d943f98a3a0fe223bc46508ed11ce232847288f7119423d451b8a3614aa3a3c51f0e8d05d629081748e93147c3a447458a3e1d121ffc51d07fd0ff628e83fc87ef14741fb43fb8a3a0fea0d8c199036106ae0cc81aa903720c440d477d90d21df240fc87b103d1fae43d87ea8f1321ec3c4479b90f61e6a41bc87b1095200643188008f0f218c3c3481d90e220723fec87110dd1f6e44087fc8f9722043e544df9112137a3dcc8890f710dbe3ed836e904b1f6c42c48238fb6211a3f8c7db0fe11e1641287848eff20943bf478b90ae1e2a410c87910a51f6643c87d88f0721e43c14535907614d240fc8370a69137e41184de8937207c24d481d903a126a40dc82109351fce40d849a86df1fcc1b74f6d8a363db27a4c56b1e9104a6350812905393c7e26485131e3d40260a1817c8e97147c3a543518a2a0d427edc4cd1fb53bb62268eec9f5b1bd47d640c38346030a3cec19d0f3920e60d28838a00f15e479043b383460eca787c5971e1d17360d285cc9dd714947754ef18a463bc20ddc1a103750d7e19c835e8d5311ac354412d88da04b20e7c1a3039d123e233848e8917119c24543c5867a0f121adc33906b532a604f8ece86bb0ce41ae44138a46104a1bec33b06f907f60d281fc882b148c20a44118a46104220bc523082d106629184188ebf14943af47578a4a1d5a3adc5250eb532060028c80801f003c654429d834e0a720c0c527030105ee293817a82fb149c0be47598a4a1d623aec5250eb93cee36b8f3a9dc7149c7715005828205520c1c5270305400e1b8844f076140061db83ca9fff2bb40174ffd81c63fee0b2832102ff149c0bf4ff99efe1b827f4c5030dd61b447f4435188ce1b0c1a84ff78d861b047694ff58be23dea576c52715d9221619f83aa909b11c461348138d7a204a3f6c84d0fd9204e232851105f6204a40bc8171109204e388813110251fd63fa83908dc73e343714ff381ae03740174fcf9ee63f4a3bac51b0a56064c0c48775085625cc7e78a7c9fe311640488155096a0ec27f4c4c51fd13fbe36986e09fdb06244338a7c9fd71b44375851105f61ad47f4cf950e213c5e78b83329fcf10f433b4fe5825e3ca27f1ca8106653f8637c86f70aa53f7e27484fb0e7d1fde43887f68fcf17f47ef47918fce1e427efc5f10aa53f7622c8fba9fb7050c04881549ddb190c7764fd98dca21ac443c8890a3e221c3a34fd79faa115c0a1852701c605ec0b081631f161fbc0aa4fd58286149c071812102f601ec04381611e053f4e0c48a7c9e5b149c1b8844f1e593f4636986e49f9f03945674fcd8ba61cf2776c5271dd93f2e20d852711e623d42188425159a2b3c07283bb02f6104c0b0816306f23f26059802e9ddb03d4776447588ca11d21cac36507293f1e33c886f10e2217a3bac437087a10ac5668acb088e2b3a008c011104a1dd27dec6fb1f793f162b48552891b119c28a848c9f870efc27e4fc181223efe22c81209f7b0c8c7d64fbb899a0244090809d018201240228fb987563ede25a8154902f20c440b4805911220127dac58b0ca13ece01e80b89f63147c3688fb0999f06946674fb18c4219dc3a58cc910b53eb62928fac892b125424982bc9f5f119426081310d76142c23b4f1f88ce3c7a421c46710853eb63b086410eb5218643188609f57145c30187369f53145c39b4489832625ca1a8c3510911219e192852510cd3e9e29388669db7149c76d4fa58a2e1cf23ddc8630f753e8e30185170e7d3e56370887f9f2a21fa7d0cbb10fbd3e7e7c686e09f3b0eec27e4f9b826e00ba7ccc6410ed93e5e36085529f2b22044364f9389ce13a41704f9188ca1acc23b4f8f89963caa7c6cef910d93e2e043807b005d3e2635d86e09f0f1b445d74f8588ca0d042394f838dd6322a7c0c03d01791f3644487cc8c8f191c7bd4f7f999221aa7bec3651033222440c849a9ef71b5c36c8552891b132c24647e58fce1f927bcc88f1017218c4054f778d6a1b827bac4c10a221194359871102d611da7b9c527064a3b6a7b8c4c71edf167c3724f6d898610f42954f6b81ca111a7b4c46b09f93d9e76a802e9ea3114420b4f4b855a) (ReplayFast.packedGroup 6 0x3c0a887cf7b0eb9443606c80df005d42a602390a8a217027407d51098c7e0eec34a84110b4e16b42598adaa20f3cf4323c7590c8e1d6a882c88903c9440e41187a2a0470d0427f8ef50fb6408a880c16502fd43fe25284b5075d43f622a83aca1f70de407084129a93083c6a450f98a921b2a864c093219143de36890a4a15b011c85650f582c2051c0be50f38daa0aea878cad1068d3d460b08f50a1df1b8443f8714a1db145c307873ca1d7168c874c07321cf1dfc42250e582c213f2871c40708bd438601e80baa1bf0edc1fd50dd8c0a1cf286dc1ef05b9436637d82e0a1af13dc3ad50d582ce0a72869c6a7053940860a49020a1a313740b64b95853e347a510c6d30da22882583cb950c462c1a479c8f30dc93df628e8f7c8dc713043718476a19f152430a50cd9d7a39a41538d92a197179438950c98b6211641d650c78402083c1068de8a18b081c1048e1aa187150c36550c1809642fe2bc81baa17b167c7d850bb8c0a089a85cc0c502e942de0268f4ea16b039c09050b38e963dfc37250b18e96332c28d458f8b1e163425c50af89fe11da856d0a90e7a1ce437b85790d9506760ce8201035d4266103820d1bb53d2e84c90ad1e963972856c2a3054e361284ccd9d21323a7a855c6d5110f221c28d50a98aea088c0dd50a781ca05ea852c4ff20b1428e26090a18d76141c82c509f868211d240bc81711f53fe635a87478dd63fe43a3509d8dc2313655e851a986b1b443698b44986330d46268bd9054e30c261ad09d186a0ab45ea509d85460a7c5f4509b843a333a84cc29f1ce1425e0fb8552a12b1304359850920b1424e7a387bea1230dc422683b0a11f1ddc2f5508d8c061962845c63f2025221e4438826a113145c30183eea1031acc370507d8c421d2a839c0a5005d186e052861aa0e303d420c48138dd6204a832c0a103f93fb622484149fa70cf427e4fcf8c823baa7e5c63f08212b6e79e875695b31b443704ad78b5216bc2a94ad58b7e154a569c25f0ca92b463f887a28c8b19243228552959f3ca4780873702722b2e2b9835c82c7058c075817a957f187c3758a7d999241943a480c5061206024e6cf150db90df61be84b892e71b8c23948f58dba23ce40d8874891315ac76f83d38a861b1a1a7c6f50a2a132c7948ff70eae12dc7fa815503c61a3a045c08b15a62734282834f15962b5c262814b07a61aac8388875105e146c0c4819314fa3f2c4b943d391ea23cc5688abf0116052c0a78139026e2734569851509963c040c48a7d09122bb401780dd02420f8c060408b95a62b4455f8ad7098a14542658f290d5641c45688abf0a2a132c794848b0aee2b4c4e6834f15ae131443987f901163f4c0aa434f95a60d3c1e94abf95a62b644e68ad7157e13147f58fed15b52b3634f86c68727180c2fe835c81172b2c19f83d315a601b4047808b12e60d7421f839306c60d9456784490776104c564c09d01711dd6380875e87a72b4c4e6850515aa2b5c262877510561ff41e986ab20e10f4e8408ad120fa2734569851515aa141456b84c50eea20a42658f0120e62b3421b833f10561ff43ed88271992052c56486d30dca0f4c2e9865f1f9e2b6c3b587450dd21cda7e7cfcf1399421e1b88410a0e72b444e68ad315aa141456b84c50eea20ac3fe8f1f20e5420e76e8fe10e6d41f656890810a2a2b542658ad309163ca456b833f0d5613148418acb087a167c83e882b1eda14144e65085810205140aa508395a62b548408ad115ae131428a84cb1e521aac4218acd086e140428d882b0ffa41c2840cad515a62b644e68abf15ae0bec28184c50d6a1dd44148bb103121c4453e86eb02863dcc56d5073a0e62b2a83fc4db079d41f63fe87f710f541ee12c8f0c9feb17f47fa44df876e137a83cc4a3096e055283bc60308ae1a5a834c04906b540961b2886e9faf13fc25e843106824092077c18301d303a4077802e95a33f5c5658ad315a213fc25e9069159a10c41a0851b10523be483d8472a0d341dc8348fd715962b4c301851720f2106c21f842512e62b3c32c804906be14dc2b6857b011e07943488121052f018c14b507995a62b4427f84bd0a3620ac3fe907915a241ee56b86bb157d41de7eb8acb15a641dc20d843f084a25cc56789cd0312023c53e80e5024141de56c8ad315a213fc25e851b10561ff483b9079a0e22b5a83bc6b315ad19662248658a0e341c4370507587fa041c33b501d8daa4072839cf6f20e31b4c564502d8c9e10627ebcad320d20d3e4e690710b6202544e684cd11e623d40c4819314fa25cc7eb8459205a0ec41d683b3069e01340dd81e4a0e316c441d8488a0df15ec7a7506d901620b2835c41f10dd41a65698ad109fe12f456a89cd15ae1dd44148ef91f5e2afa7e9c1431fa5419e056802ea0cb332440286eb0c3e1d1424b83fca0c716fc30a5061867e1aac780505f8966106282ec60308a60fbc27b873ea0b7202c447874aa0b33e7c23b505780920d7281ed03d111d415604e80bca0a70f3c26d870ca0a30c94827c7010eb11e5e40587969def018477b504d9fc213f2825c3e7017941263108748a08f011405c50459dba410e1de83eea083136c3a241f983f20b8a81fc5eb106e210281ec80b07f51fce23283b1075a0d8c19f87f31df211ca442c88508e540ee3688746a0733bf420683c4a06f))) (q (q (ReplayFast.packedGroup 6 0x84c7185247828a01aa922c0df06ea47f2921c4512169490670a8e1f08e234427dbc4a11f6d3e661ba806a9f130ec41d58ccb8ada3d3a465c32319963e643ba48c9899a02540aa488589823e220b8c8c9119600ba03cc6d1100a05c428f407789821aec85086e1025e21b40aa8ef9096a2212000c077000201e21a1c4330bb60d0c1e546df8dbe124c373523f8da2143435a82ef175d48f6368923b8c3e48e63a58f7921bd405680a86e6a2830cfc8a05237828a020c0aa4f9f898e141c1a086bb1f3d48d61908edaa4671b4418a8baea06f113c81b417182e20fe2918c6f50eb2191c25180fea45f1b5c14e522d8a1a0d04912522b81ce193c20b451f8a3e332440c922989ae40ea913c507213d43de26290f69edf130c7b7505d8a2e41727f8c4c51fe11fd625f87f490af1b5442b50c5828e05ea1cdc4a107350dbe10090c4866f0cdc1b7520f89fe483a243c577090d45b63758c92835f02848b64199833206ba1a8c4c906a1449620b841506f2449233ccf6d087a20b443086788eb71b6436b8f3d1da61d6a15ac467056948963598f9f9f3e11ca911c42506ca0fda81cc4fd014e40e27cac6d11f2a23ea425c3b7109537de0b285270df6145c27e4c639bee38e41018e88986730cc5f182a718c5485e22a9216a4430ce42a7853d09961b1c7804eb19d5e38dc3318eb0a43f194c20c521d8da64576280915ca4370b5427e52198892422619c833d2111485e19c833b012213341d5521588a20cf419d8fcaa427036c1e18412a423461430885c10ead483e25e851aa03310ec80c51958b3a1a3a243c48706bd332e191904e8e2b162c2e385528e1f1c3c269871497f302942e5919497e7146c665874897b32fcc5ec8bf9041a2f325ecc20317b12fce60a8bd1040e2fca906c01d017147d68fa920d041a084c612520d97a208445f14f61809215cc7b04c3d97da31541068c2c97b730f45ed520b8c7a18dc2a95209831228b2903c4ef09da1494293832905c6426e050909aa40b069c0d282e4a40717442a9520197a230941048bf2a323015c8c84f1b83363c6a8ffc4ad096247f60e4806aa3f712c424f8154a3cf13bc27685250a4e0b848f382e4987b30741068c3ca3f3047c05c4bd984022f628fbc019018147d66238c15041e2f628f9c1d90d2147c65f68c0d040230b28f7cbed18ca083c61651ed830e2aea8f5c18f13ad47a634d819ea047131c81151e7849e0ca28f2c7a10efe01c28f1c07323c31dfc3d051df8a8218528eec78301a106360c68a2a8f3b1e6479f879ca3b716e40f651d995ee062454151d7831228c28eac5b70bd5474e1bf845aa3a306540c88970a39f26f40cb8950a39b062c0c3818f12c9472e27784ed0a4a149c19481ef05c947260c48b72a38f01548d951c58322065c4de51c383262a628e0c5250ed546fe2dd81eca37b199c8ddc5810b4546e608180baa36f015c12491b2a36b162c29185250b7e19ec32851b38b0a071a8d8cb77031228ca849c5bb212546be32e9184a35b17ec2a951ab8efa1f028d4c1c7234f168c8d2c8230f59468e02d80f8a34302641179093a1260a028cfc0630201334e6508cd30cc633428cec0a504a207f28cdc201233300cc768519780d2018c2094ad38b7e165c33f840715a5424e84981eca327015c8c9519584b207f28c9c583232308d47acc2851eb2071a8c7c52d0a6217aa8c6c07323171fc43c051898c521d228c3c365084a0fe28a4c03d023245228c2c5bf0c21460e31d83770821460628983bb089217fc8bfc35507dd413628b904c873712d41cd8154a2fb130c212851aa2f7130c8bcc5030a3507ae2ab81eaa2ef1144348517580c644f28b9c42b0c3e45c43a28493092e146c83683f6a2e3223c448880b105e0fdc248851a810f132c043813902a90e96021856d074a0d728b7c5c50aea086430a516d842e011c0604f7f8da23dfa8b5c861105945a628a85171e9d459e1bf85b2a2cb15cc2bb8738a04710c48115163802e02ea8b0cd4f1bce35fc1008e189a9f4584101820d1a9d45866b182071ba5457e2e59064a2bb131421b909c9ccb00a400d80c0804300840118f7a9c1b38347328d87042235e2732c20d041e39da706cd5d1c4e084c70940ff8a2a1b0c07f8f009aab35546cb82051ad1377e1538d3e989b31343724ddd9cca37741048d709a8b35146ef8e0d040235ca6efc205041235626e4c025027535166ef8dc9041e35128adced5223202e2371c6bb0dc54566022813aa2af143c0b642978b2e0a5a8aac58d0db5454e28a85fd0d861cda848c5b121214546280851aa29f140421b851aa29b1404218851a81d703c4075802ea29701248a4c09d0175451e05080baa28b1a5c203868ea06740cc2d15143834606840f251418b3a43fa89fc04b009e122a89ec1cf0db2165c3af40898112011c0f2513b869a4322884c4492211445e7fb91170d2544e639e91170e7544de2d3863d0d2944d63278eeaa26715c4363513183de089a897c459225b16c41d84f7f8dc23dfc3a2512b8b32073a894cee3224e060c42384f906f2104a893c4b50292104c892c3c3005d210e2648842a247170c1e2512189920ec288fc385103144760fe85cb0b8a1a4a88dc5410b65446602280490915444687a9110a22f1bd47fa8870a22b15a40f251138392098a888cff31e0743d40c0817f0292) (ReplayFast.packedGroup 6 0x4c3e03b8a2a90b3112c42c530d831227ea985c18914453ee62668503098a425491290cb025e0cfc20d8fb8a613119435a8503098a1484369813f1fde432c912886b07022062983c6d321953f3e80f88111f9d4c162a68612a607188c12546cd86ca1b323b9c0650ee54bbe97784748feb10cc3fa530180b600ba7e3c4c71f8d4bb61f19068a5d7112c90952af80f6495a066c0c5019a04842288a54a02b0cfc80a50818982420283fd1190175409620e902480ef01dc83f4fcf8a124aba03bd2eb00ee1ad40c3818f25da3f3c980888d0ffa1b7c2ce91cd098e130452f8a49147643f61a6809121f94bb60c7818725da29ba980c3151ff14bb683f818f030e4bb453652ff884e19da976d2ed23994bee25384fca5db4bfc97d86b5031e061c52f8a1909820c347f792ed016a275a97fc18f030e01dc52452fba39a01dc0c3818f14924bfc22b86b514320c3405a89d725da3fbc36f84c725f54bb6177886d10ee1f2c5d887e50e1e0ccc107826d056627bc09792eca5ff4bfc35a876d0d92063c0c38a1914d20c347528e51064609d44f752ffa39a01dc0c3818f14921db426582ef0d6a063c0c38521143229a4369830d027e4bfc98086df1ee24bee2ce92faa60321b443b8bb10fca1c3c97c833313de19bc1918ea0a5ff144c20d844b08aa295451d84c70b3e0d9450f88f31106135c2679266a5fb3c5c36f52fb94760d3404883aca5f30c4413a83329f8700247e152f7801213f2979c5530be62b361de81fb0ba10d5636484f709ce2b341aa92f2a5eb13dc2738f1f069a2b34979c57107dd4b560cc862b246720943d1512d8a06432e262909c80ef01dc83fc187031e28127d0c5e520fe432a03bd2eb0a1a1ad4177923300ee061c0c78a6e9603116434b4077831e4bac17786b500ee119c0b78187239e496492984cb14321b4c1868fa114d22c0451d84590122401496a84b322594b5629288cb13de4b544eb8fc125e33bdc92b526988b218fc788837101b603841d58353005d2c0609f830d0da60bbc35a850d0a42131c7f7886b10da21dc3c987cd17621f9415e9267066606f426e84d702ea2064062823506ca27bc580832304d53e8617786b50a1a177497392690b3e3e84877887d147609d433386710922201404889ef10de4af452a52eb831e4baa976d24d1195287e2cf84c70ffa1b9c24b8f7080ef063c9768077030e287c0c384c1147648b43698a18943f29045058f9f0da6287a977c33f075901de03b92ed830e297a03bd2eb030e28140c3816f05de1acc28384c1099a473c50c80910da601dc87784590bba29a2975c18714d9403620f900ca5d30d045cb52e785de498a5cbc4c10a0e11ca584c14505692c06584863f0c822c02584cb970c9e2c22972c09521214b8e10b928e90f7131c43d4f8986e2113c7c450cb8a1a0bcc86552e19cc234cc1528d8a92e713044b9480190020f2a966c2270ba60f3a43dc473102a3be43fc886d10f53c663808f1905c6427e2e783c4a0c33c1c27e4fcf862a407a386c3231f9d07a619d81e887a31c3426d83d0a0a71f6c5d89052866f0cdc3d647f58a0e167c84f87f51df2125c4368f708fef3f8496646e78ffa1fdc373906107214b7e1db842107954b761008d84a5b715a42d94b45862a0c345a252d98d661c4296bc1c903c94b562f2826d1f41182e361860b0e7d4b4e36185fd0e7d4b462278f10a59f167c2198676a1bb1bd43b090dca4cb108406692648f2f108406681750f2e4992966c73d0e761b042fc52cb8b3a167c5a5844f09920dc4964c09307614a2631f92888aa3154436343d38a6e0f4a963c1cf06ee165c20c525f8a8a153c36d925ea58b163c2d9521f8a8a0cec2a5833d243d4b0e2609058a583027402d80f6a57f2fb45e482a5187141be027906ea57b113c85a52bb813a03da7e3c4331f8d4ae634e86c70a6e1b6a74cce991c9208346cb42b586ea0ad2867c53b219d4ade1068d98a56b037c0e48266a567167c7594cbd873e32f2958c57b1ebd4abe2608f90a55b100c27e52ab8ae6170c30852a98a72152436352a781920fe2899d29b22654a961118616a54715dc950c0491e9d4a7e24f84fca53b15c42b9848ea53714ec2a48610a5330edc20f862922e21d2a94bc37507614a5620f9150a5273be47c852918aea06ea947c0a101794a360fa82e2a517179417c870e9ff31b447fc528988a21052943cded1bb608346ab528586f210620cfc123033d4a0e321928181ce105293fc0f3005d49f63ed83cca4f7131428086bb205149e619f90c890ab215431652778bea154a93ac6b3205149ce7468df904163ae2938c41f16bd49be3758886a05310c41a090290a3549b62bc86c69e3314943808f1905c543e629c90f8932f10c44cb525180fa4942935c03f02a949a617786b524c621fc36f526785de1ad43884fa186663e8438752658c46437a7e3cfc70dc941fe269907ea4c71ad42ee870e9bab35941b78dd4a4c31b4c3688b3ea4bf0cec23484b8a4bb495420f8a36a4b7149423385150dea3b5292cc8a5031e234a92bc0ab016200ba802c4cb026e401292ac41d08622952929c8cf031e228a80ac4c12029473e8e691cea4a3037c0e4812100d6493e1bc845aa49b128c25b8ed6a497127425581549aab35546fed24b041e08046fe524b9c9208246ec412d828204b2924ce151abe)) (q (ReplayFast.packedGroup 6 0xaf415d828d05220a3c7c183051e2227bc13a92f9037e070415080b514921fd452f9005099614542338f7110e6218443587930b3e1bd429284c70a423f1c96785d30b6e176c124873d02ea055c26c815f05c223cc008875106c600c464d84b89e230c8c7884f839f063e441994f11860a436a785c08f200a132c28a9119251205149284487809a121a43cc37b00d5206e21e84c70a2a21e2066c417066e14840b7808f031e033453786d1062a49649298a05143204fc40d8a5f110a3e7c4358a490f26332422b903b0242137485c481b8df6023c263837f08ce145426590050fa20d9452a852308a2048488c80e11ecd1f4628a86d10df6147c43586e50dc216743558f011e5201341c9873f060a1f4415e81bd256207923e8c6d10fa21f3c40d888d2451033637d818f011e131c290816f0ec23ef492c9253140a28644f7813f0da603347888a5f08ca22147cf886b149220648848f0a9e231d847888fbf88ae445c7d54f11899614543b084c706fe292456786ab222e3fbc20d845110d62954402900e9e170d9452a4e29904a1eb2660c59f1fcd162624590171e5101e6263836500f10fd63688fd886db3b7439f4337830e0cda1b5c0910b62450c65f4337a23e063c1b58c35168a105c37d852102de29bc5028a19027e0db452f84650982221443587930f9a332440c82bd20761d2c02c858909ba05d41fa8337236d0db6467809108ce1454802922b06da27bc1948cbf14d21dac13a8e2a997f13340488fc1225e02740f4436d919e234c04891d7005e03647df876b1daa495c7c18c2c86d7061c0c7911f082e148450c813f0da60c34502836b13de0db452f922d110a29a443588770f9a1f9415d92f91f220a8405a90a314910db646788d301221454802922b06da326e0a2928886db27bc0b7922114d209d428a922b012240141a888cf11a6149494482b50dae0db422780e10c8a3c421b6ca6913de2954311836d1dfe3c2c727436d9c561d3c714436b8da6233c4698091020608a419192bd14aa475c9498a5f08ca130435d888510d61f3440c82bd06d60db40e387ab0efe000465f8cc119361c9c1988caea527024428a900524564a2692d802ea3af02448eb52219f7a4882916c4590ec243242d88f610d2d48ae2669118a44311642338525099a02447e092c921223bdc92d8100a3af0514922511f830e063c51d508b8c06115c3494fb98b621daa7c8ca0505d6275a7c1ca6904f6275a78ac371245523d60d381a505b90e061c090cb223e21aa26bc0e70c8620c21c8c3911e2a3dc220bc077082e475c5ba441780ee148420b84d708ca1acc2608fb91f06422c5b88b37027e1b4c7c8844b08aa2d745a583650b3e23d27c8c4c10d6614249108b4b0b3e3e42910c4c10d66142404884cd2459422e0c48fb89f073ee420b84d709821acc232807708ae4a249108189166e1b4c7c1886b1fdd3e0e09f8521199220647c1836306ca422c5bb5289882e115c7dc84d709821acc28480770a4202442668189166e04fc369922d8fe6167436e901510da04bc9495221a5ea3ee698784d700ee3ee451189fb2612283a1c0c4c108ca1b744b9886b10ea206441783810a353ee698780771f72135a7c8c6dd10da3be45d893111f2205ac38744d780ee135c84acb670aa3062451444d7882e01dc26b8551212a144497884c703122c5c59b8b710d6a0bec369931121dd425620b855109ae01dc9878a2d098a140c84a882b0ffa283c3698f6f1445154622a8550a12b146c7b6841b0aa2288a26bc41700ee148422b8551212a144497884c724422c5c59b86b505f63fac09f86d31fde2ddc435886d17621c4426b881906c60d94845d08b16b948860c49095882e115c2a885132442119c03b930f116a283c26285030da6288c4fd86b51fde432c43584251992289c84a8523077618fc38084fd2512404c0b4816700ca12d4043802e8aa3210c09c8f1f21fa48b42b58550a5eb01dc978c189169549d687d8008a45b132c289846710860d3404892f5026e0eac2568ed503d140567db9015075542565078f831465105e03b841724ea4c3c5aa8b67245a2dc42ee8b370da61304359851121de05ac84a522d882e01dc93a8b6709821acc232930f0a22148459b813f0da648b422c8091099a1fcc2ce86dd12e621ac19f881906c60eaa916c6d316ce13045aa922d169549d620b80772516062451492751f73283c35980910da63ee2945c189144949d628184c5145249d4511441780ee4c549878b55162e0bec35a84170eda2dc4931887d1106201466487fd166e3e0c7f786df16ee12449658b5d08420edc93283f715ee18741918eea882f01dc98a8b170d6a4c3c17d851109962d54492892908ce148459b813f0da64c64435886d19922ec47c1928b0e222ddc04584d70a4a023c80284171032131c5a5845925e23f0220bc92512520d8c20b8b5d06ca44bc5a5441788a218fc20b931b81c2495a98cc6b5099624944948fef0dbe131c2ce8b4b1076023c22c81371f760ec41ba9256a62b01dc26281890a0628944fd86b5262a28b421b851b10561ff47f78a0ea62b1ad426588b9116a140c2628a0f0da63fbc865886b0862107c6648a23144e3e0c048931514654c5e802802ea62b401493452f1a5924bc2989c6b51fdd4c462ef80b501150d161a28010a59312cc25185b12591) (q (ReplayFast.packedGroup 6 0xd9e265846709163b5c842815706ae12c47e141c180220d4458b8079098e07045b386bb06ce3fbc59b436780222d9c58b82bd90da3be47d78a2a8383008422b801106a224944948079098e0dfc20b85170a42132c8028b37027e0d9c09c81c1024202b45bb802f0636038415e8b5c86cf4014056815686a30d9c1a880790022482421e81891452283c4fd84ff0d764c1a1b3c35100f2105c010851700221484265900506ce04e41b48189117222d41c0844b077643ec8334381898e14845078a2d144e04fc369859f06ca1b9c479882b099e3db21b4c43d24110d9e80284cb0a2e3edc76b8f2b091604f4355833906ce0e0428288b506d24bac0ab4381898e432c28d86d31056206c59c4369898e283c5168a270da6167c1b2909d099e23ca1b3c4cb09160ce420d843d037e24ac9098156837f10f40df4351831201e426380110a42283c4fd813f0da60d44514846509fe1aec1c0888486a3004401084570242105c507813f116a02cc056908900f2131c1bf8521099640140e0802f1466038418d8a27057b0d943e841758b3e19e203cc021002205d403c809108aa0d4458b8b3716ce1aec2608fef10da3be47d782bc86a3008403c8455012205d4008818905790d0e2158b46857b133429089fb141e28a451586bb027e1b4c26084ff20b21fcc097859d202905d60108011082e132c0ba80790122485c22a8f1f069a1aac1d5833706e22494495890d123222d426286d30856141484e4175804244ec03c4101831222d203cc01126162d2a010c01100f22d5403c802100222c5c5158b3716ce1b4c1a84059895605147b3402180f200445aa805900f20084263837f082e004426585151246249c5158b71166e0564287859f086604fc36986e5143e21ac3ca888d0ffe217c3e6817515ee04045bb831b07ea147c3a582bd09b61bcc378836906ce0d0c40f87a7236504064928929020105d636984c70b3e1b9443587cd027e0c5c0ba82bd046a0924967405980f20084263837f082e0044265851514562cdc0ac813f0da601645bb831b0df61e4c435878d1fde1aac7808f29009a0e4c09785510e7d1e4e2638cc280b3004403c84171456056459b892512520084263837f0996145437a80590ec22b3c9268ff50d5604bc39e8fef10da1e3c2a846b985ee455a2a8c2e922ad016637a84cb0a2a016203cc01125161e5c03c8021002249ec2a8407980224a2c26584170a2a008400884310a021e5c3f4818924c2131428d882b0ffa209c66487cd0f2628cc50788b711660c6c645813f1fde1d2c15e84dd09b61bcc3788a1f0d7216140ba8079103e092442a47e9898a140401084310a36004420b882b03121bd43fe84cb0a2a0dfc2628a0f0da63fbc7b786ab145a1d84567479780224c32080cfbd1e1501663b08871159d0086008802100b22d545bb8b1714561b443cb801100b22d54515850f02b200845bb86d11696133404889251252105c0b784670a2a40149158b37027e0c6c37d8cbf0ed62dc43fa886b0ff6040424887e910762d74291844f1ece3a848eb83289077187c82d886e8fd313340488925125210845ae852320063d9c0a280e103b23e62080c5151fde1b9435592cb1e021cdc5ae833f0ba64b7a02cc0210022244494581890a0205bc02c8101002249842628a2d086e146c41587fd201d0406266809108b243247e085b12122027441d8f391ec242dc08086910af6097c0f2436b8d7643da02cc011251600441b581890a0249842628a2d086e146c413882b0f9a33243fe8a33141e27ec45b88b3027e0c6c42b8c8b1fde147c15e874b0de61bc435c8059236616143f44fc78d563fba1b5c4170a2a48ac048900506d53e0e2809298922300449854021802224445aa8b4b162e28ac59b86d300421e5e5b38351898204c48504021802205bc20b8b5514563e0c5b88b3702b2024428a900506a248ac7e3813f0a4a475c57b83170f2e2d740709037028a0ad41e080209f8f249449492889223004448880912615244648880112515244600889111fb23f9c0c48011145a10dc7fb812f1f8e28a27fbc4c50a0210dc28d882b0ffa00444648ff70da6403e4fd888514513fde41587fd10523be45878b350d762e5c8a086de9fcf2c445978b4d16921b4c35d915c9fb30044488930b0312401420b85152456132c28084c5002228b445c8a0f116a10dc369851b104e20ac40287fd0dca16748018a2724ca27948eb92889f8f3fc44fd4fbf886e49c2488c501098a004420b816f1f0624444878b11165e1b4c7df8b49214204c45114fbf8ec21bd428a84cb159e1aac88b841b21953e0e910922c9da71bd43b091531fee3cec7694cc38f26332428f81750e960d8c1b280c50c3a20c45ae4c9b8b3a19ca3fac793199205d43a580c50c3a187c9688b5c83f300240fc802e8eb71bd43b08cc28bb73b5406042918dea1d848a9829089b31aac56c43378a2e11540498f1f069a1b041d685a9208a2b5a148c75b0eb10a3e1dd90fa83831bd43b08fbe837f10945af415f8ae63d3a0abc4cb210a122c1ab802e819b00cc2b081b08023061c19b8417019a063c0088a6914de1b4418a8f7110d621dc3e68cc90fca1d2c7c1861d0c3e188452a89ef01ce07bc1338a19037a04fc15e4011811e131c53488d3119e23444668a05143204fc369830d1ee221ac43b87cd0fca) (ReplayFast.packedGroup 6 0x44fc85f4fd39e9a3f4a872c46d21c94ab61d38462901b2034173508d8a2e423294cc50925314aae35087b0a54f139c2e847d38dee1f4c86752a1813a3b3a79bc0951e6d3d9e01a8f66a53b18cc2e85299897e11da120cda719c609046e55293829e07141d7428f8a260a3a946c151029612e2371c1310a161b8a89cc5150dea44e2945c5690cf6184a944c2c3058a0912793c24100ae3c9c06787850f5549fe1f18cbc8e8301243a0527b8ada415a8f4c8210c59469e2658f00836f160c1c680350abe3fd478d85e1234d00e601c81b6a353160c02b91a88fdb1fb42f34123824647a203ac7f10f0201d2913c583244d49ae0218acaa4cb181489e50d78a2a403a1a4c56706922b4656881989917435c6455261a04212e2928c36508520ff2813c629204d454e8a9920ea2af136c8ab51878daa4912443c4c5084a221c8c388051016209c447851b09a640ea443c4c50da2136c2688886a49b1b4492247478d661b443a35245a2fa18a44138805199241068209222a47b145c307913ca1af203c40290249ef33de44374b4182ca13f240dc64f21ae206a59cc51509f9286e59c8a1b032a2d0291dc3131f0548de2e483c4a45b0f8c8a54f678ab63d9a914c1650e020c94171452b8bb23cfc79385310a55489e0e391a50b414886368874aa42f1b4462650b3862618a436890b28c2315a430852138a260d341f75209864e03d43af84f709f6106425a8182a4071b448eb51e18a121acc7c340778e0e01da8ebc6bb2585475604f80ba9033160c2dc87c68a3b069c0d282e6827f0d9409f44d5828605ea09fc51d0da604fc7f7886b100a206426a92a6814f029c07d4853828a214a02cc14100b147463688884a38705dc9564d478882167c71b436f9a8e431c1b78dca9a8f356c6c082051a8d462e0178009251945d611b862ca2b7050c80d4989900a332443784970e89258e4b18988a0931bac82450bd82ca42f28abc49707fd40be8178552a17b0c8477749a184ea42f24b1c9a1032a258a8a9cfc3104d450674d8d85041237b289ec6fb060a1cf2896c5ff0aa500fe01f8588a24f02bc05b802e89bf107c8a884df104d1f1e3e3852aa23f4a742478f2907d6132482b51178ea6098432b510988d211ac27884f32405396e2b6835e9aeb0f246b6c389068d34b60ff86149a4b15b49504d1da0360ca2682c0b919fb027c0bd4cfb969610a45ae418d956e06544e0418599f647340c2818d12b506160c28189131533ee67d91d1238625ba67dd1cf13650a8e1518e5b1a3a0ab414f8d2485470a8c67d8d83055235b267dc2a1055e35d2151ccfb19fa0a8c6824d1d9cb634741538d2c9cb70ac415582a51cb5431633191d4a0c300d483080728f6f1eb43db81c7000e07b256dc63f1ef62b6a85cc4cd03d200bc04183aa82c303942288160a16f190c34950af80b6442a852c14501ba05ea851c091099a144c1a6884308aa48ac1d58137015a07a2850c42124752e1e5a48195170d397672e90a11a0e0a846bb50a185560a7c6934e5d9b0a34bc1528e5ca13b32ec1c68e84a12315dc82b50898ad61b1a840c6670cda3b2241dc421107541d6210923ca0cf13fc2808505148d41868f08198a0bf1674372505b8b3a31362628c4ca0b31ad4369912ca08b1ad48965037864a05948278eeb096e2fe40c150158ab60e34000918b068d2af6262859f1eda2af436e488391061ff4840501388da119c09d4eb39d6639143328e3e9d6719a43338eb2a01f132c09c926a82c3050c576817b024205847c54f978a2a454c7cb87369fef155c2c1838f0cd6168a7fac55b1e360d1c3f587a69fdb44f48ba814903053f9e42a8c369f8720146648fc29fb3015c11a81c69fa716641be44df8a3a140426f4fcb862641f27e1c3fd07f6125c8204fc1896a05ea7cec6430f193e663a58f7907fd1d5e38087569ed327ec58b8189150d3d9e1c683469e7308649484f2b80c201940a884b8975f124c5d74f158b9e07f2785c18f01153a860499244998712f48574473897a11ca65fc45925910f661ec92aa991712fc9134acf899a48da493c1612189248e2179074869f1d841a7491188ce456a486c515159d23ce0a39126916f1304852481ba0be1d721c9c3bd0ba10af61dd86fb240a180c224881b07261cfc2bb82bc91670c8c3ba48718dd61c4a42ac46d08d60a721a1c64f0f1906fe1a181bf16990d0e21e834290371c1431a87ff8a460eec22492fb20251fd61068d928fd3113c78a45ab8b561fa23f9c04725c51fa62d285528fa303148c3479788d23f4a3cac42d168d19ce2cf86728f27180c22983ee8f1b039c373c44b0cf30eec20a45518c1e1cfa290c6bb1fdd11ce27f847288cb0724923441787763fb2147c4670a460eec2249183051d0fd62918f9c86af0d5c24543938a460eec22491830cb217fc2f981c087033a343858eb881db03b493f43698fd621021b3c3230c8d0d4635d92e8857b148c8c181c0851f460483041c18aa63c1c7b44159877611247e5407986ee20c2010c6bb02b100460478079098e00441a88b1700422d9c35d8b37057a3fba0accfaf1df221b436f402180f20084008835103822dc42cf8b17124a24a420b85170a4240145158159166e04fc3698f7110da1e3c37d8367025e04e44928929098e02d4056808b005e0bdc0b684cf11e60d945ae844b051d))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c1bf8c0b880e046c2304bf5975a2fdc35f8bf518012fde5d6803315821e843bf929f1766046c6058c0117ee3fd4960c68321c53fd66008bad17eb00cc56087990bb22fd46034bf7824607fc5fb4c0b80662b043d0877f253e2ecc3d188230f3217642ae91bd180e097c5f780550b063c6c03982770b452fee087807297ef0f1c1f1894317f92fd657181d917dd2b8e11b91c6958f044c9884ac1824607fc76885650aba30240d68c0090a3162c56a46bf88ce4b02299c38d1fe906c623584670d9506b62358467243d048e2338bf117ee048c6048c0b0e4e1b22091cbf1035a083c601853308ce3d845fe92e90aca2fdc0d88799109249a45dd847102462c545fa832f057e2fea0d6c1ad0a670a9c42a8bf4835b49a40d68c0103c6492a0d6c56517e206b43d188230eee1e7c4288c0b17ee2b044ee872b1806119c33685e90bde14c429983c70b461afc1bf834120d22ff2560c46715821af435a8ae295832b1c3598ac097ef2fdc106833101152b5623584690ad22b52974c46700763d845fe52d3812602fa960c37f071a0e3c5fe92ed17fd4a7e029810700e54a7623380491cb649fc1bf8bff2517044c0005269808a404a463c235118d496601e846908da02749804445893a4a7a16fc34705be1112926c585236e48b6714862c9f0b14dc29c8652970b10fc2218b84897f12fc7c24c71899a025463852258db21b5c300440b8a46129c20584fca43f15ac365521b86fe2b2a16bc2d72435240e1c3894291ff1acc97448ad920623fc0ca88ac84bf027408d840700c6097a1b3c70106cd3fd601a8ff4a02b00d480a42bd8a2e0af2890c5092241250e01d8942a4331bfc94e4465810211921a4c03b069135d62af8d74923b140448e434b8ace0d2a49ac2051269048e1548122a42b16fc9455209823648b28fcc119258100e62b18038a1131a74844509fa43e006a054c0a9213d3c560548f14a2d7486400d41578a26055a897d21524d13c662728f18857b486415e451f8da2147a890c4c124492436265890c8a43130429047938a2e1e4a878c093225d412628a92d2869700ec1a54faf8cee45ac9074efd8286021c8884ecd807a2b226efc03d014247e24a1c56721e2066249ec0491ec20fac8908aca927715847684935845e02648ed492185923bf248ac2a5055236721abc51306ad23866ef8d0691bb15848cc47ed8abe1fb41a548d9899a02340aa48c782160a043e08f310f523b442968fd891070ac4728454b953e2a5c3598a9c8a8b0c4c82443f98c9e48220b8c5052499006e0b8801b264e24a20b8c01b02de061c92c402d8022061200dc02d1106050c00d852711b2231c19e84691252253c36892bd1f4e497c48183090976132c26689070c52250c49d888f0e8e202c4a59025127900b643388828037220c00d88670a4e050c265925e804714543cb401ba642219c46c88c70036152c2a7802d0052151429e802307f21d9c362933311c2065446e81710d66245411486290cb63b3248ac4a52669241e31483130e95238646388d910ce0fe4999854f0a7a1b143b39321094a152c2a28921126a1acc91a865b11fe18a476643f991b21314463833d08d237dc1fc89151172248494a88291df23ebc48343f9867a11a46fb932110ce23841fc88d90da2231c91d84a5032a4cd691a88aca667238449c532190ce149c990532fa65e3cba998d051265f12dc7b9532989fe1aec8654883914a4ca447847718d661b444418770a65b0bd463b532b8c3e1d2a49ecdf71279124e20f85010926125c28d906d10dd45c6062915a931303147e147458a020edc8b889890e8a209c249851aa2e714041db86eb22e5410636a861f20814ca60ca88e8a64f06244a3c18f1171236646c8947032a24c26f5c82f229d375e0c989629aa737ac6eb820d1aa535366f28dd1041a3532992c19112c54c8e3698f6ea643050c92f50298cda0cca6cfc0e309a922fe6f68e21040a3a6a1fcc195117d091e20e83b706ca409412383f89283114c3039212848f092411e82471b3d248e21784c70b3e0d9449146af8d5e07aa12fc25f01f5247625e902891c3065447047978df61e5a463c941123a0654463531f8996122a3cbc52702ca1e5a799c5b70ac217a47999198a63b17148ce463196ca188c57e462f8c5e14c43185319895e12a42e782cd09f949de28a8f008c03180493b531582224c461c780008ab315641c68038a61f0f8c05d492392460e52986cc992613042c63752f58d7a330a4e5c19b0b0a0a624e4c51707e90ff64ef808b07fa0c3c4e543fd9392275c4e58ffd138e215c310888f1016456c06280e513a610ac1fe83fb0922136c26890aaa2a710ac30f915293934bd44ee89d713b2050c45388a913922754043930789962bb40b28ed7214a3e6a4e4c9c913b6277c28b808b0d7613fc45388a908ae3f544e386d1098a0c4c90186e1025e21ac7ed8cc9139e1d2c81d92450c3a1ba44e981650ffd4bd697a89daa5f70c647c152f5a5ea272a97cc17b09f23cb297ac6d313ae277c4e88ffd138e0c647c189d325e303948ad52eb911e202c81252d182624b424d0c44113414b7e32b8e4ea5a3142c90149a186262682967c4f907dd4b2e83781e4916f1aec36988b693bb27740454ae78daa48ea4eec9dd032a2b9a964c32701c6440295ec14324694ac636a874aa27f) (ReplayFast.packedGroup 6 0x2740904b0588a24a0a57fcb07160a2e4c3108afe960f2c1c5d24b058c52187c58252fb8daa4bea9acc4f709f20b829abc4e509ee1cea3b1c65d0ec544b651c888714a53f560ca8f9983122a5a58ac54d005d285e58a8a47142e28a495e8fd4942f285c514819714c227b4514827512c6063c4dd915b10ce0394533876b0cae18847274a1793da28a450b8f9914ce219c7eac18f13753e660cb86d50616258c22b8a63098a063c4dd915b018a039452989070c52221c859888d147216743fe84cd01220ec41b184a71f320ed45018df7262629925a4c4571fa92c56523818916922c526ebc5f322592d260ca92bd152d2c5658a8505032a2d22638c2091c952d2659a8af5152e2da45b58b4926ad2db618291de96931b4c262831910ae188444690b10ffa106c21e842b0dca2d245ad859d18e12c566eb8195152e2c545b68b6b028613147f58f7316dd375e0ca8af5152e375c9abc86716dd375e2828dd716d62cd436981650a4e1bec28b915b01ca2d6c9228b49099a02d487890c9094e1d029aaca8110ad4d4e84d8d50a6a318a47e1534f88563f0a7e4d007044d2e2e0568fc896a712d40c04a4796a6291c0ca8b8aa2ff02448bf4fd381520b5a568cfd30b321b6a205c2cf059a02a427e40a780ca129c27e840b014d0d2e568834a968314c40f646a78a4e0a7442a86a7168118ee14e82a280f318ec03c48af920a24240ca88aea69b00f4090534b9be23e2c0905349a1f60eec9804fc181ca114420a883109f23f029a3d33322b14d163698c4ca133132c0a7803e9bab132c23391190bb535366a69099040e375284cd0991af91d563aa93438d3a1b6a707c0a10fdd2fa62578ed497cf0ac47074bd5976e2f4c1548be697732f545dc82a917d14d0694890bf0e714cfe11a8f6303654cf649e83aca603004c00e80c0a1d701542c190eaa5bb32641038c8ca50f0b9427c93010011431e37d82e49be30cf49804dbd9be236f41168da49be308ac1198df08c5b14b4297862ca13335341018d609bab37941008e169aa34a1c6a892dd1c41354684c82031ad5350e19d833d0822006a1b7c36f1baa350c10182111aa1350e6b2820b1a8537561b790c704263752993c0a1264d12fe28384bea6771a4c2c58696a673145437b86c10e754c0619d930100354cde321801b24154cd63029130a3ef009c8fb5333804a005c0604e279c4e33e2993c03d01814c8611a8da09673119c59c53119bb6083c6ff530b9aae37346b5530188a2104a976c01f002604ea6aec4cb253935266a48d5c9a0b00f47668d04a5d3131428d52a58776460a94ec515111244fc93b448f8a2a123a780d13f1e01373610082051b3135766e68d5c85ff005c09582fe9c4f33dc1028d029bdf009400b80b89b9b389c1048dcc9b9300546e44d499a92361c1008dee9a9308146a44d178af23d4a685c2091a2d33de6858d09041e33da325c64b0db222ca37ec6fd0d3a1d7a869c2dd21a60b8a8efc6fb0aa3145c2a851bf898a3fba8bfc4cd20053dfe36884c52196134c7bf50ab861e42aa88bc70105cd44562cf84410ced443e00889bc9f1b07f478a816909f911e635d88851f1a11e2883c1250275424e76a87ee9fff40e40c14953832a065c4a94ff584b2016c203811d1f8b029407d459b80e2166c8e34f5f8a6e477a630d30b1521316628983f4873315b41cc85b29813006c32a91070ca108862ba82211ebd301e8a48cba89cf13dc273917e8dff1bf437f8ee7221d300e0d181a504c930060c48a9c97ff050c8528ffe97fb06245ba4bf597ea28140c789ae97eb06540c38a8897e326bc0ca8a88956f061c55b4bef80ee26f25e5cf8b02a92ade0ca8ab6978b0a5c6dd4bbb8aea4452077c32101dd2ece11e8284975b2f14630847118b111a60d2846b08d217147e24ad58b7e15c43918612958f101c3429116909f19fc8c246bf8462424a0afc231237d00de01b8bcb03ba00dc5e581df02bd15662ea884f108a463c2d1415f98022fc45d680371796057c023821f0d7e42a493481bb217e22240e88c03177615546048bfd17de19b42ac858306d2168a560c65d25491e2e57182370525057e27a84f308d611b414e82e48073119c253849d075e0ec41f1906e806f00dc56a8bba806f2fd46008ac7006e00e45d98bf115821e642ec815f0367160c7ec403980723024563846b08ce3fd4365415f83ae2fba091c04302bd00e63c5812303fe00dc5fa8c010aba0ac40d987a10baa2b1c6038bfd00720e1c08f8bfe980f2b1c091846908da4a745f781a300ba495a3c5c12303fe00dc5fa8c010aba0ac40d9878b17fa301c5f7929d97ea30042c18ac700861e8c41187990bb2119c5f88fd917663fd41af837f07421e7c3388bfe9feb14fc92c4c0783ae2b1a3cfc55d0b06168a3c5c2b108ce11c44b18467024607fc01b8bf5180215740d9879f0f1604d40c88b1497eb078c5634ad5829e2b1e5f88bad00662b043cc87a30bb2208c5fa8bff158e301c5718bef03b230042ae838f23792b1e5d68bf517fe00cc56087a10efe2b545638c0095ab2eb45fa8bff022600cc56087a10efe119c2c58ff515aa068c00c8bef00aa01cc1bf83891cb62ff27facbad17ea2ffc0198ac10f421dfc2ea8c031aea4a745fe4bf5975a00cc56087a10efe2fd45d98bf780a6041c0384bf5975a2fdc35f8c0117ea)) (q (ReplayFast.packedGroup 6 0x21f447b88f9158625d42858aed011e42944a78ae090fb06443b886fb08f605943688143060a481443e82751212142c76d901b018a242c576808f25e2429400d894f17222bfc3148907016a223c523880b20e20edc1ff8b8706c61334878490b818a0c1437d81650e86050c29389a312c6181423384cb0a2a13f40538ee9076a12e436091550eaa1a4420d91c3133a18a481e8906921305940a1897f12162c9c576808f25e2429405a8b23129e2c848388909163d21f60c887710df60594182920526ee1d0c0a1887d05da05ac4bf890b15da023c97890a51646253c3148b2521aa02d49b48909899a205a43ec1432036031437d8165060a481423d86d115a20ccc3ee88051992455c43e8aed011e4bc4852801b1646253c2858b9090fb0c140b2814308f625fc4d1899d0a160af40b1896321ae02ea3b8c47b0ee22bbc5758b0d0d6a2e323b8c47b26ee05943688143203603145cd887d0ee2269c595894912962bb404790a50a16253c5d04771828611ec28886eb0ee2499c592897f1212242c5d1caed011e42944a74b9b900a33248ab901f17364bc44d340ef82ca03ba4d4c0e9108518ae0e38e290c55253e0439316929b09b413c897a922302fc28989108ddf3f6c09b81e8856b119c15a924f09711bb60ca8867032226a40a1901b01ba253c376403f807e0552376c47b129a30d40a18aed165a142c5d184cb010e3e6c37f44958fc21ff43ef8bb10fba1f3435a926726261c3c36f86ef0dda131c24a85570b0640ca957c4570c061a42949c61f269d482e9059024a3af0c3c99549cb825e4b0a3d6c9cb0f59420e957812088ef130435984769f970c247d34f179e2e3fba285c50b0262475a568c2751f960c4c7f1451f861e131c1b284670d561b047f7886b100a147c5cf9025027a031430e8ad1210549fe84b82e28e8b107c3a252138b9a484a8bac049261d44962c291749e3313e478c4d439a864492566c70515991d562c98754a18714dc86147718ee211ea3a3c4c10e8d494e9b592528a7b0cec29e440f84b2103a92fc70126d9383e10d8e0e9d9b00cc8054ad582323b3233ec67d15a935d601a8d7486af132c1ab524d809249fa31cc6390c6618fc00d8552a44b107477a41f991ea07e2897c4c9225d484e98c81fc896305449494059896201628e1c52323853c662788f188b2349a42c84f2781323c9a8d4c55d23511f4e3e98738a41708f45cf507f9daa41fa8efcf0724164bca89fc167001244340e4826aa1730fcc124924c89b31ff426c508384ce3f4c1355077a0421472838c62925d6241a3e2c7010646445c3e282e09fab18a47ea502f8c06114c5e5921289cf41dc273908b0b5a1b049054ab78c6a07dc1e0494588a202d414780b326920022202c405097111ee0ca9371156e4df43a1847b0996149c0a1816515da1bfc92f90a5010e04dc017819512892f2e1df8843069a114c09b90b88eaf18fc2288757244a1a4a5cfc3b7205d11ee23d8b9e8a9f050c5768bca89cf145422b86031f56139c99d86f7210514f629e854f20e144e63b091388dff050c76b46478dfe191a86ac76b25bd40d60fd8ba88ba317441c984e510d321a4794502f883a40d21abc13906ad2ea616e90d505c52e9e28983930c1a44fa5ccc62325fd2d4e129865a81eb0c8407a8b5308252e36288932c8a3b0594190851d01dd2e2679d8ee6881f01942078fc496873c1c81740e9826e04e40744b298c524bac8c444938c52124c91d4b1582862bb429381650df64bc485284fd162a0f12585c13702592b96209801a9127006c8864817811e43c486485b1259511ee0ca8ab716524dcc5d58b0b0626205c5d482ed026208a428581911f4e26940a18d1d16864bc406286d526aa2e645d38629120e222c44788931df2202c3f2833304da2b941828b89067e11ec23a86ab0922477c9bf83fe9713432405a8b89204a2e323ffc5170ffd2c2e0ca8b0b257a2ada9bfc3b717194df69b9819517554b9626692e4a6f70c4c18a8a84a6f30c3c18a8a8ea6ef0c4c1878aeea0e34cdc19e9071003525de189830f12ed4da65758b230c524da28abc3130c52241c8ab9188a6eb0f5c05f4a8186662a044835355862609d49aa8332975f03d47fd481785ea142c35e8baf102511de40b8476a6e7219c55b5371832226929b7c5171dba0d641f751ad8b622c02306c60d2359414682893710db23c329adcee305390fe619383f901ea4dba3aec75d26b61d7a9b8c3251dd54dbe25b8180a6db0c940b282e6a6d706540c388ec86fb0f5c1f284fc8283007c0a0837ca5970ecc965536996462c7c6458b20a6bf150c9af4ee78c9e006c773536789d205ea9afc5490ca91b9e07286e690b3039442c53258a3240e2928c623244503c60b180f1005d2e76303869095ff2bfc5b4cb69032a2e727eac0cb24a12bfe57f8b6b96d62e7e0ca8b9e95ff3f540ca8fd5264a3f549af8b0304ea061c559915b10ce03943b5865715fe393a9b2c6d11f954d8606e806aa6bf3f549af819526c14d8e182870106463bbc0b381f8a6c34af4559535f830e3f529adc6f50ed92e961828ba49fab3f545b78b67142e13148a7882719924d6c57a885716694d6e95e935a9fab2d9c4338fd4a6bb0c94880535b9faa2d9a941c5d91e35451e05980089f9300445b543c1878217425d2cfc91dd12e4e8a38226960f) (ReplayFast.packedGroup 6 0x27bc13a8a2a91e318542e28d5091df25741a0896291db08bc6f6487f90fe499a475c37f08b9227e8f08962913b06cc6dd487d812643242d8910490e3101c83d4863968a2ddc18d8b36900725947108803021e301a401ce2112ca042c67847fb8bb23d523efc0cb144d1f1684e8e948f1f1e3c30f862113d51ae60088a2e8193043408986b8818f031c06489ea8f2326dc4da834113751e3e53a89f70c4629720b6c22b045e08c40b64755937a00b453546ed8a1a21c235ccc0719e116267138cf70402342a28fc1ff208d14460ff80be88f7132c23bc8891e010bb618c901c81e311ec01f80f108ca050c01f8b1716e64b445b3808708ed03c607881ff017e00fc1768a990a2200445b9451185da0612273c44b077649d41fa42ed88f60bb401f8b1716ce4b445b942ed86ae0bb423bc03f125224940a1930685db03c426582ed0a4e07fc37d891085db00fc176846588ca2a62176c47b007e2dd42888b1705da2d9c098847716e50bb601f8b75162e24a4492847b09ce0bb477e44e781e211ec01f83570996050c29381ff16ea2c5c4888ac909f6060c176c30905d91376093915888f700fc5bb423f847e372a078c03f01e211965b9802d82de00b2204c46720fd003e6408ccd054e003a1a7c34f0c42187c579434f96be18a457c42919e0e49fa078c291007e022c54c803f16e62ddc3688b1701e2142c5b340f182ca149c37d8b390a2a132c233803f217a2bdc182814316ee2cdc18c80f116e21dac310873b1cf23a7432b8755081212e2078c03f16e62cdc85e8af70632059429386fb1672145418281431252249417886ab201e406c1a78b4b11922f2c09b92ab01e202a4172434f8286406c28a900f099605943688929124a0dfc26386e110d633243a5862916ba0af419bc0f1026e162217ac6290846032c91c4291852200fc95e8a9885db06445b94291807e2dd457b8b17166e2ddc2888319203a222c5d888fb0d6a2dca0c8c6b5032106561f191a6832314447c341878a4e3ffa0b6ce9d178a33c201fc195030e064437d803f08f62a2414886d10a162acc26582ed02da23c4476874326f2061417a8ab50ed60cdc53f929d04f638847158c2d1ad60b041a78ddb0e6231c219bc1030a2a23c4476830503de02d489e93391bda2aa42fc857f039636ec79390a119e2039c55642f582da00fc1488a8905da06440c2808f151e4de423d86d10a162acc28a84cb08ce23c4476874305ea29fc94e900524862ab426e833708ca180c3918aa91fba315428f8aa488cb38341b791f504aa0b5c7e983d702410cde26582f5253a1bec232833689bb490c556851511e223b493b8f29067e0134097910d0242106c22b8aa90a1e3bd43fd880319921e448688c9288cb145426587270e62139c6e69119018202846068dd4866f132c17a929d0df60ccc3ee8cc92442187419b834f185a30a45e88c170e560a9c15f82c11a890cde35587270e62465497e42f5811e1bec28a830503de0bc499a90490d8206d499b9005221a07441334191807e2a241488ab9151e0bb423d85110d6a31da0b6c291007e4dec547874306520bd423d8a8511e223b43688a8905da142c9aa8ab3156a132c28a816d14fe09b43b88333155a1f743ef8cc90f1e324c26e819112e225147098e2b15521c9c7f286b882db145437d8a8f150a4d5455a87070e860ca49bd88f111da23bc47581ff060a181417890491cee384c35586c104e62ea44b881f70aa6169c73a816d111a1ff456c84c7154a0dcc878416d992605b491042f588f60a4401f8ab90a220bd463b86b515110a460c3829105da00fc5444291830e119401f8abb032225c41488a8908f62a3c36988f111da142c55986f50646192c91886ed0a4a0cdc1a746ed8d861b0439390350aa50d3e28a84cb08ce023c93b8f29009a04dc886812107c6424a19bc51509960c8c37a8f11016a07bc777830502ce2ea42f6853b24ee3ca4026886302963a849b14291807e2a1423d8a8f0da62a2419b8275156a0a442858ab2866f00fc547803f15122a14185847b0da61bd429288f111da142c1998ab30fc2119c28a87fd05222ad47b88aa5066e48ac2ed808f200a0c147108e131dfe227a148c51511e223b43b09139052249941a782bf1da6422c92d87ee892b38441528d6a88cb0644376818708f6125401f88ed11e22a244b88a8f0da6142c4658ab3094612dc25986d71dae021c09b87b1221a1f142328008892b149401f847b030e23b44788a8912e22ae45428a8f0a221b4c2858ab3092a09d41368ab514fe023c80280b5155221f4556889d154a32fc44fcb0924ad22762638f7710d62014905487d88a24c6c841449586161ad447688ef11d60ccc78b87df098e2ec455290a315524b9c24a46eda3da00fe0ca803e85e30c143028ee8807f4af401f416d8de207aa01fc6ed10fa05949bb82f108f61b443a18143007e2bb497888ad214a05b43b8890115d6142c47c477184da2a020b6c47b164624fc28588f7172100fe23d816526ee0bc43688143129a0ccc3ee87df19921e3c81d84dd09a606443b8897b12fe227c44e8ad1120e142c4d1899d12c60a3c265851502da04bc464803e90fb21f437648ad803603946f8909e90fb05940c8847b0da2050c43e88ad12022bac4bd850b15da429447ccb0311ef023c4a7487d88f605940c886d10286))) (q (q (ReplayFast.packedGroup 6 0x426c47689e6817b078c03c409380f2000c05e805e80f301e4854800280f332ec03c809302be0dfc6c281ab1d2a0eb4024816d03fe22046a8416d820605b476641ab82be3884001805f0ad206ac0ff8d5123ee4ccc9808e65014217140178615009243220d5c37f1b0a00cc2d8883f050e3a1419c8349233206ac2b28e9f038a39740d386a10b5217e4899434982061e843bf807300aa025a143c103033205b63d0877f0001057e1bf80031c423614019811b19e24a7c3bc877b0f0217643cd882302be3a542ae8ecd036646f40ff88031aa1057e6c2924d0f3a3a140ff81988127024c7468cbb1c42000c02f8901146a10dc92e8a3d02be1a54321909b02da279a0afc0931d1a32ec480805f146a10dc51e925d1c42361403c8103000619ec74e815f1aa242d484d415f8006201c74289cf0332057c830409380f2024c001409783b236ea049c10319763614403811b1d0a33c402980931d2a427441881ff20c1024e02988071d0a38846c286890f3a116c0ff821d07e206646f68799013208bc8ee40799c4232ec001805f017e07fc03c837f01263a34064895f083e10dc4b0896706e216c499e40939b0a38841d38e950f663b3203cce211976000c02f80791d1a0324480895c80f332ec1d383b91d29000e0018079023e3a6c7108e8d0cde017c0f186971496024c2188a3c80f3000c01e805f017e02ec0508079044d000e7108e9b00be32ec1a481af008e37b445f85b9012e0a1c746866f00063a542ab838f129216f60e88dba80073a6c710805f19760d240d78ded117e011c04b82871d1a19bc08181d51b7601541158971050a0dfc3e087bd0efa3cfc039800323b50a1e08185b9023633c40298935013208bc3da8785019e063c8d0409780be02ec04b809d19e2041c0298935045e257c3da8f3f0f0a1ef406880cf07e2107c0b78e8d08be19748e78286869332ec7108e9b1b0a00cc10788dd0f421dfc1a481030b7a040c485837f000116f608d8cf100a601c21a4ccbb1d3638846c2820f11ba1e8c41187a10efe175401980bf044e028405d80491d0a35d474683491d3a16f474a866d213a1e7c94f8dbb04be33c22dec6832582118c678837f253d0d2665d820f11ba1e8c41187990bb215845718dbb03b23a5484e8908833b19c499f40bd9b0a388401e85d30836047c1a4928f017a37b46a88097013a21046788e9d045e19fc83184630c2e45941bf819c8693047c20d85d303fe08746f688411d3a19fc871846319e20dfc1d0822f01320676742819d0692250c3cc84ff241e3cfc41481ed0fb616f41e7484191e23a542ae88f706fe0e848de8e8510821e6c0ce48f7846223c474a866708ba49ac1f88e851dca48cc0ce48f18d124ab244eccbb1d0a4274422c0350ab64a7c87391bc907f15a474685b10c2a418c2e18e9d210e19a44a648319b0a157465d80531c4200cc742909d253e41843bc87811aa2176441181b3237a200e6dd88391d391e766c28e210ad21a24926861520c63a142e28e9d0ace37b46a8879d233505b60b68dec82bf1e64003821d1e7e057c6f647b38aba00cc3d087a30efe208c94f91bd19e220c474e43b99b0a157465d8e210066118c33f8e9d100e3a1484e91bd107e210442285d90f361dfc0cc929f03fe3544678931d15c636ea1d3cd851c4215a434483a703fe23c21d3d24d1d0a159c344846306fe106c01985d323320d244a187990f4213fc90785d91e7e1dfc414929f0fb633c41e7883107723a740af8ae31bda36ec128909a80f33a6c71083a71d1a19bc01e92e31bda22fc2dc807906fe078474a8557129223da03cc3a71d1a01e40f08696874f388401e8e9b023e4b8c6f688bf0f660dfc1d3894b1d2a33c43368099021623ea3d9c03d023e4b8c6f68e211d36118c22e880319e2078449a8e950f661ea40e9889c80f301e421c8b8492e33d144808e85006a46346ba494d95ba107c56f494b9d363a542ab8e210cda011c04e811b017a085c6f685b9129236ec12f8e9d0d1e46f42c0823108be20fc1f891e8929308ac2c185a310461eda4a2cae31c52449249fc1071765242e7108e8d12024a2a484c65f237523ee47d82850f821ef40068f3f03da14bc29885a291f708ac47bc1d31b7520c633f90e2900707848a2407980f210dc4cb470983fe3b3203cc99b087a265202fc80300be024c47b880300be116446788d300f216c486486951ec215cc024893d0b7e0dcc1ba85531e0e002499c8619043a495c14d82e480f323dc40191ad00bf23dc4678a4911a6200c51d8709023e046401e8e8d24aa01e447d8acb1d0a0e1c74a85690cf63c1c4188d4300be4ccc10e860105364a1a47dce8d1d361a5c1e488fa8e1328ec47b8cbb12023a3438486891d2a4274403c57320ad1c2665d8e211d361c2448489d7117e083c0d78d848e133a6c524880311ee28ec65d89011d1a114452a83b71d2a1a3c84e838d0c3a415c848902522ca3a7c4038a6d0e1249f2484c803147623dc4808e8d023633c471086831d3a08f44f781df226124061c783891d2a23ee93d8e8491ef200c47d88f71d1a024c48048f791ee3882480c8fb14d238844678a4911a6200c3378671084219a474d8e9514aa3a742b4858b230a418c2fc80b1267213347c448fb94d238845248803147610cc74688f7823623dc7fd89bd11f3004453548f794d2) (ReplayFast.packedGroup 6 0x107637d8f8c82bf088c04e904a80bf2d2c20e8b5c801b00340e88d851d3638841078647001a017c0af829700a201746788cbb020e1e8202fc003007e361474d8e21041e022c2b086471d3a198c02f8b7103de2be411e8cf1032606e44c68033023232ea02fce9b1c423a743318d85041e1584001803f001a1a3c0ed8cbb0066017a356c7c11e62466a323c00d03a23a6c6f68003007e3614104822701150e0e34e926c8507062454d41098b2e094c41a40f781ee042464c401380264832006c00d03ba00341418e951d3638843368003007e36ec6c2820f0116089c3568cf102321ed434b8ff50d1d00361418e951d3638843368557000600fc6dd8cbb03ca01540238383042e200c0d7934102060f1c99f8cf117f21a3c74e892d0bd62dec11b85b7074e00347f4922687073a6c710866d000600fc6f688bf0456191a141ce211d360a0c32e86630cde3a7474681df249a3a142c58e21000600fc6dd8e9b1b0a083c01d808b044e21c44638cf08507077c74d8dbb1c420a0c6788003007e3614107808b044e0e0c0f18cba870715841078003007e00cc1c181b91d3a044c12c8e8d0d061e8a141c28303be3612141c235000600fc107856105061f043df8f310f5220dc8cc81991fb232ec742918f078e0e92124c2490b6e0e9a41ec23710633d8c57148238aae3fdc2dc903e903f0d3479148038142085c79a436986d24c323f8c03f0312135454d41098212385a1b4c369020a338a3dac7810bd6065c0c98a2c8f670dfc23147a38b16101c78647a18066479446e479f92f200fc4aa479d93e200fc57c478192ce00fc4c643838cc60e0a356c2351eb606ca2b2c5331d0909062b282408c8f3d6c78d40b983fe02e2315c12d1f1517be27492ce8bd72dc401f8a688bd32bdc01f89ee8bcf018c7e245d58776465a2dec5bd1cfa0e3c65845bd870e0e2465a45bb84ae191a084c10919c5168e72a8d7d054a34aa2d0c52724c1161e10b915e8acb1594670822b19bd1596117932081ef03dc659810d18dd15662e5859716a5126e4d680c712a90ee638385e8874f1614315438b81f20e2c7ab4005821e00121c5c06101f10e0e57182371eb50da608793088693083c7474339822a3a22186c23723650ae63cd87bf02160a12143c5810b0a36da119ca57084a29a20e9c37f06b9070e1c6884483370e3c2ae8ecd220646f20b6c37f071249ec73f40f78226041c67540c9820603da05fc585245a471a05ec1a51e0d01e6083828480bf043c0dc400d8336197c2c085b72366489c3d38837103e1ab42f34003817e003403c8e8d00be38840018d85017a3a5433880c903fe354441c8bf907d6426c6dd8cf11d0a08a41c391a8801b01e4746805f001a000c0b681dd03fe3a7471083c718a231546c28d5107d63a1401d856703863a541c3834706d246f20e1c3ed07ba0b5c84d81db15aa09aa0b6c0791d1a388474e866900be003400180c902da3a540e18ded0b760fac74281d3070e156c4a48dba838701e474e80c902da1a5402f8e8d1c4219a410c89d882db078400640c980f23a3402f8003078e361405e8e9507d6240c742407980f2017e02f80bf83ba003202fcd851c4202f402f86971d363a34337820f001a000c1e380c91b7602fc678811902d906ae2dc822b211e1eda0b6c11512cd057e2cb8253039d03260eb800c817f19bc086823523220a1441e918e817b078c006405f9d3638846c2820f0ac2003400183c707c63a1401d81e31d2a19b449d834b0f4611bc3bb8823231e17bc2d087070d661b2474f400d9c42000c65d800d00be01e4746809b82260fac74280350712077c74a86710ab643ac2de409384ba302203cc3e70005017e74d800d1976017c0ff88bf01263a3403c915f107208a46dd81df1d2a3c6c8d28ff680f33a744448078812732ec00183c707c63a1403c8e9d22be20e41148dbb0a66077c74a40799d0a157c65d8003078e077c74a909d1ece0da4484405f9d36388403c8e8d0cde024c02f89d88127388465d80791d1a044c74d866f000602d44b3805f80be1a5a03cce9b001a32ec7108003078e0f8c742855f03be3a54336909d0ab23d9a02fc1df001b32ec001800d1c42361401983c707ce0fac7468e850226159c1c48943068e07fc6a887f10f024a7c0398cf100aa4c746dd400d80060f1c7108e9b1b0a15841078cbb006624ec3d18777218a3a743cd87bf0f4217546288c55001a3a3433781131aea17ac1428e850b7208a41f483db1bda457c16b80b51cf2259c11980970d2d003600183c71c423a6c6c28561041e32ec019893b0f461ddc8628e9d0f361efc3d085d50f321e0c79f85d9189e314c20d83e31d0a0d1c7b3837f07160e0c74a800d00be302c678810700a624d46f6883922be36ec11482571fb2070c1408e790b0e0ae4186849b019e0354405809b07ed017e00183c71c423a6c6c28561041e00cc49d87a30eee431474e87a10baa0f8c7428f671d2a162c006877f044e21c45fb8cf0801b197434185eb0b6e3a72001c093017a003403c800304464b4c02f409380f200340018223023e02fa006ce2101263a340648d8500f2000c8a48cf1017a3a542ae867100be0dfc96981ff043a37b41178099050a1f043de800d1e7e2d042d1405f9c423a3474a867100f24524678800300be49ac7428387146a28f492e86950c86)) (q (ReplayFast.packedGroup 6 0xfc0678fa702d60c247e746159f4e0c2430a49bb9eea2c624a0d2f113252446218917a86ab00fc57a803f166a285c97d8b5a867b13344aa84531e3e0cf41aa894112211bbe4dd8962810f050c04384cb15da1bbc87849bb807e25f42858980936b10dc215891921462d424d3c03f1626142c599400d888600324d1c42d16bd0ece0ec83b322560ebc0269012933b00bc0f493609337039497c4997a41e3bec66149958cbe38ea4bfc1f521a525462338c58915b13147f5489b915a226a223c325265e111c914450984ee25421abc65d0a110cf619e835692ab45ac4aa48f3807e3e4219dc33b11e525ee19d912882bf046c0af49098aae2422382c705156d179e12885e6900f0fac40349758a822e9a4b8cc03227d1e5e3cb8b148ba314e42e8496f8a6e4dba17fc02505fd259e01f910e86af0d5c5e5495586ae40ba0a0c46d028111e62608478901b1c1440640a7895a029a29ec53d169125460659302929b148c7ce84d708a22c1407384a709ca13dc9a685da929710f49a2493d8da621c249dc79d15fa2bd48a98af2926b4af44f7492991a600fc494492d966e00fc50c490b938a00fc5504903831e26aa10cc3e90e81033e3758fa70612086430a8193111628bc0678a28920326cc0168a2e843308644c748fb84c21a4247bca99007e26f2478cb83007e29ea45ec03f031e2712080c10111c9227e0c48a2e913b069c0d2925e90ff10ac3118fae90e310f42cf8c4c9063062454f481b945e1f4e535818f13811ed65f78a2a8f53483c2158a588e43039c40d450b8da6142a384c32322691bb653b803f16fd1afe52d803f16c51ab65bd803f14e518c654f803f1385185680f901d167516ee1368fe28b6744348414597922600fc45e4585952e00fc4dd456592de00fc4a84531952200fc4da452f930600fc4ae452d8a72446a284c34f0c6102960528251233d118e0b382e6819f2ec4067444797f2440220ec03f062a0c3c4d843d58bba1bb2149c323222d08be37586d110fe3dda10cc89f1321071e18a89ac819f142496c40c393e629e43148a58813701dc4d540978a121acc2608f94812700cc1c791e31d99003621b89848007388465d810f0126388465d8003007e003404b8e8d019e3a54338809b11e2026c04b8e8d1c42033c74a86711976000c01f81d11b0a35443d4409b801a033c04b8e8d1c423a543388003007e32ec1c78b4d075a15cc0498dbb03ca23ec74e809b0116030c10c8dec819f07640068569012e3a340498e211976000c01f8dbb11f63a7404d808b018608746f640c380aa000c01f800d04560a040e387c10a5a3cc48cd82231b09025e0498e21000600fc006809715a63a740618e950cce2dc44c681891536038c0728143069e3dcc5be40c38126025c06782510185033e04b81d5012600345698e9d1c4232ec001803f1bda354411886bf0502046c1f380070f821df423140978126388465d800d1b76015404b8e9503ca160c06780a522de086466783c707c208a42b240cf800600fc6f6822b038e07fc04e811b1e69025e65d8dbb00aa00345dd80931c42000c01f80971d3a161411b81c703fe033c2e283e70c29033e0ef8d50812f16fc2c584070caa1944438811b1131024e7108cbb000600fc00680971d2a024c7468671071e2dc45a683ad07d624f45ab837124e1024e04b8e951c4232ec678810700a6000c01f800d01263a74333823d113a2dc4144857307c21f043de8f310f061c246f680990312033a049c293197633c4006892d0b2e00342df8e21020e014c6f6852f045e15d448583f10ca2024c32a4293812e3a547108cbb19e2041c0298003007e00346dd8bbb046a4cfc0ce85830cce3a340e38e9d03fe23dc831409799e2388465d8003007e00342b480971d3a08f414981d50a5e17141ea8e8d0cd20fcc57c8b5f03de19e430a43d5801a14bc2e2856907ce087430a42939c4233c474e823d001a15a465d810700a6000c01f8c5518a236ec8db88310b0a1eac74681c70efe1e140ff87b50526171478986150a2e0f543d0841c852700346f6809907ce0a4a04bc447012d14be6c28e21020e000c01f8ded1aa208bc8d082810a5e1ab2223c58b001a16fc2b48e21197633c4083805318aa31442d9833b0a62069449a8553242a1c843e986f70a2e3b7c7c684470b761942298c00d1c42000c01f8ded120608d40e38531234116ce710858b001a15a465d89010b6524d610e800c925b094c84d47098e120032478d31d11e207fc3d48d848e1317148b786150e123612485ce21000600fc0068ded013203443c187bd0502240e8548d50852703441f8845a838f0a4c0e3490186fe08d40838003007e00341cf87b51d0a1de43bd877f006a17643f587c31fb20a0429681ff068e0f1c39048fb822608dc418409b9c4200340ff8bf920c6026c6a8446388c60dfc1cf8e85006a2fea47bc3c707c21592418c66910611ed61bf839f253e00d4742463b802e011431d45bd8b7a1ed2478c219263923b601f8a3c919f09b4830405f80be10c420f8b468127165c0d1864f01251e8e3d188ce90e3193c1308c08908b2de401f8a709083046485745bb8c9e006c0d285ba907f2dcc01f8a6a8f6b3a1c659838d1cf51ea62ae803303711e8e01f892486770cec19e8ae4883b171420e47a185ae09aa323c6030c0a22022b0c0a11f01) (q (ReplayFast.packedGroup 6 0x281245cc2f701e1204640888fe914b0c4c80f401b914a00fc49888a5007e006c47448a5803622944a388d2912f0c4c81d401b9252006c00688b9032e4bc444b48e9805a23a24d4c5891a8a0aa46aa495399460e3471849038986453245fc2131ad522a66ac8d69055233e2453c9a9117e376c1058e4a9103085c10f82dc87fb0874440409b82e63c9a045c09b007e022a04dc09b135647ac045409b9f96275c4ed808b0136240c04d89dd0df60ff478589ab13760c940b289d91f5a1d844e38fed1c5640dc6de409b8116229c4ef88670135229e04589531152229c0c789ab257a204c4e38a19136926ee4a9842b086e10f44e989d11ed6273a1fec08b07fa277c0c7886713550ff61fe808a9207292c4a943fd920626ec1fe89d514890ff63a183fd12a5292e1fe8902948b140c9374a1986261d1a4eac4c513b5254e4eb8953011526ee36889da936b022c01f89d492a325444aa49a9917e080c1088dfe934f17ac2f08998934b45044d28d990416355a4d2c207042637fa4cccb55007e2922495c03f1489182e28a860a91ab24ac01f88d4932b10bc2148b4c9323069484b498f831e27ea4c4ca9d1307472451749819d66393c76286711d7525fe10d906492fb25e471b8e410cc2390a4bcc9790cd619947234979932a38e24aaceb10cd219bc75f49518cce19c475a4941801a03c218ec9e514660c744d946bd893609a2359c6b30d7a282249dc4570d2e16b47a9493988ce144c05992f68fab1f541b7489388ae2e720fac31d13dd064617d819082d305a40fa90c68ce7144c8d3449b81ce224a065c43d0ce5031e24d80c7019626e23fbc5150fed247e27984ed0b1e3f82489ca0d001a2cb2487c95f001a2662482c969001a269247ec31905e91d163a28ab0915b19ac70c4187a6b2061c16e436d810a4a5a148c36d1e0e002401782e105360a4244dc6bd2531226621f917a910f0ba407848178e02002417147d18a02432a3cbcca7021631d2377c4ff21951a9628193448c2b145484c4547882610541bb88348813132c28a8408877f27bc3108a688767282c504874714190db60b4802512fd0d3e35287b0868f13147fc428f85f603c2014c029003a0054012828e866f35e41528e52851f23d48c54187a1360fba07fc4311899033e21e8a1e8057145c1b6400d801a00fc015819302863dcc4a0402b8326006c015800d028600fc7b98937132100ae433800d007e1852011c1930ed6003401f8b7d132625048ad92bd16ca195c1ab842b02363aea006c193001a00ac07f8505007e033c0118187078e0efc14792e5130d0a3e97d8980830f061c1df8984830f255489d8898804714549158023099a0a3c1a38337010e04dc4bc898f1e523bb436886ab130e107c86540cf8e8600fc0678933120a22b4497400d832600ac23380ff02ca1d0c0a185270a0a00fc1d982290a8e1bec28a8b39069e0f1c3b583bf131a263c0068621098a1b4450c83090302061c75d840308bd0efe28a922b08ce02448028796869f00fc3a1889b0ed60d3c4c2891310250d3e0b285270df62ce43a1803f10863c7c4a883bd077e48f48608657069e022c0fe8d9b1c0608047274547876608a401580ff0e8600fc06789330ed2151c2a688991256194c97889b506ae3aec48c845522e6244a1d9c02b01fe13343a18505007e0a3c49c85152456008c19b83c7068e04dc7ed8f291302263c4c686ab0daa00348654347851e05940a18bff01de25e219bc023051e204c4bc898513523fea147d2bd11f900ae0c980ff0e8600fc1a380190056226409d8fda81ff064c3a18143007e03fc1d98baf25e2226c44c8939068e406c01f92f102ca226414785150996050c80783368767050c282803f00360ecc37d86ef003200ac48c890f0a3a10948be915b11fa209c06293508ddf0ecc37d801b02ca1d0c2938505007e0d1c59c8813131e0ed44c189870da245f4922882712f220143e88ffa87671d0c01f80cf1232243c499842506ca3e9c8ad92bd0dd60c24062902711f903fe01f80ff25e2260c4c6897d13010d563b58eba81ff1d0c0a18505007e006c0df83b30df603fc00c802b1232243c495851d22fa456c1ab8989104d03fe1aa83b3007e06fc3a186fb0996119c00d81430a4e1dac40980ff13062634230898f258a4aca1d9c03f037e1d0c0a18505019e2464487892b126645f455f882686ab1d0c01f83471232247c495917122a50d1e49c835525e20d1a1aac03f0dde263a1a3c887099a0dfc282803f1f4e4af47ed809106120d5409784bd0766205c3b5834f0cae3364000877b0fd624ec36a90b10e96222c77c84751986158c01a8ed924e20d1a49dc03f16764b4458743b38a4e050c0488165214a4af47ed84cd0766456c062803f016a21f43b5834f0cae24ec6e28c671bee3c54701822b1c9d221e282803f22b63e9c95e80c506120d544dd89a7110e2c442858b2e9433003431090b093772cec5b08b4f230e2bea4bec03f0a0a3db441388051992410442b8987175e1e7a49cc193019f00fc067897d12722646409899292fb4af4067803f1136204c4c78991098a3fac4be481382ca050c5d140cfa57a00fc067861597022dbc59f850b1639033e01f80cf007e0d5430a86ed1636142c59e4615807e18544458ef917621bac01f84bd102626ea067d2f1132200fc978898f12c6) (ReplayFast.packedGroup 6 0x43aa530cd1b1c220aa472849f193e2237a52bd0b715dd286e46f899913e306240c78a2490632dd4006883093af460422883bb21f6460c29189df127124c617482eb16c5235646a8a2d0bd6008c14148d5807e29a42f5818f137e29c44988a750f02235450d92bd13e2295c44687fd0a42204c53041ff83fe2b7a223c1ff088d002e0ff800a914707fc451488183fe275a045c881011505a60b4808a8c17182c04547f78fee022a4c8c9910115224e449808a927707fc49d447783fe11da3eac1ff0fa90a46148808a9703436c0454abb9576022a5bfcb93011500a6014808a843307fc10c4b7d83fe41524a6c1ff12992dee0ff8fb28b6716cc0454b7983fe4c9a009c1ff002515860ff856096e307fc9ba487d83fe21f223dc1ff08f52dbe0ff8d5c8e0b1c1404542f185e2022a55bcab701151d5e3ab808a8c1b18340454b6d83fe333a5b4cba501152d8e876808a8bb707fc2ed4b5b83fe40aa5a9c1ff268d2d260ff9332968b07fc8fb4b4383fe4c025a0c1ff1ebd2cfe0ff90928f9307fc3e44b3d83fe345a59dc1ff1e692cd60ff8f8c95ab07fc56a4b2f83fe37ba17fc1ff05fd2cb60ff8d048cfb07fc33e4b2b83fe377a593c1ff24251806300808a964b07fc98e474183fe1d02444c1ff11112c8e966808a964348f40454b1f83fe40da58ec1ff1e292c660ff90be962b44c40454b119e22022a479c1ff11e52c3e86e808a961b07fc9484b0983fe433a581c1ff251d2a16542808a95fb472c0454afb83fe457a57cc1ff23392bd60ff8bf8959307fc5644aef83fe4472575c1ff21812ba60ff8fdc95cb07fc7dd461b83fe186a3f7c1ff0fdd20e60ff88388b9b07fc2e645f98bf2022a2fdc5fb0115088e111808a836b06d404541bb83fe06ea112c2250115087e10f808a860b0c140454217842e022a10dc21b0115087610e808a816f02dc0454215842a022a0f9c1f3011507de0fb808a83e307c404540af815e022a2fac5f50115181e303808a8c2f07fc30b461983fe1862060c1ff018107f60ff81fc8c2707fc309430783fe0c1a0f7c1ef011502ae055808a816302c404545518aa2022a307c60f01150ed61da84f71f9a0f3a570cb6914c102d605a808a94eb2df401f8a7495bf411c9348dc90a263b5256ec30f21e52b6e56e8adb153600342f54add807e2b6e56d8a7510ce26fa534c03f14d12b6e3a1876a94af1b5401f890725e2295a56bccfd005d29a60cb8a6895a700dc569820304022f5a569cc13040e2f3a0dbcdb1195e39cc73a81b71ced2b465698ad11c812b4e10182111bf52b461058dd2959702cc53f4ac39d1235f41078e168037006c7f9491f8036247a49cc01b12712afe00d90768fef006c3fb499180362642148c01b052103b600d80ec9577006c893402b803600aa075c01b01d5267600d899c9027006c40945b3803616ca05ec01b0179139e00d84e68b43006c2d0494f8036253a55cc01b16852ade00d908292eb006c4ba4971803625c22a7c01b0a9d1d5e00d8756956b006c8ef496f803625ba074c01b01d1147600d851c8c1b006c3064ab38036451a558c01b1bad03be00d80ee9557006c77e4601803618020b0c01b02c11f9e00d87e6951f006c8104059803601621b3c01b06cd07e600d81f89517006c7cb4a8980362b6a2d5c01b0b55070600d81c082af006c0ab4a858036495a38ac01b0e292a0600d904c8013006c0044a7f8036444253bc01b1e05296e00d8ad68c8b006c3224a5180363f82525c01b1f15286600d8f7a940f006c79e49df80363c1a351c01b0d45211e00d884693bb006c78449db80363b722fcc01b0bf1154e00d8552805f006c017489d971e227452849d9917229aa4ebc53f2609205e00d88168693275c6bf83491c31275e4eb820d042639024ebcd950422358a4eac20318f5274e00d8b8a93a3082c6e749cf841608446e849c79b06365c1088d688c57006c0a7862a93771cac3b442f985f20bac51849ab97fa18c22f2c6310bca237e549803f136d06fe0df8b4b16ba109c5b848d7831e161245ad0f5053a497a426cc19109a2ef2458ce051a1a11c46fa48af969600fc51d48aba1ea0afc7a848a3809613a40b3847702752276006818915551816302808a8b7716ec080c7a30202225600688b4820316ec08087a2845f140c262822e8b7716ec45787a3007e06940d388db112a26ac46f489585de140c01f88b118ee1ad446b45bb937600fc3d181a5034e235c4518197112a4bc4461889d11be1b440b292bd1f4e431c455830905d20c1448385bb011526ee0c787a2936b00fc45149af834a069c4d5d25f24a5263e01f88d6922b42ec04548e1807e237a1b7c91511c1089e113836e92f32db4045494792622c9a47ec6d511f924c6503800d1516062450349298036069483948ff807e23fc58b424793c200fc5744089803622bc469892913f2278450489fb031e131436989af02862bb44a78a0309fe24c49a2851b104e20146648089128e281c978845908ae28044fe824713fd251e4fd8a09031e26bc9b288671225022600d859d03ca27ec4578121011242a407291111402241c4898947140e09d44bc8f431c7d251e3b086969263106c09080e5140210ac212841f140e27f44ff80b510f924a601f88ff801a3da2474c8e9007e3da2474c98f135d234e4698b1686df0dbc04548d3807e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48ec48389ff111e02d43dd826d049609340f381bd011e02243b34163807e058c9988a0c82c700fc0b189470622025c66389ff02ca27e450486d3140a21946cf92f113c248ec5004311862221fc3644311807e282c04b887f14061acc74f832d10ce0c4243fc8650b76204a432c03f17f5216e36a91d682c700fc502803f02c6219c506444b897a13fc907887f1052167477c92ee884f216c4328805105e49442688f6c82c700fc2258957257a27840a189f90b76215c4478891101620bc0b18a0115ce10ac4ff901b241e03145018427214627f20b1c143007e266c502816313f9112e01f844a97f7255c225c1971409058e0b185bb007e065c481895713fe039422583bb124e43ec059802e8b9314e42e44bef807e476245ac3251169031e08180c6863b071c18e463b808e18ea2adc0350ab51b3606f911285f30bdc17c4427884e1b3200cc53b0031068e0d18bee8e0b17d43824169860a05a20afc04702bd069e0d386a10aa525d6023822307d603024b7c54d12e906ae10281aa85ff11b417f478f8f1e235200cc01912dd2fe602480b8946f2d1c01f8a36969f4b7463e47df8fbe279258dc03f05fa0bdc58d4a3f969e00fc51f4bcf97f22f3c5f0821117ad2fe65fc820d0426308a5fccc43041e304a543ccbb19b61c2c66b481193662a742c28021150d0ece408901e86230ecc50141c7807e0c440e389f686230c44189890a97ef2fdc71c4bf197f22fec5f88c7c97f7083c1088c7e97f3328c641820d196d2fde1098d6097e3084c64c4bef813a018c01747a580aa1e945714be780120b925e8ca2f17972dcc5d28c0093d300fc4f44bc5983e308427e4bb389aa06125d4c6211743242c2c2841d0dcd2cde5d08b3e83ff07fc288498b966e0034507495b931600344ad4ba7880248da5d2cb73001a28ba5d1cba31c1d0a0e006828297470b3416782448e6f1cdc7d48ba18a2a2d4a5cecb9d0cd219bc7644b9d9d72198c75d4869899621a25cdce4d1bb2090c6d64b939b4608dc7004b91829605442cc4b8f829e07925c6cc29054e30425c5c47f0d912a8e218841f154522a64548a6994d2343c1538d1894d30a945f349ef94d227ba5c2c0970e621cac1b74b759aae34341588e0496c70afc87a829c95bf04a416482bf02f9220e6b588831a352abe09889c0955b018c8954aa7812e2a9c7f34aa99ad639441538e10954f2fac1538c68954b10cc5a54a7d807e285c5b34a7b97da0d2c62d49a398722fb41538c6a892b125468d436f86de35dc4d18e7094d329a46c482a91add29a615882a51cbd27be68f8cff054e34c24ddcea51b160ac4699498d931a36446b882a91a0126364c68e67054a34d24d3cd931a6e0a9473449a38562349a4c6c2a7056234824c1c983131610ec2f54983887210dc4c6497d9226268c4c64955944e09ac4dc48b3943222ca42cc65d086e10ac49588589227244c5ae842f1315244e221842b130d23e60df803f16e921667df842b16a11fc654c8a9508562a6a3b8c1bf04d61dc42f58aa7084a2aba3b8c7f10ee2109c55247f1887a10ac5514771955a09ac5ae4749955209ac5aa46e7951a26cc2858a9c8c4309ac00889828c3f269c4f885e111aa151c82782c30fe226fc2e3c26b1459151e422802d15b515166f082a71c090dde34389ba860704dc01743019b8e35041538dae84d7063c01f88f92399091e13382c104d5025e4698097048e0c0400689fa848f05bc4744097812e00fc504409791d200fc1238a0b0b760ba44338913032e025c4ab88131405091e1818143007e065c4ab837712261b4417492f114020c1476d92bd06121dc4123437790ce0c0e0c7830197e22a1a0c1c303007e0c0207ac5750c25008e4068b348017051c0058023089603941dd885921f612d41bb80f50ca6171c9b38a688047051c00592bd0cad002e4aa814711aa002c01f802316ee060c44386211d3a0bf405a41838c3a187c3738b5c8017051c46a800b0c3a1b9c7fe878e823b0c3c496400b9ffa051c46a8955001627dc5378a3304ea047422583bb1e5a290c21e8e3e823b23544fb827525bd002e310814711aa25545c2811d1456050c0058657144e10ac0c18ebb09861154511400b9456235422580e50cf20eec2a38f2d1f0a288c05a843d060e002c93941838a061bac215851b14fa209a08ec621028e25540d08165028623544f785030306203c4138f6d214a05ec57680c501ca195c53d854516c628e475d811d129d151622a90a312fa3aea0c1c6eb19921d242a2830903060314072929313d527be51589ef214e195a4f7c8d5170e27ba53dd153146e3f6c09792f5140118867fe8955170a051c56f8a3114f623544fa82750c4202d47278f851ec92e1e13a8e4e970b2e1405a423b8abe08ea5c2c9550df62cf48548fa89707059419090d896eb2d8c52a842714752d8e21e842b146d25f62158a5292ab051c3b5495192fa254433689548b9315041de8a80828f06840a38457015a1722577c7670d251726493934a828f051c1f685c895bf00fc0068b74828f02d42e484e908ae3d9429c856f028e1a4253ac5cb0cb5172685485c91277115c0ef86908b9342a42e48a7509f202d40a3c0e501c603740d0893b13a63d940a3853702fa1d4c32d4a7588ae02d4538c88907dd172606e85c90b8e29a629390e50342274a2adc55b071a) (ReplayFast.packedGroup 6 0x4b435d84ff147e280c52c924513e504b6465912d14cd036618284b7096612bc251841d01b204bc59b83c7025a49dc3a082cd05863522096c88703d103662dd809713de0b0c160832909fa04b413380d909ae037c4e983c4883b41e40908045083a09ac4318011113d10762dd809712162e8420e813713662a3424d831917dd1bf631087450b0912de25784b709460c140ff8154835b3d240d687270d921a8434e876d0ece1a3434085250dfa3cbc1618b0b0996061418385bb150a051425c8065156d0dae1b589c0929704948ac475197122eda173c75114320b9c27c9218814f029c0bd493d84360e4c76745d193220b1c79d43c191ee10dc46f41418ba20f040a0813a910f008450b888690f300fc5e547ed8b6e1fb21b5c097138a23dc1b58584804311bc04b803f00422e9443c48cb96d6298a2d7c56d0ad616742d685af0ed61db439691a7119622de3b5891d09fe22dc2e388671279171e2e38ada927b24f413589b10a62252c4e0493d941e28bc49e8a22923b025c43388f704d628ac0108b7291972bfc52f8a2910ce235a45bc097007e00841238879a39220423a2c097030a18840f4803f0dcd1c7e01f89f504ea29ca384c54b15262a4454b891d15311ae65ac803f149919f633e8d21055635c233ec2a1053e340217ccb1b05f221fa32cc27b1225190e7a88abe8c3f13f450082b1178d16ce43381848963254446a44898ae2087433e88b286cf0d9c25884888a6b099c131cf4304c5147612a82590eb912c639185bb01de2bac11380a10fde12c436186c11dce2eb2258c0ef008a16ec97684dd0646002486c436781de12241b3848509610d9e37a85bb0e7a15c41b344b18a2e2d4a244d2ab16210e2e53582b5832e2412149c097141e2e9451588b71451091e04b803f15fe2e94285898a83d3063413586b8831b025c47b8585138222dc4d840ef83d2372495e814f01de0c1457580970d5604bc934804509ba2d4c28f9107048e0ad4149862111ee242c2c290f7031a1b9a15ac7270e620c1438f82c123de0df40908af50a6a23545ce8e4b1c9e198471f424781de1c9c123908b08ae096409041e981de1c9c39887330b761b0c09c81370d82052c0a783050e3e0ad412381e8856b02840fd802f0a3e154c0e480df10f107a623392bd030a126c09082b5129e2fa40f442b58d9a47fc5a182c306f907a60c28467129e274c76a861f18c903be36483d3171616ec0a58137027203bc1c583070eda061405a80ab150a16cc24481e908b6148c3849343056907a62dd81e909611226750848887171b2423383d3060e089410f81ef0716190428e9343257a1aac18388cb044a087c3b3838b0d2e1874321841b030a02d43108a1b11ee242c3188f7f0dd61d1228ec63d008a16ec341856b0d92277c09b814b0a3a16cc0c2438b808a16ec95586590716126c08d81250d260a4c3b3465984d20c8c3b38bd70d1d0e2e9558045013a4a841c5868f0ece0a4c5c7816703450e2e56683c7171616ec2b590890d921ebc459846f090a19643b381d914f60994190838a848f1c7c398872717a61a3c349824717ae046c5454bd783b2099a545c5bb0d1e169c0ec8a8b04ce0e4c95042478e4e1cc45e9868f0d261c7c9348dc925da45640928bd71d9e1ffc1be852701f2091a5ebc11b048f07641234bd38e4e1cc438f85bb0c7a18dc545814f060a45640928dc909ba2d4c28f82e708ae0984090402385820b1c166802296bf09f413d89f8968f06840d2822695870f9c30b499595862fdc108820d1b1d23b60df88f9071223b23acc99516be11045a345bf9dd61d642df8a188fcf1cfc39d87e70ed503b60769285005d1f8e0cb87e29783011c5be4bbf99b63ab403a8ec6976f06940fd88b2975b2b34459496b86f6491a3f1c96b0fc625b25d5c4e5254d269638082db0ece2692377c6d10ddd1e5667d843f0f292dee73782a91a79264e6f08d0d055238123a5c74b13252b9e3a5896c94e33a3c2998e7e941b02840604a09941228345df82ab17a52836150829f176d282e70a8c991c3214cc6d349338b9616fc11348db91b600fc4994a09985e2f5c1528bc080b7016c01747e3807e1f8c044474b93f200fc50480970e9625ac3f1c22f12d11d2e504818f0aca050c91a803f12b20c3c36a83050df628240c7856502ca0ba43a1879f04da4d5419988d50fba1f8c664882f0e96241c30e89610ffe257c48192e50a5d28263a1888712c9020e2ab8583035500e60ef8a0911122824233906f00720684236808315752826253849d03ba077c1d7484d975a08144264a0584e2156a025d24b0096404a255c4f5095606140bd8b2d2496027428f4a0394f200345d54a0197d62fb427e49ff93fe28d421f895e93ff10e4218895c93ab2d3c10689d493fb2fac1068c2a93f70a8c18849d593aa31f24fcc95b030919965868a70840f19c43328d531c3a081c6b349e18e32176a4dec72907da185a0fac887137a07d45374957a1ea03ac53b4075871a3d9c01a8074928f03942a483c481e70de40798412894b1284252806a91ff33740828c7c90ff02244fd423f847e384a432c0a116f51eee1f385108623022447f89fa849b107c800424b9eca35420dec0a92246089a0b1c5c51a5902265fa8165007e27e44338a0d061e1b540b18a0510ca367c978915b214a278450080c50c52)) (q (ReplayFast.packedGroup 6 0x8c473682a51a7508c615882a71a4507d66cb8d03055235ca096c0cf0e561c6c39687270b76003c04b926903ea30cc76a8b3f0f920f1c0818231059a1d04315812d1b2a0c0c6c64231819e003c393872d0e361cac0fa9269012e30cc3e48103167e0f1c76a80450b760b2c1b3837d068618ac096c231054e39ac0968e6284633b041188ea886cf469c88343439b1a365408185bb078e0fbc27c862b0607405464142cb8e5a49a438d80970e56033c393800f03ea30cc3e480450b762cfc2738ed50e820f8c161816502ce0024883807b0996428c1658c831b2a363c1c782708597051404b872b019e1c9c61985bb001e0b2c3b8934b0d9a0b9e5568b8e859737741538eb684e3188429841f5a4d2056416382c90e8230145f18201184905668d384dc80e701541c680350ab601cc13892830ef1033e38d872d019e12ac59d81850a4e3b52067c72711121cac06781f5091e1c6c3968159048f011c047924b23f6176a0acc103008e22242dd8097078e02b40ac808f03a2188412385850e8a1aec55741f5808e16ec09781f50fde147c0ac8b6f0df905665478158848f3aa47248cd51b8228142994231a02a33520facb6f1b9105667b9800a825b405465640cf91121cac38d872d0e4e003c62f8ec118ba3a9c2b18f651daa14ec59d80cf18be317459b810303ba07446688dbf00aa22247538035078e317462f815100e2228c3bd837d0fd635b475740cf9d4e3b0404b848f1a7211c41548e6b057e2d8c7208ea3065e3f2454b40778da600fc03b876112ce13140c789bf019e14c421e8f6f10e221ac43b84cf0a0213fc3f289b70b0a132c0ac89ad068626e41b28f7d025a04f419f8ed706ce49da0acc275061607d419940cf807e01dc3b08967031e26fc26286d30e0216ec04884cd02b226b413a830b0462161428a90a3019e0f0446f8501229e45749a288290d5616743ed92770e7e400c19f85d3049a26e2118c18f098a1b4c01f86bb22ba3c5c4db81f585d602d20acc6d30fd226e42158159265216120acc42b099a131436985bb2146237c280914f22ba0edc41486ab0fb649dc19f83cc80ef00fc03b8011138501de36985bb007e0bbc35a807703d226fc47b9045098a140c8df90ef10da21d477c882f03ea14c42188425136e26e44eb815911ae128425a889b025e3b5a0fac5bb007e07d44db90a311ae49e423941f58122131401f929507922e5c4dc88d7200a44ba0f4c65d0ed904b62cf84c70721033e3b6872d0e4e469c19f848d025e132c00782e9007e09ac2e389c1136223dc36984c5019e14c48bf90fd025a255446f8501229e20a441987db0fca40a412640cf84d600fc17480cf10e21f842808333136e09ec05a41ad82720c0a0b8c5eb050628b20a0c08f21c103665c982310456370a010cd5f1b1a08146a5400f801e0afc010868703be003c16382cb02821a0434681ad0b5e16ec04b859d10aa07640f185b11f4e099406c87670e5a0c146a4831d03ea071c0f4848d0996446443484e702e204820f4c1891741036601081e3001e1a0406c8774828300843438681001e16bc2dd81850a4e05040f487010ebe215416482c722021b5c36c8a19245e2eac04e8ab922c507a60a0818500421a0400787670e360c1416382c92202004c28887ff221607641324141857e003a06cc34f20f1017e573803f0e9500863b683050eda1cb43b587012382003c2d785bb058e0b2415f85b310aa017c2c58921004207642a985350d9a0a6c4e9903880bf16ec3ba86d70db248bc55c8b488043003c164876b0e021db439691c110aa13f42d9858b1e0a078c20684010241003e010800f0b661daa007c021030a149c34386810d1a008406c81ad03be16bc17488670ece2504396871b15ce16ec04b81e30b4e154c00788a900be49a476a400f822a043c007405f812e22a40ff893c8043017c8e085af004205440a5814124d24b120a0c05f0eda00840ec814b029e1cb40d6859d03d205041b591a71e3e0e7c5728304828304bc2dd8141048e0a4a0f4c12f0ed600fc13585c710ce04b20a0caed201e04dc4ce412d831a23dc4d889c11e3e0f044db85012689008602f876d035a12343b581df012e1674454812d004222dc48e84ff0b8e3f6c1b5826b04ea26c44e089ad268a1fa42158954825b2bfc5708a5f145209d446b92c913d9017e06c81ad03be16bc2dd80970d1a1a04343812d0a4a1c043b083070b62169c43385530ba22eac382839305ce02c44348141131a017c01f826b136e2a8c47b405f92021c2402f81890e9105060a88140825b16bc0ef81ad01b21a3434086870ece1cb438d812d0b7616741828377025e053c0229269160e048406084e702e200fc13581e91382255448588f7026e131424d90b3135905c62dd836b026e3c7c24d89890022242c47b89b3152a2a440b88a8286ef0c1404b859d115212341bb85bb012e167401f826b04da270448588f70b0a26b436886bb09fe16c42d38ab50f2225ca1bbc811005a2f421b5c621102107a601f826b06d504b62dd85a70aa6149c2dd8097060a3e9c1608d451aaa44241c982a9167e162206cc1ad03be16ec04b82e90b3a11ac2a48f3b06ee1d9c3b5872d0e361a3434086a90d9e07640f185b1096e0c1406c8fa71026456c95e92f112820c2416080c51aaa04b44ec86bb14bd04b61748941012e) (ReplayFast.packedGroup 6 0x2eca163c2c502590b06154800f012e061429381431db64cc40b282bf00be2a9c1be90cd022a2aa2154c00f043e2cf485483070a221bec7d442398042003c7028ecb040a394210dc021001e4c2c10d9310829b023c0a6405b807a027402d414d82a608e40a79085030a053401e85bb15be3d445968abb23aa452426a42a7a1ea468a11cc14f001e077404b836f011e0c0a10dc021001e4c2c6e68c708043008410d42218a663b1476186631c89085611c8173065e2a0a077c00f012e31ac50082b11791008610a8021044243e4077897e80432cf416384d704420b040078b3d054e0c1c39890f912fe47bc39982cd058e0284167809709fa0aa41fa83d7078a4b8424a89a7065e008431087f0878b0b1c05082cf0b76003c04b8b1f0c86235405984950cb2269a154c00f012e14441e2872111aa125413d8bd1012e3ff400886e700450a9e18387330e622cf400782c7081615ac34b84d705520a9a205cb3d04421cc416382c121f225fc7de85350e66028416785bb001e025c0d882a70552295c20580b30c862ea49704535801e4afc04b42a99656115c22891fb081508861838221167a003c398873323de119c16782cd0e824c7a110c467167a0b3c0078307058e121439882c1059a47bc40680ef16690856167800f0a6a08542a882a904423ea418342a98aa214d410a8889059e0b1c16085bb001e025c3398fa70ac63ea47d585750b7e0aa453088d5174218845af45638a6a0c1c10a4551835e14d21a8ca25145e0d445144535801e2a9c10d82c7001e025c4d1836f059e0c1c5d1800f0e6d14ce8408e4b0cbe19b472744d7801e025c61b8beb054a2f1a053c0a709710f561ea84cf958a453a25bc5430a7629442a844b387c6012458144af8ae212ba012c025163a17340b384fc895f171430944ab95fe161452f818f145111ce0078b7b012d0aa600780971d4a39841548d32863728cc507831b1365034e0b98a9a800f034c00380d488e31b043618552819f033c09042958b960a52231cdd10416385a20ec203192910362028ad10422082c3358dd0880b101433788ac880b3a1c3368e168803386c74786671d2d0f3603192ba872319ac3388e1a85b70b6c12242139d32271c109820f1c3d0d0e0238a7f15910b9e2918404809716e44a4402192fa244c2f5400f85d2012c00781431ee62502007c0210ece0614007862111ed003e0c28021060e089400782e7068618fc8bb434380421db2173c04b031200fc0108631060e025c54e86b50597131454a8185016a286c94a827190561ff412dcfef1519012e12d802104e21d9c02581848587107c05a8a1a84e30084135c1431ee61d9a12dc25b10ce240212dc0210ecd091e01688f68043008418242318c4206120cac7770f6d033e57a8690814b10dc552404b812e00fc13589b100ee2702011c58504d64252010c0a50042011c16185bb058229fc5b7808f0096008a052c02111120b0c067872b0e5a1c9c04b80a508da119c9348037109a08145de8c270552303c15f8377059502960108f650a76011c161871b0e5a029429388b50016176a052c02105862dbc011c6210b0a008c0978744804700845b782c30c42161447b85bb0e5a011c38d8059012e091c27388c90dce09c401f89b112aa270421280770d761bbc4854021858608c4067872b0e361cb4393800f004249a401180a505920b1c0ac83430e810296010804524d216ec0ca82cd1c1e139c052814f03ca048441c837d08ae2f942928bdf0cbe2352052cad5014a07920cac5bb0042011402c926906862cdc0a781e5032a0b9c09081a304b6118a173d269008a0df41f18366832b05440a78aad225604840ca92ec8047003c393872d0e361cac06782310586008402292690b76149c7fe8a7f1daa0c945478d1d02a20b9a010c0970042149c7fe88ab06ee26a45ea802286ef16ec15f86a7053a440456580a3128d0086246837715aa046c8fd924b20f20e4416482c7057e1d042c48d55004211c41654391812e22a44d4898d05822bd433787750d2223521bbc5bb012e0ddc4d48bd51772028416680230e8218ac2be81210ea20df450d840b0bc2253446a43778b760b2416382bf068616246aa837700f60244165847100421d04834846d13a50b2e2c2826b05950dde6a485890242492c83c837d1daa1d0427e8021174e11c43ba8269038e0b2a1b5c0110a610b0e38d812d058612ac2888013030a0c844e4910b09a90d0e5e6820524010c0e15f812c854f0b0409642318e4e1cac06782310e5a1c6c10782090352025c18182c7006e48046aa87c9054d0c0e10781a9012e0d0c050851f11510a9e15885888463033c1078209012e06a4395871b0e5a1c9c11880970e561c9c1538303019e083c04b872d0e4e003c05082c115f62c9c3ba876b255e1fbc5344303819e083c104872b0e361cb4393800f06060d0c16680a1035216ec04b8a69171a18ac9348e0f03ca0df412881208687025c153c1a91a8a0a9c6aa4303812e06a4118c2c9058e00dc9008d550e820ac40ac8d0883eb2fbc4d6412d9f4e0612067c0cf0e561c6c3968727025a08c404b8d971a062f845f181f505921d0415f848f1b1a361c23882cb065e3592165cb6714523e9c7cc42318e4e1cac0678097025a07d411882b1058e1622118c7270e56025c09680cf03ea0b1c6fe41f583ea))) (q (q (ReplayFast.packedGroup 6 0x9b41978e7704aa0c444f189f300ee0ca2003c00b1d2e19746218c4719de105c02983f3047a01c451b87790efe0e243c188210f8639fc003862f05120fa41ed831505ae39da14fc00b0462023c74d8c43053d0afe00580331d1219747478691071e157487588391b710a7e00580b508ae089c09080e3163a37dc2238766847336e411b87fb15c508c605a800b078e040c444808f1cfe32dc80a802a843f002c74d421b8016111a011c00b15d615c4022821b00461c743978231168234b410f85c517b2176a118c0230e3a2bac11882390a3d0a4e6b0829f1c1108e600580a1013e2f6456982448463008c38e872315d6002c112909b034a02b41f3823108da049461e82448463011424d8a4b024108960058d508047002c10d8aeb00461db46a8421b844a002c575821b1aa1089602286470045087e005846b15a606942e285528437002c3918aeb00462f64569821f07a6086a10fc7230ae215242e085f3167e1214362421b8b76002c39185710c320fb41ee8aeb00462b4c5ec868b008a154c34f869d1daa1f2427e8125005e2e2c429928d00ca0482011c571034a1714257909b0c320f9c1ee802309121d9a011c1a507a62ad405e86c90d3a11ac575847f001630f4050851f034a24e406f80228377002c28a8b39088a11dc5ec41b780161a2c33f8689023e3a147108cf11d2a3a740e18cba829b002c33e85a282732bd4090413380161d9c6a840ef80161da46a8402b8016077c70c802b01de002c85481df1d1e386410288031bcd00ae00581df21523a3c70c82051bce200c0058047037614e40ef90a91d1e08146f380a103fa08a42aa853b0a6e2cf474988890342040c08d811f1ffa33b409985df0bc2198c13d8e9104ae20e40db8173153e2a4c37d802a8267002c4448e7d196a014c1148e8f040a379c19a81d11b6e04cc3e08289065e39d416882571cae3a4434d85b70f5a46da099c00b1cfa32d401a877d00e103be0058047037614e444481df215204cc747820501de379a099c00b2152040c099814d027206360ee8cb68273002c444813900e605460e88db8829b002c85488890272040c10281dd191e01cc0e88da08273002c73f82051bc504ce02381bb0a7222240ef90a901df02840fe81dd001608a409080cf075a16f457a8af904aa25440db832f16990366005856b017a069c17040a78016089c00585110142147c05c89fb00920b4405385ef20120612053c00b01422f3c8fa851f13f614441f28ee905b2002c4d2837c812f002c113405f834a10446a183791251008e42981208043002c4ee82dd02ca0ca200dc4cb22320162007c0d91735002e077805f004602ac2dd80b1151e002c097814d02aa29fc265801a801704e4099802101de059402f8d9f01de008c04b8165060a089402f85bb001e204c7d392f122b61b2415f82c5001618743c7868f03be2aa2005c0ef0a4e017c007809718562aa4727800b2649008609c8133031a086c07781390046025c099818d02ca0c14293805f004216ec0078037029605446cf88131f4e456c55680a705261b2415f82c51b4a09d411b854511aa380c6ab81472649086e0778023012e0594182852700be16ec007814b02a2367c4098fa722b6456436482bf08da2ab4053822b043e0c02053c097014e17a20c6c13901de017c00786ff0996346c149832f1a66006e02f80ef004616ec0078097060a456c45582bf0d92006c0da836e827303bc17489410267219c077c023060a03bc011821b1036025c118875500be05342dd863113621b4c82290050996106c099813905862c1c090895501c200ba099c5bb210a2a12077c0230436206c04b82310eaa089402f8103029a003c2c286bb01de18c43648cdb1d9606344d881330da6411489082c31ca20f241c4855f0cde0b7a10dc03f17a200fc011805f0b76003c04b82e9043600b447b80ef0c621ad47f4890b0eae0b2a10dc21b0b3a008c02f80b5002200fc47b8a9b0a0a0f049a28a8c843700fc011805f012e0ba405a821b060a00b431888f711be2a6c26284cf24c5086e02f8023016a08940078697235a1a3c22880110c3a2a5447b88df152208268128159a0da240a077c30500470564104821b167a008c077800f012e298411c820508e503be10d80ef1eca0aa629d8b490539008e104830704362cf4444848f01de011c5ad8f650a76003c0108097132622c415f935b0045086e0ac821a841305640778b43060e1bec01085bb001e49a40228b3716a6002427084eb181a319423d8209140105660778021001e42a40ac91f10b2105660ac830721522e143988735223e03bc5a4805f012e0ddc31080230d7621e44e04159860e42a43988021012e003c5ba8d9d0402220a077c3070df6003c04b8517055242a41ee873102b22e1416480ef048a187c634415985520fac18387312152017c05985170df6003c04b926902b20d9c4d1824485530c1c37d800f1f522cf410d41ff951e406a096c6730275029e4fb89f313ca08bc4fa405f8552003c16082c7030a04b4293814326624af40b282c500be0b3493481ff060a1b2495c84cb0a26029a166c2c5057e0534010800f012e492c0aa928906fa132c4d386c902220c1464b8c850412335a163c2c1029a144418286c9099606140a1816509aa4a840aa42c1858e0b0418182a9001e025c1b78ca92542) (ReplayFast.packedGroup 6 0x19a40f18691000e04543c040338016386c005809900ba089c02f800b013201746c08e89022600cc00387a5071239fc0248ac88133002c6c08e890cd2044c0cd8e8f03b208e202ec00b1b0233bc70d8227047a017465b803301363a241f98669013224fc3e087bd1e62208431691988133002c70d8e890cd233bc08380a10c3a310c62380d11b721e9485c838f071216d47478e7f03fa02641f483db0f4103460058e1b1d1219a467783f3020e187400380d10cf21442068d1f3133d026e0058cef1c36017465b81071b0200cc029828300e236e43bd879b00e6002c70d8cef00ba32dc0038227096639fc0e181d91d1d01ce0058ecd03323a3c9268e7e80bb002c6c08e1b01a201746dc8051061a1e9c3cd8073007a089c050800701350346005807301a2197401e8227014233bc70d823d168e3604003802f22ea39fc59780d480e7002c1138e1b19de18740038e89021a0fcc069867900e5034e050800721c1034600582270142386c677861d000e0344744810d07e619a44cf867921c103460058e1b0c3a03440ed840101a5035615c819881a7002c677800702161e02068c00b007a089c0508e1b19de36040038db900ae0c343d3879b0137026c0cc91751cfd026e00580070fa901ce4c3803f12c101b61bf8486800f001c04d808f01a60792003c00b01a201cc08c8cef1c3601b474b823d000e1e72068c00b00da076420040738016026c6c0806d00e6100474b8e1b0cd23a2408f8cb700660342039c09b00e6034e0058d81011e32dc0198e1b00da3a5c068c10303b20a0c6dc40738016026c0478cb7044e02840368e971c362d1c08c8cef000e3a3c0f292d70386093c73f8e77009200bc49380728137002c0e88db9001601b404d81df0801026e005811919de01b474b91b70bb21ef40ee81df001632dc08c8cef1c3601b474b823d0206087a039c32f01a501b6005807300da0542039c00b00da36e411388390142094c05880070212386c5a3811919de07fc10a828b1ced01b60058e1b023233bc039806d0136360411380b501a2231c019803b196e0e9473f40d180160cbc74d8e7704ae0a5204dc1df00e501b6005807300da078c65b406d801601cc08c8cef00ae040c0368121249a39fc01a8071001601cc08c858b19de386c11a8057000e040c3bc87830fb2077c113893315f6095c73b832f02e60c7c06a874307e2194204cc00b02d9024e2b581a680e7002c08c8cef1c3608d402b8e8f03661eac3c28103033a37a404c80d107e2160c11380470efe1e9c7a38007013639dc049811f196e3a6c3a98073016a07b42da80010ca214dc0dc40738016047c65b8e1b1d1e040c0398230843f002c70d82890509024e0058e1b023233bc0038103012506760058e1b023233bc747800702060a0465b811f01273a2410f819d0ce2024c2f5428b8ea63a6a140c00b00da172c70d811919de06cc3d3879b02420284140832f1cee095c0fe85871d9a3602140c00b0142046467781b30bb21ef411a8103050201cc73f83e3057d046608d81188507015411b859a8233002c08c821f1d12386c00385470cd20e4474b8e8f0b163c8c00581191d12001c10f854707223a3c2b68e1b0cd23a5c2c58b471886311c1d1828307b61dac3b6874f15023bdc5594283801604647448007043e151c70d86691d2e1dac3a6876d0016001c2a383911d1e15b402491690e7e002c5a38725038a4a8c264801b1dad04660058e8902320e447478e1b0cd23a5c2c5821f168e001c621876b0eda3d0c3a68e77065e2f44008828301ca29fc83d80b10686089a141c7f1078217bc4e44119843e001c2a34093831e2b6a03bc03f050617aa003c00b01263a3c14f808f0242001c14585b10b5a415c73f8e89196e0e241138d811c36040c03b803f065e076473b8db904aa015446789e68127002c1458e1b000e1974081859d023233bc04982c12326075c6dc42c180162de411340938016167408c8cef0516089c0508e1b000e32dc0f2809310723a5c0e18e7f057f012406040938016167408c8cef00a60a2c6c080331c361974081900b01261e6c74487bf127e3a6c3428e9682330a2c08c811b03ca0a5c348429f80161a3474d428b8016386c32e81030516085c6f481dd196e002c0ef81d11d1e36e42c1805504563d62145c00b031a002c0ef865d02060544144c00b1d1e156c118c8891cfd06e6005837f071a0d7473f40778016386c32e81031b0208c4747855d00ee06e4019808f196d01de00582311d1e089c0508e1b000e2de40608077196e07940248cef107239fc0e18e968463002c1138d811c36001c32e81030b5a16c482b8e7f0ace00ec0dc8b79196e01dc677821f0d021a3474b8e89047a0e2414491ab253d01de0058e1b000e1974081807705161f0479882311b0206648a48e7f196e3b3474785b124f508c600580771c361974081828b0f821df41188007035d08c60058007044e452408d8cb71d12077c98a8e8e80ef002c0038077044e011c5ad407780162bd474b8e1b0cba040c0478cb7107a017e30d8db8800f002c0818c43188e115c74d8e890462360405a808f196e0a7c0598227057e1a042d8800717a2004447b85310712109473f8a9507d20f6c02f878d0049001e005810308ae3a2411880b5011e32dc6c08033053e386c1138e9b057e1a042d88007007e)) (q (ReplayFast.packedGroup 6 0x2c20244638016118a109c00b042518be0058b46840f002c103462d80162822315c00b169d187e00589d48c37002c5e746198016282a309c00b0fcd182e00589328bbf002c54341bd801606f207bc00b01ed17660058bf08ba3002c9a945cd80162f9a125c00b0495172e0058fa48b8f002c56943b580160ed22dfc00b0f8916d600589948b5f002c5c145ad80162c3a2d1c00b12290d2600583488b37002c40b45918016229a2c4c00b0c15161e00587f68afb002c7d1429180160a420c3c00b030d159e0058b808ac7002c5bf4029801600a22b0c00b0c75000e005800286d3002c1b4455d80164902143c00b050d15560058fde8aa3002c863454580164ce2120c00b048114d60058b2283f3002c0fc42a380160a8a299c00b1cb9144e0058ee8857b002c15e438180160e0226bc00b0eb5133e00588f4895f002c78c449580164122247c00b249112260058bda890b002c5ec447b8016318a23bc00b187911ce0059206888f002c57e4445801647d220ec00b23cd105e0059160881f002c7a5440b801630c2201c00b21591006005905c87e7002c7c943cd801627721e4c00b187d0f160058db6874b002c6bf43a380161cea1c8c00b1ce90e160058e8286ef002c674436f801639ca1b3c00b1d090d860058cb086bb002c6f143438016385219cc00b1cf90cde0058db28657002c73d431f80161cfa18dc00b0e710c56005873c860f002c740430580163122181c00b1d150c060058e1c85ff002c65c42e980163a42172c00b1d390b8e0058c4a85c3002c6c242df801635ea16ec00b18fd0b6e0058d1085a7002c60942cf80163052166c00b18750b2e0058c548593002c69742c78016313a162c00b05c50b0e00582e08583002c70342bf801632ba15cc00b1d0d0ade0058cb48553002c70c42a780163a4a14fc00b1c3d0a760058d82852b002c6d3428b8016356a144c00b1c2d0a160058db48507002c65942818016322212fc00b193109260058cec847f002c172423980160b7211ac00b1bc908c60058de6845b002c6e5422b8016323a113c00b18dd087e0058ce2842b002c74641ed80163a520edc00b1b75070e0058cba8373002c74f41b7801633c20d9c00b1c41067610780068337066c20e8ca28337082c1088c8c8333177c003418d842222fa0b9c00b14a2276c7d2416d801635320a8cb4b001a288a096c03f001a2d7208cc00b02ca0c8417140d381a6025c3018118824b002c1f38226823304643b540d380163544069411980161bd43ad85bb01a6145c1138ad30bee182450c8119044a1c8c188800b01660fac29282450b7604944e9812d09ce0a8c169829d0ebe1b349af412580160bfc09282a2823300ec0c2410d91d2234a084c00b02120cdc6944109821233fc1508d6e82130aac5ca40d5801a265c51440d38c1e025a039c98f125d00c600580731d19008e0058d5101aa00c4344802303ca026e08f85608047002c01880d51aa202842e2831100461fbc16881a526a62c940e582a9034e26ec00583110e1a18642a993390a223d840db8ffd05ee0bac18d403180163544018883901a500c60059353226e0c440118d510b8a035408481a7001635449a983110046035408485c50c3202843f782d10cba220c9ab851101822de4582810310fa00c40f2867b013632ec74e82831b7504265bc8bba8047002c01140d58016181c6a88c3d01320344011831081a7076434a40d185b20b6a04dc20d190a362c6cd8d931a820cac3ca883c8133002c4fe8c5080e71fd471f40239e96008c72e405d9c7e080c6fc405b94a2281c3b34057951e3dca01dc00b245100ce005823f1b4d004e02b8248800f002c74d80131d2e00ec02d8e77000e098412e82571c3633bc6dc82271e861a143408e891d1e06cc3d5877f262a0632003c007006600ec01f8965000e00cc3cf800b0076001c01980131d2e3a6c02d8e770ea60ca470d876b0286406c14b8db90d0a3a2429486811d1e00fc6208c45045637a420782d11cb225b448289591442488415b888d103a0e1479b852e80b7002c1978e1a807700cc00389f88067002c70d803b0016004c74b805d1d361a14003840721c611841e3837f00b636041138af507c600ca02dc00b00263a5c381800b00ba001c0098e971d361a1487183e304be36e404e8e1b158e39dc6f4822d080e0f1c5a3807314e232dc153805a80e7002c70d81e1021e32da02ec00b0672386a01dc10b19dd00ce4a18e7e8027002c0198cb71c36043c009861d03be074474784011b7208dc571855b0bb239fc3de8889050900ce0ee80138016089c70d8b47006601740038c43188e004c04c803b1b72018c1e6807300b62aec0d18cb7009201140878e7f12b6050c0aa803f121e236426588ee80e7179c20183cd21ea0b4416b8f5107ca4a8201dc00b002601cc01d8cb680e7002c70d80331b022b8c1b080728077002c009809900ba2d1c70d803b1cee02741138033000e310c623884108060b5c1f290e08077002c184832f007632dc02d90f523f102660058013162900ee087878a8027002c02e82271c36001c009825104aa36e473b832f15aa32dc0878b5f1079004e0058d81000e0174019805f1cfe00ec04e82271c36310c62385cd00264aec0b2837d0c3615846dc8cb7021e0a0a02fc3e300922df2019c00b1d1200cc65b861d1c36) (q (ReplayFast.packedGroup 6 0x5761f5815d0c3605ae23380391e8105761f583db07d213f44448444826322543d1405381e2061447b89b31ed2014c0ae816b027a130c481882b0ffa04c454b8515151a091c03b803b1fde1aac37d824d892a21a2123c515099604f4481882b0862287c01d413182623f5a0b5c185011e26cc078805302ba3da42668a8d02d601dc1e086e7152e14544d988f70a0a00ec3b584c50da61bd48a7915d268a20a4355859d0fb649dc18f9003067e174c1268a9482d7133404788e508b243c43738b0706ea3edc0d68a9682bb20c43b688f700761314078815d027a24444158f690ffa1ad412d415d91ee03c49728a95151a107c82c8f6882b728cc0068b7681e32d5413689f080a70c442dd805301e205ac17b815b02ba3ff443392f11f4e199c5bb8b5d061218a449686d522b603149788b5d0076204c83a8b670dc617ac645859d0c0a2c0409e415d88ca056e18880f105ee05ac029800d03121bec0ad815d00ee10dc1238a970a2a0e8c355803b243a2a32123cff10075057630291ac82b704f426186fb078e240c7eb882b152e1ff40ad40f18a1e03c4006818902ba04f401d890310521f6c2188215011e000c0e18a8d08a22a549a2838d24490576048800308b2085420f92e51529056e4868a8d0d563fbc01d40f181e2219c23240eb812204f2029c31110620bec02980f1014b00ec016886711ed014e052831110620bec2dd800d0312014c550803b098a1ad40dc92a907a603ac94a8903152a04f4544856b22fd03ae35a827080a7062417d80eb00a604f422c82150a523fac01d405385f6070c375800d11ce238c163850f0862130c4818215104e20a422888050fb62ec454a87130e22137c8128b9f244a175c2f186b102ba056c3128053068903ae048813d0862091a052c31110620bec052807701e2000c4a081890122242c318813d09860f52052c077062203ac0018091014a091e08f821481d70bec43389aa81871244043c3ad027901ce04a813c807700ec2548bd1007e20fc0cb818f12d24bc44e0403b97a2091c1c58bd1007e00ec4e083f110ce030a01dcbd1007e2704039803b06aa211201dc03b09a220fc1c58bd1007e27cc07584550d72124c0438a7881d703ac5e8403b89a220fc1f8838b17a200fc4f98355108a00ec50184930d72115415a435588d6134201dc38b0cba1db4828803a80e720fc5e8803f13820fc41c58073108a10ac433833d8cae0d52043c32502ca1bd4215852707e20f1c2578b391196483c413880522e2437a039cbd1007e27044338bd1007e2704268838b13e6280c03989070daa2872039c891105e33245e8883f071600fc4f98a0309261ae429384d3085a25a441f852717a201cc19e8143119612f404344d380e6483c465833da1460cf2268c83f07162f4401f89f3027a219c21284c314060c4c269922309b613445f944d3900a202c413888f22fa134c8c444a994b200fc5b0446b974a20fc22c82b4884f421c09e438b90f20e2c517440185d602221c5d2bd0fa5091e01f824686d716fc34585bc861f20143fc886112450aee2cf8275084e2e620b7c12d144d054622092b281d700fc1c54019864a059438089c907764d74254846d08d61d740758645080e006209ec13d0a5e05440cb88ae827b28fc1b58151027a00fc4338a42827b04f40a8c8af02a2318209ec03f115e065c4ae88af031e00fc298813d1176204c8ad92f1147203148a98a36827b00fc51e88af031e14c4433803f115e04f40cb895c827b28fc09e92f109fd04f64578a3f098a00fc51b84ff02de100433c86d1148219ec51a8493252a279c41385af0f9a48d4508828d027a0c3c15d467b8df600fc2be86ab14221b4445784c5007e3fbc4358cc9257a241c4f34679807e290a27fc02d0a611006298803f142200fc4338a43147622ec383830f0e8e1f8c4098a38810f209c33c8845007e29ac4078073031e27047ed899b010e04bc52c88cb19864a5427f86ab0d66293423a86ed067e100233cc03f14d601cc8a78a4d031e2704851899b0f52232a339c6870d120b82338c28904be0e241a1466795ee00344f246598eda000a323c7010df61d9c25b4643944e10bc51644c18d162b0a248c16d082e0e3c30f85bc879b069c1e641d7a292075c13342c985920ac40dc42ad855a0aba170c36703860e2410a42ad855a0aac69f42af9b3a0b841578d068667097c08182a9000e1a44180845902363d1410f834300a600d41c690e9121109b6512800d1331091e0c78a6a846705147a641bf837e23e401f823314790526123811d02923ff4136411d823a28aa0a4ca2b0e8605242f5876b09820efc32b8b870bd109b624887430da228ac0a48a550bd2241c44687fd062609b404486d10dc21aac7fc888514da297c28a82f082931d0c13680e50f46406c4938149150909b65378a2b125a0c3c368802d11ee24d4114826d0fba332491089070c3a0efc7e08a5484db28ac537830f04da23cc199426d945600b4136893511ed1306515876b0bd61e8c0718321030243d4715814904f62a12248ca6b0da21e8c24884c1098e297c51d8aab0286021c851899b061217ac524883b14a918ee0d081a501a517462e8818c896f008c0c6419da18625ac0d6418d896e06340ce82e0831b063495b44b783660634725400b801612da2dec00b0b791036005840c880b) (ReplayFast.packedGroup 6 0x77c04b402b8236001c317802b08aa13345a18b4902e200ec2f0801111be13bc022854e8057001c001813d017e00ac08383e302e20c3404188390355041e00180bf027a001c0b8815f035e3d140d5830c817f077c30d8445012e05c4050814901660f941eb80bf09fa1db4296810703fa3c9416b897082bf025c0038349010619b441c802b0365052608d80070bc20284296803b03fa3fec00888de8223015409e80070ce20444141866f02e10446003813d0ce2083c11640bf8e021bec3b240558cba04f4003811108ae0fa43388681041e00ec02a81df05b90156003820f027a087c09e810306560c1c16f85b703aa0cdc02a8237107a02fc1d3803f084a0522088c13d000e04443468671041e081415a815f045b087c0ef82de843f0e240ef85b482bf083c0d782dc822304f400383e9061a1a141078111095d041e28b831e81ef15a434484551a5902ee28b851280e3114c09e405f811206cc0e184b7020e2f040db40338056017c0f28047042e088c003808300e20aa414a822d0b0616e43e3821f158e00cc04e920901760f1c30c40718056017c0f28223000e0224336810f056d017e0f2808906d2011c044827d02be2df402f8007078e020c30c8ac715ea00ca015c04b0236079403880f7005605c2115c6f5063d06ae102866d046100ae0238b0d005619b400340f7809605c416982cf0096046c0f28071008e03dc00384c107ce26f44f040f78552097c025811b03ca01c408185e1010603dc1f19015068503de0f2811b035e090413184fa80e3040c10b8223016a001c0b8807105520a541168819043d01c633682b7078a08c412480550a561de4000807106fe00d47a2833881071244180866d05d1012e32e80830d0a012c081811b08ae116409e81e51e8a121c17f8287035603dc12f9191044d06ae342845908ae07947a2813d0d1604460d7800706660814140822a809707940448111009606ac08788030455012e088808301121a2c00386850cba1fcc15c837f021e012a088c08301120da4023868b000e1a1432e825f05520a5418081110fe62df4116828584860a12088c3e302210c3612f84d305510a06118838d06b906ae04183e308a604f4243868505fe08dc14383c70d16001c32e81e7040a06ac29482850abe0ce2025c25f05020adc1158557040a012a15cc13d1e8a117424382ff07e216dc14382b904be08ac11b9125104a08143db42b9817e2514121822c850b16dc2ab80551e360e9c3d38743106e0ee43b340f780aa03dc154855b068503de11b87fb0619020e04183e901ee044e02d80b481ef04840f283e91e8a41bc26483b1096a0db48a1809d129d020e1f4808901ee07948a583e901ee02744ba80070cba0f1c02d82170a52020c15482950512208c116408382260a1415c8083046914a612f8281056e020c11541638d0e15a40b14303860619bc330830086070c0c14444ff89f610c42f444fb93d22bc2181c663060513be0a1839a89bf17a40fa8bef031e2792257c5d906920e3416f4115822a12ba26cca8f0735135e50680968223097c1a181110512114c346813d071a0aa2269c38d068513461fe80c1137a185c24285c70e323b52158c7230ed904d614f8343006a0b6c2ae82b1026912be144811104bd045608a810f050512a614482a9070e0d0a1b5c67306d51256643838d1b511246331865f05510bfe17f8307071a0ba2243c281066e0e341e2446b8686274471843e9875a16f409e43d588b204f21d1c5a70aa50e6e4938ad6871718844d94381944e10ac5154371871204f2042c08502790d661b8813c849b016c30340898b6627e401f89650fc627e401f8965031e15942d989f9011209343b58171007e25b401d86d112ca131437d92bd12b21e7c4bb935520fa24c44488deb12bd09364fc803f12ca09340c792bd0ac909362d989f9007e00ec044879f06b225844b686d10df625940c7856502ca0af4972895f027a27fc7cf87d112c61aac28a824c86b316cc4fc803f12da1b444b284c50df6124c483895f111a13642be4355883610cc213434593062d544c2844316ad0bee2ac88930bcd0b1e54a803f13710ad61ae823507120e1c115823103c21a1c04b4271805a26ca109c17110ce084c26b802d00a5084e10988311461084e43384c500222a34029821310561ff49898310842713148bc841b0022140c0b888e513662a34109813d22fa2a541e389d714fa091e28583108427004454686d3136623941e384cd0122428c05a854b14fa016c1d683ab13960e6a100c02d007505c60b8803f040226fc43388d48403063c2f5415d94ba00fc5b240cf8c56187c16e8201045502f61c08ebc80fb04dc55d405b87d6016c0ae8889013e0f8c05e807d09f613a404b804900b2023c06781210b622bd472d8aef129e132c28984872109057602d809f17f101f603e80bd87d618ba03ec4d700fa14e42a485f302ba219c05e415d80fa18cc2f9893b0b6502f601d86c7030a084c008863111ee1ad4474407d80b613ec27784f509d202f42ff857b0aee15b41ac8097014e002459a807d25ad02f602d80bd07d6222404b40bd89f613bc27a84e9166a1904459405b82ba016c2bd864680b70fac0ae83e3048e18bc2d380bd00b5096e317869f04b61a5c38a869284b71c5c3b3405b8b4e016c2c842478d2e1a443a686fb0ecd))))) (q (q (q (ReplayFast.packedGroup 6 0x34610881df004612142e3822501a6176c391868716120342108c3ad07ce11645a090ff2286084410a871914a215d4112421587ce42a401184850b8e176c59f88d884230eb41f390ff01420ff43f788d8841b3b0c66b838d1d55058e0118512819b24ac5a840bf8a4610041c082f7162610ac58b40318eba1daa015ca25087228aa011c5170062008c015851520de02fc0ee841b00020eb409e81af02c62b4205fc0bf0a2e008c01581e10836033205fc5170a21017621f8435133100c685480238056106c28b84e50046063431780970a222d245a18b79014200bc00081210bb201240d580310712151c574813c804700ac20d85170e52008c2e882250a222de40b890b5029100c60a48af501ca0d5450d402b8a2e00ac05f809b005602fc28b8729042a00c402e40bf8a2e1444274811b09a900c60d78030813702fc2da81af045a084423d402b8a2e1444015803b0022014a015c5170a2208340b8827b00561ca420081b2805700fc28b82310b6a025c04d802a846308340b8827b007e145c0d7822d023e00ae015887e845b118c23d420d8a2e08b425b820d035e1cbc2c8422d807e145428b8729045a2de400082eb10fd08b604b906f045a11ec4e780be845b047c22c868d0002066c09e8ad106620e34235420d896e42a418d41cf807e073a0b6c9cd0729051e0a3803f1061051e5368a31031e065c3188089028e293c0b689f510ce4bc447884930d7d05b6518818f257a18c20a3ca31031e18c495e8a31031e18c40cb8089028e4bc435f41479462051c4fa86ad02da04f415d803a82db051c356842b14621c7c4fa81970112063c31888db01223f6c8518455025e112c53241479462065c044818f0c62236c0b086bf041a115c0a3853d016a05b4212813d0122081a0b6c16d213616d2106ca31031e18c446d81970112058435f8a4f10ce23c424992bd13e9081e17c8000802f07cc00b402b85d600aa085c8ff021e042c6364105840e043c0828ce4840f31cc0858ca483af0abc15682c88393043c0828ce6826746c4485411982060612077c4cd0279011671f83310429005e04b85390a8215342a48119008a005c07786010c1a17e4099811f0eda0722099c60b0a8215342a4809701de18340eb8119024214e42a0854d002e03bc04b820d0a9218042fc860d008a04cc0e4d079242104ce2a68549012e15042fc86010ed903be00b81190a9215342a0809701de0274106811b02662ac406080490e1a1a1c061413381de046408d816d0c16005c0b88207082e0764191826481df005c30580ed864609a200bc119012e170c30585490a9a150400b80ed026605c495a8a852502025c077816d13b60522099c133012d03b604b80ed026717d42f8813281db025c2e085490a9a150407685f9044a025c2fc8723137a184a076c1190c16025c1f38017008a170c2a68ac3150a02c405580ed159e116a00bc045012e17042e185490a9a150400f801708da0724116800904623d743b28bc914020b2c15583108463025c2a685410a92072408c8235023e025c1f68230846b025c1f681190c1608d40eb8120846b025c1f6854d0a8215240e4820d0463401428c422d8a9215342a085f515622d220e4c5f913b62d22022c0970b82153402281c9003e049c2e641c9808a0464305854d0d7a0c8c02280970a9215342a081c90be217e44ed821f89a208920e4c60b008a153408c849b04ce04cc0e48a848233025c2e081190309083e67a810b1c7d08368a48ad50bf5082e4d8803f151908160b2818483ab37dc0c241cf8312014a0ddc62f0d1a16ac1b885b48357123c108848f041a36320cfc38d08d6080c1088df282c70e3c1c38cc5041632420afc213007504d631882fd13650436721838d1c65041e4a98e40819f38b41c68e3680bf27ac01f8af280ab1e3c01f835680030154000804907d615cc7b08511168a03041fe809f0146029c02f8b06814f185c5a08a510375017e02a8001100e0fac22c805e81070ebc09e400180aa42a402a80a70006041c38c872300020fa40f283e716862d0458484d10106033a068c5610621033e0e78119019d020e053800300aa00041f483e709a22c24041811b020e1c8c84d8ffb019f15840864001814e000c02a81070e461c644de808302e200040d2816307ce034406791b5059e122433482e281a30b4c16688510cd20c12067c3dd0166171484d81a50ad2034412282d709ce1d447da8970800301540538003020e1c8c38c89bd010605c406785c7090a034c5a08b3f25b6040c1bf800100761dec0088789026a3f6c0294135807e09ec09a828a829321644cc842102732d7401f8a54820f029c32c40cd808e2c1c06040a7810601541b581068107022408a87bb00a9017e345805e80ab015404483690106011c02a8ac88107015404485d9021e020c02a809709660a2c05085d9000e04e409e830d0a22147c1f282db014e4c7c0a4921f019a1a643508799058221240cf41498ad60a2c1528f21058104e604180550c3614445b88453030a06cc6fb876c822313ac332408380aa04540444055800e00ac02a8171080a0c0c09c8082817f001c14485b5040a06bc11a40558056015402d80bf05c2041e864813c817f00ac02a805b07d24324088405595d20152015c02b08ae116402ac0bf00aa12dc0d78590817f01247a284d68107) (ReplayFast.packedGroup 6 0x2d4044426388ae0222128c4510111046e08d8088823f047c04440e781ce0222071c0e30111037606e808881bf037c04440e181c20222072c0e50111035e06b8088815702ac04440b18162022203dc07b0111036e06d8088849f1434829424b85260a22123c5d308190446270811082e718ec0b942458a9a1722120c0110bc908d6267859a846300442c340a789c6029a005c011001508ae0298bee843f0044178421980222c4207ac01101e9085600885a2842700442fc42078022081a108c01105f1081600889788407004459041fd837e172a0fdc0110c2d078600885ac83ab00444404169802205a20e0c0110b1106fe008860e8377004430241af86fe11820d5c37f06bd067e1bf835a827b0ec409e419b875204f20c8c3ab027906361a9813c8313113409e4187873e04f20c2c3a1027905be1a6813c82c7115409e4161889e04f20afc3970279056e2d8813c829f16a409e41358b4a04f2099c39d027901fe03f813c811b023409e4131899204f2096c3750279049e1b9813c82472cc401f8a1282272ccc01f8a1481ef238c01f88a081b3245c01f88c0819f26d447240c3923200fc46140c191c224da05dc91b007e2312059c54912dd02960088b68812b0fcc0c3409185e60002047c1ef047d01de0ad813280a702cc01f807700a601dc006818480a700ec109820101861b4c03b8505001a014c060890b1f06491446f813d012202ea03bc20111ee050c01f8925018601dc044808f20362bb401d80dd129e091c5b3407780a60804061803f014a2ddc18c80cf111e202c47b807711fa3f54136813d08a602542d883ad069a2d9c188850b0075033e31492b080ef02cc03b40c3807e262c105405380a6030c01f80cf08c903460478088819f014c06780c3016600fc0af8184819f030c01f8b770312242a029c0cf01661d0c46a805301a200fc098816102ca0af401d86fb1316003429183110a1610245b340d18e86014c0068147051e0c42067c139025a062416340c3807e219c0ad40c186320c5c48540b380a6219c01f8053018202cc0ad8857111a1ff444587db0632197401f826d0a1e1dac0ad803b001a04c42938311032247440b2814716ce1bec409851516720d141da40c18166014c01f815b00760c6432e876b007e056c0068311032222e4590814680a7080402940bf8022145c307822a80a7014c0c2808f017702d4008803f026a0002029c03f00a502ce01f892d1316062410540ad802229442fc831e8147101400340998542382202ac05511a9010e34884b0806f008c027906f1e8a00dc26481a100222b3c8028155005e050c05581848073149436c84b8806f013c2bd9169038a004411185128047008c04a8f448047010c0118095202d008e0118123029e1232011c0430022008c0488562804718548184011804600444328023017e028a012c1e1094e00e401b9259082604f4012827904061d64166402589ea13cc60c8c1b070e2f12011c0ad0022008c0c680990a220f740ea4023815a0094008802301661c8c05d85110c76034c30483dd21361dac292864b0ea20b640e040bb802217dc28840b38df602b400880230c36025c22280b30b9e081427e40b3815a025c222861b0046144c37d802500222cd40598097030a07940b2832115f205fa059c4450c36025c59a876b0c960c8c10280d8815b42a459e8162814f13c40b583ee804b00440568511100602b405380010046066c0128b3d063d02b6053800106220bac17b861b0022022428881851456016c8468df702de2dc421685b4804b18bc37b86f9004a2b4427b88890f26067c09e40a78c06028e0088510813f0eb409e809f0146033c64f40a3870e0e3c64e409f875a04f471b8ca1071238ba012c56f0745004604f80a30046027c05086fb063e00945bc80c10fde00040248401263e43e401d81fd00223ff40294025811e027c05980a701762c64222861b0c5e00944e980230df602b409081a301be079458e8b3507de150487c8113103d02b600084010166027c056862f023607fc18882f70715029e04f80a38046025c59e8512804b11b400f80b3013e18bc37d80bb16321114012800906f90096059802308da027c05d8b19088a009437d83150b6a023c00085d9216a0484128825503f6059c0f282c304320364093829b0356430c0dd884311d9027e01180a7013e047c01e80a30c061bec85480c308da059c2738245091202440df40c3815a029c52540bf83ba034a051c09f007a03041fe81dd004612142e38ed50e32089204fc023013e04f405180a116da3ff405f87ef035e030c4a6803b096e004439188f7058e237c88f90230b09030e05380a3017e06bc05087ef0df62db42e280231a5a2d0458485690ae20794127825320f21dd430940bf814e028c05086fb16da00041f3860302e202cc090849b08da059c1228f39017e1222053c63b1689028e04f88070146029c30180c1008e12dc343868b0185029e05390a901a5029e0b880a3013e00040608b41008e04f401d92db0b3e353a051c015015a028c854821e81472c1c2fe868b0495027e06883eb1ec201242b98b4501820ff4051809f160e116405340d1842215a406880a10b8a2db437d80f702422bd406f8bb7215217140d28569219216a47dc8d2d08d211dc559824481a3084406886f90dee1c6411281a114b5)) (q (ReplayFast.packedGroup 6 0x1aac06981e7016e167415680330b76053c52881fd2382002487c86cb034e1a7403180590731018e01d817107de02541dd830900c9002628b81bf08e2207c8214005837e0bf400882ad007600cc0028063037e145c1f783bb0d5605c4161861d001201cc04340098002167c6a386df04fe21ac439830f144d00160df8011016e0ab401d8171006616ec2bb806b058600140d586c11dce1dac0a84005800206fc00880b7001200cc1618577055a00ec2dd816f218629440fe809901a601d40ee80710c86001204cc001002207c412c8257039e09c203ac0010b7615dc0b790c314a207f48e090f9034e06fc01982c302e2028c0d882ad10fe145c1ed84fd129601c432180991de501c6327876a801306fc01982c302e215dc0d882ad0076145c00885bb04fe1bec10181ef23820f6c27e800901e6351c0b790c3014a0a4c87c865080d70044031c1df03de034a01cc00102e2110c51540338a2e0f8c035931f00d60bac0318011007202dc03a82030d1a081438b83e30892098c01985bb000211fc2378011015e02dc28b81e1078e01640d6808103ca4b5c17d81cd00d24d0c085901b1a3a12e41a5831d18ad01ae1758063002200e405b8075040a0f5c224851703c2098c03886ab083601aa03ac00110fe404c31640398072080a032c6df10d61ee40328197027214242f4406fa00a055a01cd1c100721dac000806307ae004405a803b10fe00cc17585bb00de00b425084a301de06bc03a851d205901d6000862d0a2e0b5c6fb8109041626cc18584de80df000405a9085005a2aec7a882f88073145c1028011016e02bc1eb91c10e2e00cc2dd901309fa252c36086c308fe06b400d876b002226441bd803880cb0004513850913c9018e0198011042d00fe07784cb035500ce102803b01a615e403190c30d961a740d88033055a1aac01f841b07ae0194224806e80d701ac01d406f8a2e0784035c4c700d5019600880d3036a16ec28b8a5100b207f4156803f05d647040d784b906f21732019c51701a600fc03180650af21aac2dd90c314a20004031803f03fa127c24e82ad01a60bac1be887f0076252c03781710b3e054c0e8803300ea0a84655810f1c1501d663c810f1a2901be01d83d70836112428b81e109761274156806b9bee01ac0cb8139125a04fc47b406b800228ac51486ef146501962bc90c322ce1a3420140638996018c1f1927680c7145c233803f01a600442dd85790d8202bc1f1848b035a02040a2813b00ca018c34691672382163a032c1d101a5018e000806308ce034c2bc86c1002216ec01f8517015e0f8c24581ad010204ec38b814500760ab4355841b00d606741bc84710166187434281710b3e287c36f880910be21cc88a87f904fe248c513406388ce034c2bc86c1002216ec175803f0a2e446405783e3091606b4040813b028a0ab4032806300de1dcc2d082e705ee111c13280fc80df000428b80d30b7600fc43f8011015e0f8c24581ad0102018c23385790d8204ec38b8051025e00ec26382ad0d5606a436786e110d621b443988050f961e1c159806f08e21b6c3a780b280df1b3c237841b037e004438383c70afe1b642c9816702e2112403780e900ea043c083810d092a0a146e740e98002031408b802d066228cc51389b31faa03a4333406f8002131c037816d19420cc4513406f80de043c0838e2f0fda390a0b3c59f19a6043c0838e2f1c86374c6d5823b0b6e090c0ca413b828a06fc2dd81fd02e613b448f8599033a08842c98772807f034c038813b026205bc93b85790d8200fc0b981dd02cd00fe3b591c1026205bc93b871701a6145c1408467002216ec039813702ce11c4059874f007e2aea0b3c127029e020a09dc0ef01a60bac2dd81690aa2059c023813b210a00ba180c1bf05fb02fc3b5831a85d7080c102871705d601c417e91c110aa0df2175c20505d60bf609585ec85d71bec1f182eb040a145c17e92ab09150bf626e82fd000221fc0b881fd040a470401d90f92186401c2cf809306fa2f0c1e482ab17b90bf642a800104c600ec1be8527005a0be68e289b285d7081435082eb09961b2a17bc685080e06ba175c20504061c5c24f849d0af2034c16c837c85270c8c2b342838606001a11ac421076e0f2c42587db06c6217464d813c84570c8c11a41cf951e3b8c42380850505064e068808880a7139427b831e807f0514149400d840223da000c001007e00ec01692bd11ed000600681cf032602d417580d1000100fe029803f0cce08aa178c36301050bae0088b1a85d310a421f813885c7145418f86c113210b6e1f081d284430884347817085a702c40e942cf81ca0222166c69702e10b2e0ad8170859302848dc425184a205c2161c9510d2205c2126c0710d22093404340238336008c09e42c1a44200ea136c3bb04d90aee76a91b88573099c04342b584ce05c2157c6d10a02480c7cf812f051d0ab600880b4854b181c0b8429b81ae0e6a14ac57703550a4e09684b8851f03bc0758154851703440aa428781d60222141ca8f005e04b48fe4281826205bc245427b827a332c0c8426d86b2104a081c10311d509a608187b2835f040c0d740b9820602e2090c10308bd03e608180f881f7040c07d40fd820603f2044c1210111058e0b1808882c30584044426787aa022203fc07f011103ae0758088816b) (ReplayFast.packedGroup 6 0x3d84026818d00620f84019800b030e061400481e5241246e400e83c3258d00c6005804d030a0f84090868b006100ce0f7800b009a061c0c2800907c600cc03481210a4619348a1809700da15cc027804908ce45a4033406d9ec2025a034c67f012d00ce00483e3001601340af8185012e012490491b91de20484345803280cf294415d404f8ae6213a018d2090065006e08081970f45002e026816102c6099c0c381850012450c0f2800b0aee07140248f4f090200c404b8f0f04421db438b801b051d00c602681850012061c0f28163001607141338049043a0ac42bb8f4f08ce450c09983110a6617b4018812b002e072c1e6403188e604a42f6801f2255002e02681850012061c0f2914304ce05840b1815f02660cfc1888049241202ac0de80312026002c04b8f0f04421db42aa91c10eda1dac37a803b025e4a343678eff08f229dc59c84aa801701248098311009e103c2058b910eda002c109404f9ec2012480987b1069e4a6c94691c10a8900c60eb82a30062025c7b08f290e521db2018cf0f05a241e4018404d87c601240338069009a0024027807d033e119c65e81a5023e079426591fb20f24014119802e80cf0024024804f012d009e0138015003a019a034c01500d9019e2778118809b01a4033804d00db02ac027807c80d301341ef8483033d019e026804f00fa01341f181d30a7632f4027841b0012482408f81e500ce1ec420e40678012079402681d30a7e07fc0cf847d08ce01b42898147035a01a403384b90d9e00ec04c9045062101f600483e3007d013e2b982da807f025c02482c8806707243cb4009817e0f8c05f8037028e0c442bd804f007e05ac0d08107044600ec35a8009035604247c7807d0102077c34b82c30ece14943a78773020a02d2004c037028e0c4401d86b50446041c004815b02e21db475e8ecb0cde3942004c073017e088c0048107062215ec027803f006e068409e812d00661a5c12687670ea60a42084c171028e00ec3b686b503723af4177843d0115041e01b87af0d9202fc0ee81a1015e01ba05fc57b009e074c0398037028e0c4401f80bf028605540e881df038a00ec35a810705de3dcc7d3808b00ee0c241a341078cb2012c0dc40bf8af6013c0e98073006e051c1888119007607440ef80bf05de1964133804b04461a5a01bc005006d03f60c4817081d3007414d40d3888610bc09c40c9814202e2063c1710eda260205fc02d004100ae15f838d06dd0006000802a817b000432140b380020d42056c0010fbd029e000811c814b00041df409980021ed204ac001144d024e0008a52811f000452f408b800228aa03ac001141d01c60008a2880d7000453740638002234202cc001119900e600089e4804300044d9400b9e761daa004c00507a600040048171000a00842c5803910fe051c00c8097050602d4177800b03de018a01cc1df00430004004817110fe001401081468067051c0b8802180761db435a80bd1d8e19ac7654019828e08440cc400b800200140a3887f00120f4c01d86b51c7a0a7c17780388013150c29b80050b764cec2d382c30c721d9a002c033000a00249528517037e002c00c83ef02de430c2894019801200cc00292a50016049c09a81bf00a60f6c86181310335002e0028033001206fc00880b7016a14dc28b81e10b760ba410290c30362096c02c84cb0016169c161400b8c7a164c2ca8021097100261028009000a145c0f08033037e004405a800b0586006429c83bd0c6a18dc0d882e91bee000418e80fd018e0ca467940218002149c07e80c7176900660df803300160b0c00880b70012145c00281e10b7611c414a8019211a196a00cc6970e2e0b0c00885bb03de029411f82390b9a252c47d825d01021294842400b802202dc0048005006606fc2dd856b14a207f4340800b0032024c23881ab0bde023a00cc1bf002207cc1c9400b800a16ec2b58a5103fa1a040df8011001607dc1c9400b801600142dd856b0012004405b851703c200cc049847103560ca404a400b8b7615ac52881b1002202dc05780b50012145c1888033037e149c54781651db607fc12283f5079a0b4407d82e3042e4bb4174814c801300140ad8005006606fc2dd8009058618dc23881bf00660b0c00580d304a601cc0f2400b802202dc00281bf00661a5c38b85170b76029c03980ef00b2021c09e83db095a13f44a58154801300140df803300160b0c28b81e10012196a005c0330a2e06fc03890f8801306fc01982c30012004410b8579000a145c0f085bb0e0a069c01040098002145c00281e1062216ec069860b14ea11c415e82d905aa252c0b2831d0211001601981bf002216ec0b8803b055a001403280090586351c180806b0016034c7868835015e09b400c91f9019217540f2406b837e00cc00482c30b2a05c401d82ad000a01946a38517218605bc140847f0335002e0df803300120b0c00285bb00d6145c00580bf1f0a02b2035c03302e200ec1568009000a01946a38517037e16ec035847100e305bc821406b8b7615e452881fd037e00cc00482c3000a004487c90070ca61d4c045400983be00040df8171055a0014032887f0066145c00484410a26306c1258c1d051235842b586a102520aac8b386cb0b1e11fc6894065800209fc031c27713c9002600280110a2e06fc289856b0362))) (q (q (ReplayFast.packedGroup 6 0xffc1b1849902f2037406b87a3005e11b41fd841b16b605dc8a4803d009e03bc13d404f800a149c09885a1032204f42c6856d0012120c0de86a2807b3d441468add12590096023806b008e01a47fd80050f46009409c80a7133217a403681470dd62ca402d402584a2009401e833b00ce05ec27c804e80db001402887a31332004401d86d100f641c4036813880f70ad4044803d015601fc26c406d804a00f405581fe80d3011c00640499ef20b02023c005008e286c8ad8005008e0124066889d0b2e0144062806901ae038c06e84fb062618a4160888b111e224477c880b105e050c03681ad051e1094808406d800a050c8338a4722fa12f4075828f025e11d419f82cb02dd01a6002804713e1012600280470092039450d404984a2011c044803d0091019e19d839a809300142cb8a1b00f613ba023c04704a2064c0348051117a0144034804701ce071c12884df24a600cc4818827199201b2019c00501c2036c1ac80eb01de019c09e804900663492036c2c10c3a20ac3fe803b00a2131436888a5028e057c82f82c2808f01a40238051031e0b1a034c06900da09440728025007a023448188271992050c26a807b030213e42778309082a030430e82c0811b039402d406d808e030c0ae806d00b6027406e8143051e06b40498311055e00ea036c04700be05748ad80051206209c664843100a20c4c04e811b022601b48b684e509f202a489181bd028e059c2a8809b00124aac98f900680db1b5406c80bb0a4e140421884c3120642ac8588a45105220ac26d86e90de205940a387db0ffa2ce4008809300760d047e881eb0795011e20f850100da031402382b500de021628d8081898a00ea037c047083e14044138829100a1f6c8068ef506c60cfc033406d883e0edc280805b0986240c1b28827105220ac40287db0ffa0fdc77a83cf066a01bc8ad806c80df063c028406d800a014407b890b04820c4401d822f0da21b943578ad880b70ad41434051800a03c403a808b00a20254100802100b601dc97d80690071016e10088670041014604c814301ca406a023c159173d009e002921a804b0944167401f802202440a3401b860e0cdc11b8342800b007c028801b000a0a9403782cc800b001400d80af016e041c2678a8f1db500160128005003e01b4023802701a638fc0328261041d009e00d8025020e02bc05b801f00da0eec013827f00ca040413080f309b1011e3a98762804f001400d8051003e01b41e383250ec6391471f866b0882392c11183eb1ad6250c71a4025803e0144161801b054a0014063401b804e007c012805b00a2021c042806d011a006c08c8ad509dd009e012805b00a2007c036821109520104084402580da09f40138441003e00942da8047019208b2013c06d0172012406480b9003e014401280a300da09f4002822d004e02040a340278092007c036802704d902e600f8051004a01b413e80bd048e02e472540bd803e01b413e8051013e00f40644025803e01b413e805107d6027c01e80c9004a089405cc00503d1009600f806d04fa01441f5809f007a0f741f6815701ea044401285c11daa02e2040c2f3017901be002876710ce041a028c1e3000a051c2ce801f00da0c4401d86b50dbe21d441780510596226404582ef0229014601d8005028e16740b4810705de262c04586a500da110c0454027813a02e200fc027000a0f9405b80af030e01b400f80510232006c0f4803b025e051c20d83110d6a0204364806f05de06e2040ca8f234e04dc082406f81aa022a028c06d0232149c00f802707ce0f5c1f280b7015e01b4317805100e602040b9802f12ae11b40c4405187ce007c00283e5030e01b40a3931f0d9207a4086810f0bbd007e013800507ce0f5c1f280b7015e061c03683c7029a18bc0c68119151e406c07c806f0d92007c91a80fa803f0c440a3803b0d6a007c02886a70546077c1358bbe81f3009c05b83e70c5e02bc0368005031a046454783e5030e03e480291a7020b06b480985272036068c795908907062e3a07cc06d004e02bc002814d031a052c188814700761ad497686c9020a03ec91a80f8831b009c05783e70c5e02dc040802f08da0f5c1f2806d0232149c87a818985ae077404b4187804e002a086c65d0219031e32e80c6830b197413441738cba06ba0b8c65d23a5009632e802480ab197402a416f857205c2025c04b02e105b61b5817080b7016c0b840bd8cba02f20b5c65d067905a632e865882cf087c0b840f58cba03d20b1c65d03f5057e0dd817082b708540b841578cba0752052c65d0149000e32e800282a7197430841518cba0f620a7c65d226505362248170828b197432b413f8ec205c209dc68d02e104d6341817082671a040b841298c7e05c2093c65d0ca9049632e865082431a1c0b8411d8cba1daa08bc2ef062104360018e4b0e163942085c867023101867b9935d00c203ea083c11900d9010695e8118804f081c0838041004d042613782790071041e5958124804f01b405c8ad5004d02fe0f7822b0646444a015c5bf0ea600aa05ace35194e0e34722402b80560e42036c0b500da047c10340998402008203ec011028e03ac048406d832602d456a820680d3038c7fd406781de03ac0c8404f86f203842094033a00a00ba018c5730ada0b0a00ec0390c460252005c00b00fa) (ReplayFast.packedGroup 6 0xec36f886d0622051c04f82ef0042022c025803f049d00660318147007601a43648311003202c402c811f0236002c018802f00520882018c14702c200a402d402f80d2006495483d3006202fc01740598586028c30e82ef0042012c286805901d6021c098833f027a02cc1ac809480c71aac0a3803b00ae007401e804b0a1a093c41492e90115016e2df820d05de012c0104057803a0082027c02b007501062b9806d00c2109a00ec197001200f4027803b021601ac00686d10232050c02085e9011e020403e8313111e03bc02d82f510c2167409c8063005a01cc1ac81470ba6055404180570635000600e8000816708d40004005800a061400040af800200140b840198032000202ac0550001008e00280228147028c000406580ca0002056c005024502ae1aa80008153001427d40a7800a286a052c001000a0522050c16b0001027e0b48000813b000400283c081374c8c000409790b60002049c00502c60002048c0cb0001023e05280008007000c000408d800a165a044ccc1000102069b2800080ff215c000407d9342000203dc00502a6000203ccabd000101be0ba800080db05440004069800200140a74067800200145604063a0320002030c001000a46ba02ecf6d0001016e7d8800080b33c740004057800a0712028c1450001013e13f8000809b19b4000404b8bba0002024c0050ede0002023c005148d01162108000808710cc000403f886e000201ec43b000100d600280cc8063049c000402f824a0002016c675000100ae2cf8000805307a400040258c460002010c00501e1007e33b8000803709d4000400d823a0002004c00513310006002801b001201dc078800d0002025403a88fd0072004e10092bd004100060028001003e03f400480f10116240c41587fd10523be44138cc90986006c03b8013007200ec03a82ed028e0044005802501660c42012c4cb1f8e49da009cbaf0025000600280090002003200fc0050036002403b80f1001a00ac01c801f012a02b43148fc3104e022c0409294803f0014004808b003e130c0788501005600e400d807700761b44012814702be01d418c90b10c3a416c0214025800a01dc04580f11206209c66480290071007e002800901e2022c0158039003601dc1ac802522a2209c664801f028e00a61768074804b0024040808a803f0014077800901e2022c280801b00ee008c01d859d242d0026002800d005e0174012802d04e6006c0048e3f024204cc3b38e39013638ec38381df1ac2056c79980a10282327a004c00506220024012800d005e017408c8143005a00a400d806b062609cc1148e2522923472004c005001a00bc02e8025005a09cc00f8289013e0bbc004814702be00fa017c005004a00a44cc800d005e108c09c835901de0b2c039813c805f0014014802f02720d64012800d005a09cc00d8e3f0ece03bc1658022805f00140168029003601ac1898999005e0032012c005005a00a400d806b06262664006841b004a03f409c802f8c520bd424b8048804b00ec002800d020600b4014801b00d60c4c263802f011e119c012901f112e051c3748515031623dc0a18fa72386406a012c005083600b4014801b00d60c4c4cc888b111a1f6c5d887fd004a002c2658ad90d5649dc0a3923f062100be01780050052006c0358999005a0c4c1d9814700220d04283841b00c601640068273112e0b0426d86f30de2189c01884bf10f620540f588008063004400586b70d760a643eb8183068500be014801b00d622343fe91d1062100b601580290bd100ae020800c804b00447d081468037006c01280128053065c0064025801a4cbc094821b064a1c0401480608037003408c816502860c9c0be401382320036068800d00a226bc028801f00260ad40588089013a003402b8013056a00ec04480c50036001401688f714360b1c262806f2529006e00982b500660222009c0050026014400f8025005600bc018836f06ce05b409d8133011200f40ef81d9012e006c12a84fe805f00142b682d280570014012859d002600ac2b6802f03a500ae0288331065a00347118e350ea6011a012c013001a01440158331004a013c71a402580a2007c004802503c900ae0098051003e00ac1a182a904be01341c782888057014400f802b0b7e07b40e1804d071e0112015c051065e004c00f800d009600941b083e902da00ac00381d105fe0b7c46e811b0f360ddc3df893e804b013401282970111004e028801f001a1d0c19f80310026016c1f4830d005616fc0b682ff000e16dc2af8067056e00d408d8249047a01e402587c103a23cc476883a480cf0cfc1f485bf061a16041c6804b0236074411382dd047a4b5202dc013067e00340288331016a013e09f8117028d004e028800d0b3a013c0098331194e0e240228135008f011c01d4013809e0cfc006874305c205b409a800705ca046c0db81d90026076a027c00d026600ec2ce8047800a00b4997820b11be23dc369850101fd00c6028832d065e06cc338813b06190096002803105a500360238025001900f67168331065500be10380b0804b001402387a3133201ac01280c500a2039406b80e301ba04e42f483130c520b04447880b173e01f4058802f21ea00140288047004a038c03585e90626039409c8629058222343e780c51332223c4058b9f076e)) (q (ReplayFast.packedGroup 5 0x39407380cf0066004c004859d0076131c47b890310561ff400acfd10415004e0008009008607d400d804f1c6d003e1988000800b0074000c00700120004045803f0a0201d4008803b098a1b4c974882b0ffa001435586dd00f2167400b4005801201d40458005007600fc28092e910561ff400980770dea0c7c28a8018800b00ec00485d3000a02541db808b007e140497488290fb60f3a002c009011600fc2808099002601dc08083f9000a005430e803b001e4ba40a3882d0022218401180270ba600b4048806502c202c44bd4027801201d401d808b098a003c0a3803f0a024ba441587fd1f8e008c00280990aaa05fa011c009011600fc280803b25d220ac3fe801300ee003c0a386f500ea005432481010ea6008c00cc01900e1008e0e08230802b0004002841909f2135404c40058002022c04c801300ee00141fc80e500ca1874203801501de002401f85010076003c9748147105a008c430859d003d0056004850100ba20b443080890075001604c801300ee0fe407280650002022c03a8015000a104400485010076003c369806f028e01e42e986ab00a50056000808b00ea001c0088015002d000604c807500020d64004808b0a02017441587fd013600ea000c009004e0d8c045803f012a00041db8ee0804f0024045803f0a02201441380848003002404a8363096a022c01f801300ee04040c0817b064e13a4000886f0412201409688270736483c807807080431c040f783230589005e077807300150056004803f0a0200ec2ce93448027004c04c8009011600fc2808039002a22444178084801704f40058082802b01fc4c5400980ae029c0468143002a005c06e8009099606b41454009814e005c07280a5015a0024023920f10561ff401d80198a420c4200bd15b014d005600a814301d1003e3838007800e16740a3803b001e0084045850d007e4d1403a400f800e051c0f18117013d001e00781470032001c010804b007600a400b8eca800f051c007801900760c4417786b5000e0a7c02682a6801f003c0a3803b002f1ad4188400f805e051c013850d001e20a4018841b008600f405280eb0082005c0434031828e0c441778085011500be00c80290371009e007882900ce024c0a3801900ae00d400480b1053a140c013805d12860e1200bc00f10da167436f803a801f019c049821d17621f6c2e9814700321c3c0178035049e0114018841b00860cfc075808700f6182c00b85c30156017c0ec800e806b051c08b8020804f008403380930016009c0208573006a012403080170152006c0128e4c806314341e8402f80ae00f4025824e803300640f186ab0b3a) (q (ReplayFast.packedGroup 3 0xc47b80010012130c41587fd007600ac00a4001800623dc04e800501de03ac008800500260b1c00c803b25d2209c414882d100a1f6c43080011216001c0fa8017004a007c00e859d06c6002a003c0070022006c00c86fb03de00841918219004604ac00680df036a07e2006c007006e009c30e81df05e20072000c01925d2209c66480010415000e0028143203648d443380e500aa014401480eb001a000c0078e4e8053029402a80af0141004e0b08012804f00440f780ec802300440034001812e0002004c9030011008e29a8008803b41ac004401b876e002200cc5010011005e00d80008027000400e81930402) (ReplayFast.packedGroup 0 0x402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31802 : (runProg 6 (evenMask 217) (s31802,get4 s31802 0) p31802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  intro h16 h64 h70 h76 h78 h84 h88 h92 h93 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u84 (R u76 Z1447 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1453 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1456 76) 84) 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R (R Z5120 u78 78) u90 90),Z1096,Z1096⟩,⟨Z2025,Z6430,Z2025,Z2025⟩,⟨Z2773,Z7630,Z2773,Z2773⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3875,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1222 u20 20),(R Z5222 u90 90),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2198,Z6787,Z2198,Z2198⟩,⟨Z2871,Z7779,Z2871,Z2871⟩⟩,⟨⟨Z352,(R Z4402 u112 112),Z352,Z352⟩,⟨(R Z1541 u29 29),(R Z5567 u112 112),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 Z2331 45),Z7196,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z775 u80 80),(R (R Z4839 u91 91) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1838,(R (R Z5787 u96 96) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z7457,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,(R (R Z5137 u78 78) u91 91),Z1139,Z1139⟩,⟨Z2052,(R Z6476 u88 88),Z2052,Z2052⟩,⟨Z2796,(R (R Z7659 u64 64) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4121 u78 78),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1313,(R Z5276 u96 96),Z1313,Z1313⟩,⟨(R u107 Z2228 107),(R Z6824 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R Z7807 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4568 u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1612 93),(R (R Z5627 u90 90) u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7242,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3193⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4889 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,(R Z5855 u112 112),Z1876,Z1876⟩,⟨(R Z2650 u20 20),Z7492,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R Z5163 u78 78),Z1160,Z1160⟩,⟨Z2068,Z6585,Z2068,Z2068⟩,⟨Z2822,(R Z7678 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R Z4161 u78 78),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u93 Z1494 93),(R Z5437 u90 90),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2245 43),(R Z6862 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,Z7844,Z2978,Z2978⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4656 u112 112),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1742,(R (R Z5698 u91 91) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z7410 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3210⟩,⟨⟨Z954,(R (R Z5070 u78 78) u124 124),Z954,Z954⟩,⟨(R u109 Z1930 109),Z6198,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z7562,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,(R Z5179 u78 78),Z1194,Z1194⟩,⟨(R Z2100 u112 112),Z6694,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2843,(R Z7711 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z333,(R Z4188 u78 78),Z333,Z333⟩,⟨(R u93 Z1515 93),(R Z5494 u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2313 109),Z7098,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z4761 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1782,(R (R Z5771 u96 96) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z7428 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3292⟩,⟨⟨(R u84 Z1031 84),(R (R Z5102 u78 78) u90 90),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1981,Z6334,Z1981,Z1981⟩,⟨Z2750,(R Z7587 u64 64),Z2750,Z2750⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1102,Z1102⟩,⟨Z2034,Z6442,Z2034,Z2034⟩,⟨Z2777,(R Z7637 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u84 Z179 84),Z3881,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1226 u20 20),(R (R Z5242 u90 90) u112 112),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2202,Z6797,Z2202,Z2202⟩,⟨Z2878,Z7783,Z2878,Z2878⟩⟩,⟨⟨Z360,(R (R Z4450 u90 90) u112 112),Z360,Z360⟩,⟨Z1572,(R Z5577 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z7215 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3175⟩,⟨⟨(R u16 Z781 16),(R Z4862 u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1850,(R (R Z5808 u112 112) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z7466,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R (R Z5151 u78 78) u96 96),Z1148,Z1148⟩,⟨Z2056,(R Z6488 u88 88),Z2056,Z2056⟩,⟨Z2807,(R Z7664 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z239 65),(R Z4132 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,(R Z5287 u112 112),Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z6833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,Z7828,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4572 u96 96) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1623 u91 91) u96 96),(R (R (R Z5644 u90 90) u112 112) u124 124),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u16 Z2453 16),Z7257,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3198⟩,⟨⟨Z883,(R Z4897 u112 112),Z883,Z883⟩,⟨Z1884,(R (R Z5866 u112 112) u124 124),Z1884,Z1884⟩,⟨(R u84 Z2664 84),(R Z7505 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3810,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1167,(R (R Z5167 u78 78) u112 112),Z1167,Z1167⟩,⟨Z2078,Z6590,Z2078,Z2078⟩,⟨Z2830,(R Z7683 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z309,(R Z4166 u78 78),Z309,Z309⟩,⟨(R u93 Z1498 93),(R (R Z5444 u91 91) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2270 107),Z6870,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7850 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4702 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1755,(R Z5755 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z7415,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z968 84),(R (R Z5089 u78 78) u90 90),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1955,(R Z6232 u64 64),Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z7567 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R (R Z5183 u78 78) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6710 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7722 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z340,(R Z4216 u96 96),Z340,Z340⟩,⟨Z1519,(R (R Z5511 u90 90) u96 96),Z1519,Z1519⟩,⟨(R u109 Z2317 109),Z7138,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3105⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4765 u78 78) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u43 Z1793 43),(R Z5775 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),(R Z7432 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z1063 u29 29),(R Z5107 u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u70 Z1987 70),Z6344,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2756,Z7601,Z2756,Z2756⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R (R Z5129 u78 78) u91 91),Z1110,Z1110⟩,⟨Z2043,(R Z6452 u88 88),Z2043,Z2043⟩,⟨Z2781,(R (R Z7642 u64 64) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z185 76),Z3885,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1258,(R Z5268 u96 96),Z1258,Z1258⟩,⟨(R u43 Z2212 43),Z6811,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),Z7788,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4556 u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1580,(R (R Z5608 u90 90) u96 96),Z1580,Z1580⟩,⟨(R u45 Z2339 45),(R Z7229 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z791 16),(R Z4866 u96 96),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1858,(R Z5838 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z7477,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1152,(R (R Z5155 u78 78) u96 96),Z1152,Z1152⟩,⟨Z2060,Z6500,Z2060,Z2060⟩,⟨Z2812,(R Z7669 u88 88),Z2812,Z2812⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4142 u78 78) u91 91),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1327,(R Z5295 u124 124),Z1327,Z1327⟩,⟨(R u107 Z2237 107),Z6849,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2953,Z7834,Z2953,Z2953⟩⟩,⟨⟨Z478,(R (R Z4580 u96 96) u124 124),Z478,Z478⟩,⟨(R u16 Z1639 16),(R (R Z5664 u91 91) u96 96),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2495 49),Z7270,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3202⟩,⟨⟨(R Z907 u20 20),(R (R Z5061 u78 78) u91 91),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u84 Z2673 84),Z7531,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z1186,(R Z5171 u78 78),Z1186,Z1186⟩,⟨Z2085,(R Z6598 u64 64),Z2085,Z2085⟩,⟨Z2834,(R (R Z7687 u64 64) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z323,(R (R Z4171 u78 78) u112 112),Z323,Z323⟩,⟨(R u93 Z1503 93),(R Z5467 u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2299 45),Z6874,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4751 u78 78),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1771,(R Z5761 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z7419,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3244⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z5094 u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R Z1968 u6 6),(R Z6304 u88 88),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2731,(R Z7572 u88 88),Z2731,Z2731⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3861,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1205,(R (R Z5187 u78 78) u124 124),Z1205,Z1205⟩,⟨Z2175,Z6742,Z2175,Z2175⟩,⟨Z2859,(R Z7732 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z344,(R Z4236 u112 112),Z344,Z344⟩,⟨Z1533,(R Z5543 u96 96),Z1533,Z1533⟩,⟨(R u109 Z2322 109),(R Z7144 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u16 Z729 16),(R Z4779 u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u107 Z1815 107),(R (R Z5779 u96 96) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z7438,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3320⟩,⟨⟨Z1071,(R Z5111 u78 78),Z1071,Z1071⟩,⟨Z1996,(R Z6402 u88 88),Z1996,Z1996⟩,⟨Z2762,(R Z7611 u64 64),Z2762,Z2762⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R (R Z5133 u78 78) u91 91) u112 112),Z1128,Z1128⟩,⟨Z2048,(R Z6466 u88 88),Z2048,Z2048⟩,⟨Z2785,(R Z7655 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z206 1),(R Z4010 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1280 u29 29),(R (R Z5272 u96 96) u112 112),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u43 Z2223 43),(R Z6820 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,Z7792,Z2893,Z2893⟩⟩,⟨⟨(R u70 Z380 70),(R Z4562 u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1590,(R (R (R Z5614 u90 90) u96 96) u124 124),Z1590,Z1590⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7236 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4878 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R (R Z5844 u112 112) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z7485 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1156,(R Z5159 u78 78),Z1156,Z1156⟩,⟨Z2064,(R Z6532 u64 64),Z2064,Z2064⟩,⟨Z2818,(R Z7674 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R (R Z4152 u78 78) u96 96),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1377,(R Z5305 u112 112),Z1377,Z1377⟩,⟨(R u107 Z2241 107),Z6853,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2961,(R Z7839 u64 64),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z500 76),(R Z4588 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5668 u91 91) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z7283,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3206⟩,⟨⟨(R u84 Z925 84),(R Z5066 u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u45 Z1899 45),Z6176,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),Z7535,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,(R (R Z5175 u78 78) u124 124),Z1190,Z1190⟩,⟨Z2094,Z6638,Z2094,Z2094⟩,⟨Z2838,Z7701,Z2838,Z2838⟩⟩,⟨⟨Z329,(R (R Z4180 u78 78) u124 124),Z329,Z329⟩,⟨(R u93 Z1509 93),(R Z5471 u96 96),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2308 45),(R Z6882 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z622 45),(R (R Z4756 u78 78) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1776,(R (R Z5765 u96 96) u124 124),Z1776,Z1776⟩,⟨(R u49 Z2524 49),(R Z7423 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3260⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z5098 u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1975,Z6316,Z1975,Z1975⟩,⟨Z2744,(R Z7576 u88 88),Z2744,Z2744⟩,Z3606⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3866,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1215,(R (R Z5191 u78 78) u124 124),Z1215,Z1215⟩,⟨Z2179,Z6759,Z2179,Z2179⟩,⟨(R Z2866 u64 64),(R Z7775 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z348,(R Z4352 u112 112),Z348,Z348⟩,⟨Z1537,(R Z5547 u96 96),Z1537,Z1537⟩,⟨(R u109 Z2326 109),(R Z7190 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z767,(R Z4816 u96 96),Z767,Z767⟩,⟨(R u107 Z1828 107),(R (R Z5783 u96 96) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z7453,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3351⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2018,Z6416,Z2018,Z2018⟩,⟨Z2769,(R Z7622 u64 64),Z2769,Z2769⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1097,(R (R Z5121 u78 78) u90 90),Z1097,Z1097⟩,⟨Z2026,Z6434,Z2026,Z2026⟩,⟨Z2774,(R Z7631 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z176 76),Z3876,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1223 u20 20),(R Z5225 u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2199,Z6789,Z2199,Z2199⟩,⟨Z2872,Z7780,Z2872,Z2872⟩⟩,⟨⟨Z353,(R Z4404 u112 112),Z353,Z353⟩,⟨(R Z1544 u29 29),(R Z5572 u112 112),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u45 Z2332 45),Z7198,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z776,(R Z4859 u96 96),Z776,Z776⟩,⟨Z1841,(R Z5788 u96 96),Z1841,Z1841⟩,⟨(R u49 Z2579 49),Z7459,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1140 70),(R (R Z5148 u78 78) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2053,(R Z6478 u88 88),Z2053,Z2053⟩,⟨Z2797,(R Z7660 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4122 u78 78),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1314,Z5278,Z1314,Z1314⟩,⟨(R u107 Z2229 107),(R Z6825 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2930 113),Z7808,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4569 u96 96) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1613 93),(R (R Z5633 u90 90) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7244,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4894 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,(R Z5856 u112 112),Z1877,Z1877⟩,⟨(R Z2651 u20 20),Z7499,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,(R Z5164 u78 78),Z1161,Z1161⟩,⟨Z2069,Z6586,Z2069,Z2069⟩,⟨Z2823,(R Z7679 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R Z4162 u78 78),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z5438 u90 90) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u43 Z2247 43),Z6863,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R Z7845 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4676 u112 112),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1743,(R (R (R Z5699 u91 91) u112 112) u124 124),Z1743,Z1743⟩,⟨(R u113 Z2512 113),(R Z7411 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3211⟩,⟨⟨(R Z957 u20 20),(R Z5071 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1931 109),Z6214,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z7564,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z5180 u78 78) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2101 u112 112),Z6696,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2844,Z7714,Z2844,Z2844⟩⟩,⟨⟨Z334,(R Z4213 u96 96),Z334,Z334⟩,⟨(R u93 Z1516 93),(R Z5496 u124 124),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2314 109),(R Z7109 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u109 Z659 109),(R Z4762 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1784,(R Z5772 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R Z7429 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R Z5103 u78 78) u91 91),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u70 Z1982 70),Z6336,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2751,Z7598,Z2751,Z2751⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1104,(R (R Z5125 u78 78) u90 90),Z1104,Z1104⟩,⟨Z2035,(R Z6446 u64 64),Z2035,Z2035⟩,⟨Z2778,(R Z7638 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3882,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1227 u20 20),(R Z5243 u90 90),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2203,Z6800,Z2203,Z2203⟩,⟨Z2880,Z7784,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4452 u90 90) u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1577,(R (R Z5578 u112 112) u124 124),Z1577,Z1577⟩,⟨(R u45 Z2336 45),Z7223,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3176⟩,⟨⟨(R u16 Z785 16),(R (R Z4863 u96 96) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1852,(R Z5823 u112 112),Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R Z7467 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1149,Z1149⟩,⟨Z2057,(R (R Z6490 u64 64) u88 88),Z2057,Z2057⟩,⟨Z2809,(R (R Z7666 u64 64) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u70 Z276 70),(R Z4134 u78 78),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1324,Z5291,Z1324,Z1324⟩,⟨(R u107 Z2234 107),Z6834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z7829 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),(R Z4574 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1627,(R (R Z5645 u90 90) u112 112),Z1627,Z1627⟩,⟨(R Z2456 u64 64),Z7259,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3199⟩,⟨⟨(R Z904 u20 20),(R Z5058 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1885,(R (R Z5867 u112 112) u124 124),Z1885,Z1885⟩,⟨Z2666,(R Z7507 u88 88),Z2666,Z2666⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,(R Z5168 u78 78),Z1172,Z1172⟩,⟨Z2079,Z6592,Z2079,Z2079⟩,⟨Z2831,(R (R Z7684 u64 64) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z310,(R Z4168 u78 78),Z310,Z310⟩,⟨(R u93 Z1499 93),(R Z5464 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6871,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7851 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4704 u112 112),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1756,(R (R Z5756 u96 96) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z7416,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u84 Z969 84),(R (R Z5090 u78 78) u91 91),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1964,Z6298,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z7569 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3564⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R Z1199 u88 88),(R (R (R Z5184 u78 78) u112 112) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z7723,Z2852,Z2852⟩⟩,⟨⟨Z341,(R Z4233 u112 112),Z341,Z341⟩,⟨Z1530,(R (R Z5516 u90 90) u112 112),Z1530,Z1530⟩,⟨(R u109 Z2319 109),Z7139,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z683 16),(R Z4766 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u43 Z1801 43),(R (R Z5776 u96 96) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z1064 u29 29),(R Z5108 u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u70 Z1988 70),(R Z6346 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2757,Z7602,Z2757,Z2757⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,(R (R Z5130 u78 78) u91 91),Z1113,Z1113⟩,⟨Z2044,(R Z6458 u88 88),Z2044,Z2044⟩,⟨Z2782,(R Z7652 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u84 Z186 84),Z3886,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1275 u29 29),(R Z5269 u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2213 43),Z6812,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u88 88),Z7789,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z372,(R Z4558 u96 96),Z372,Z372⟩,⟨Z1581,(R (R Z5610 u90 90) u96 96),Z1581,Z1581⟩,⟨(R u109 Z2360 109),(R Z7232 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z792 16),(R Z4867 u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1859,Z5839,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z7478 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1153,(R (R Z5156 u78 78) u96 96),Z1153,Z1153⟩,⟨Z2061,Z6520,Z2061,Z2061⟩,⟨Z2815,(R Z7670 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4149 u78 78) u96 96),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1333 u28 28),(R Z5298 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2238 107),Z6850,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,(R Z7836 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z479,(R Z4582 u96 96),Z479,Z479⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5665 u91 91) u96 96),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2499 49),(R Z7271 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3203⟩,⟨⟨Z908,(R (R Z5063 u78 78) u96 96),Z908,Z908⟩,⟨Z1889,Z6118,Z1889,Z1889⟩,⟨(R Z2675 u124 124),Z7532,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,(R Z5172 u78 78),Z1187,Z1187⟩,⟨Z2087,(R Z6599 u64 64),Z2087,Z2087⟩,⟨Z2835,Z7697,Z2835,Z2835⟩⟩,⟨⟨Z324,(R (R Z4172 u78 78) u112 112),Z324,Z324⟩,⟨(R u93 Z1504 93),(R (R Z5468 u96 96) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2300 45),Z6875,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4753 u78 78),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1772,(R Z5762 u96 96),Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z7420,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3246⟩,⟨⟨(R u84 Z1018 84),(R Z5095 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1969 u6 6),Z6306,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2734,(R Z7573 u88 88),Z2734,Z2734⟩,Z3598⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3862,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1209,(R Z5188 u78 78),Z1209,Z1209⟩,⟨Z2176,Z6746,Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z7769,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z345,(R Z4330 u96 96),Z345,Z345⟩,⟨Z1534,(R Z5544 u96 96),Z1534,Z1534⟩,⟨(R u109 Z2323 109),Z7146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u16 Z732 16),(R Z4803 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u107 Z1818 107),(R (R (R Z5780 u96 96) u112 112) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z7440,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3322⟩,⟨⟨Z1072,(R (R Z5112 u78 78) u124 124),Z1072,Z1072⟩,⟨Z2006,(R Z6404 u88 88),Z2006,Z2006⟩,⟨Z2763,Z7614,Z2763,Z2763⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1129 70),(R (R Z5134 u78 78) u91 91),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2049,(R Z6470 u88 88),Z2049,Z2049⟩,⟨Z2786,(R Z7656 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z207 1),(R Z4012 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),(R Z5273 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2225 43),(R Z6821 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R Z7793 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4563 u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1591,(R (R Z5615 u90 90) u96 96),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7237 u64 64) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3188⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4879,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1873,(R Z5845 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R Z7487 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1157,(R (R Z5160 u78 78) u112 112),Z1157,Z1157⟩,⟨Z2065,Z6578,Z2065,Z2065⟩,⟨Z2819,(R Z7675 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4154 u78 78),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R Z1383 u28 28),(R Z5306 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,(R Z6855 u64 64),Z2242,Z2242⟩,⟨Z2962,(R Z7841 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4604 u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5669 u91 91) u96 96) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z7288,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3207⟩,⟨⟨(R Z934 u90 90),(R Z5067 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1918 109),Z6182,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R Z7538 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,(R Z5176 u78 78),Z1191,Z1191⟩,⟨(R Z2096 u112 112),(R Z6652 u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2839,Z7703,Z2839,Z2839⟩⟩,⟨⟨Z330,(R Z4182 u78 78),Z330,Z330⟩,⟨(R u93 Z1510 93),(R Z5472 u96 96),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2309 45),(R Z6883 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u45 Z625 45),(R (R Z4758 u78 78) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1779,(R Z5768 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z7425 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3261⟩,⟨⟨(R u84 Z1025 84),(R (R Z5099 u78 78) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u70 Z1976 70),Z6328,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2746,(R (R Z7577 u64 64) u88 88),Z2746,Z2746⟩,Z3613⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3868,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1216,(R Z5192 u78 78),Z1216,Z1216⟩,⟨Z2180,Z6780,Z2180,Z2180⟩,⟨Z2867,Z7776,Z2867,Z2867⟩⟩,⟨⟨Z349,(R Z4372 u90 90),Z349,Z349⟩,⟨Z1538,(R (R Z5548 u96 96) u124 124),Z1538,Z1538⟩,⟨(R u109 Z2327 109),Z7191,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z772 u80 80),(R Z4821 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u107 Z1830 107),(R Z5784 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z7454,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3352⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2020,Z6418,Z2020,Z2020⟩,⟨Z2770,Z7623,Z2770,Z2770⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1099,(R (R (R Z5122 u78 78) u90 90) u112 112),Z1099,Z1099⟩,⟨Z2029,Z6436,Z2029,Z2029⟩,⟨Z2775,(R Z7632 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u84 Z177 84),Z3878,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1224 u20 20),(R Z5230 u112 112),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2200,(R Z6792 u64 64),Z2200,Z2200⟩,⟨Z2874,(R Z7781 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4430 u90 90) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1554 93),Z5573,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2333 45),Z7200,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z779 16),(R Z4860 u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1843,Z5792,Z1843,Z1843⟩,⟨(R u49 Z2588 49),(R Z7460 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1141 70),(R (R Z5149 u78 78) u96 96),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2054,(R Z6480 u88 88),Z2054,Z2054⟩,⟨Z2804,(R Z7661 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z232 65),(R Z4124 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R Z5280 u112 112),Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R Z6827 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),(R Z7817 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4570 u96 96) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1614 93),(R (R Z5638 u90 90) u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7246,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3196⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4895 u112 112) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,Z5859,Z1879,Z1879⟩,⟨Z2660,(R Z7500 u64 64),Z2660,Z2660⟩,Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3799,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1163,(R Z5165 u78 78),Z1163,Z1163⟩,⟨Z2072,Z6587,Z2072,Z2072⟩,⟨Z2827,(R (R Z7681 u64 64) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z300,(R Z4163 u78 78),Z300,Z300⟩,⟨(R u93 Z1496 93),(R Z5439 u90 90),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u43 Z2248 43),Z6865,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2993 u124 124),(R Z7847 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4698 u112 112) u124 124),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1744,(R (R Z5701 u91 91) u112 112),Z1744,Z1744⟩,⟨(R u113 Z2513 113),Z7412,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z958 u20 20),(R Z5072 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1939,Z6218,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R Z7565 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R Z5181 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6700 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z7719,Z2846,Z2846⟩⟩,⟨⟨Z335,(R Z4214 u96 96),Z335,Z335⟩,⟨(R u93 Z1517 93),(R (R Z5500 u112 112) u124 124),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2315 109),(R Z7116 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4763 u78 78) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u43 Z1789 43),(R Z5773 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R Z7430 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5105 u78 78) u96 96),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u70 Z1984 70),Z6340,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2754,Z7599,Z2754,Z2754⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,(R (R Z5126 u78 78) u90 90),Z1106,Z1106⟩,⟨Z2038,(R Z6448 u64 64),Z2038,Z2038⟩,⟨Z2779,(R Z7639 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z182 76),Z3883,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1254,(R (R Z5248 u91 91) u96 96),Z1254,Z1254⟩,⟨Z2204,(R Z6806 u88 88),Z2204,Z2204⟩,⟨Z2883,(R Z7786 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z363,(R (R Z4474 u91 91) u96 96),Z363,Z363⟩,⟨Z1578,(R Z5579 u112 112),Z1578,Z1578⟩,⟨(R u45 Z2337 45),(R Z7226 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z786 16),(R Z4864 u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1853,(R (R Z5829 u112 112) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z7470,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1150,(R (R Z5153 u78 78) u96 96),Z1150,Z1150⟩,⟨Z2058,(R (R Z6492 u64 64) u88 88),Z2058,Z2058⟩,⟨Z2810,(R Z7667 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u70 Z277 70),(R Z4136 u78 78),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1325,(R Z5293 u112 112),Z1325,Z1325⟩,⟨(R u107 Z2235 107),Z6835,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,(R Z7832 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z455,(R Z4575 u96 96),Z455,Z455⟩,⟨(R u16 Z1628 16),(R (R Z5646 u90 90) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2490 49),Z7263,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3200⟩,⟨⟨(R Z905 u20 20),(R Z5059 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1886,Z5978,Z1886,Z1886⟩,⟨(R u84 Z2667 84),(R Z7510 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1173,(R (R Z5169 u78 78) u124 124),Z1173,Z1173⟩,⟨Z2081,Z6596,Z2081,Z2081⟩,⟨Z2832,(R Z7685 u88 88),Z2832,Z2832⟩⟩,⟨⟨Z320,(R (R Z4169 u78 78) u112 112),Z320,Z320⟩,⟨(R u93 Z1500 93),(R Z5465 u96 96),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6872,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7852 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4706 u112 112),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1768,(R Z5757 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z7417,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3239⟩,⟨⟨(R u84 Z972 84),(R (R Z5092 u78 78) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1965 u6 6),Z6300,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2725 113),(R Z7570 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1203,(R (R Z5185 u78 78) u112 112),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6733,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z7728,Z2853,Z2853⟩⟩,⟨⟨Z342,(R Z4234 u112 112),Z342,Z342⟩,⟨Z1531,(R Z5517 u90 90),Z1531,Z1531⟩,⟨(R u109 Z2320 109),Z7140,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z696 u6 6),(R Z4767 u78 78),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u43 Z1802 43),(R Z5777 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2551 113),Z7435,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z1065,(R Z5109 u78 78),Z1065,Z1065⟩,⟨(R u70 Z1989 70),(R Z6348 u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2759,(R Z7604 u64 64),Z2759,Z2759⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1126,(R (R Z5131 u78 78) u91 91),Z1126,Z1126⟩,⟨Z2046,(R Z6460 u88 88),Z2046,Z2046⟩,⟨Z2783,(R Z7653 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z3978 u78 78),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1276 u29 29),(R Z5270 u96 96),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2214 43),Z6814,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u88 88),(R Z7790 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4560 u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1582,(R (R Z5611 u90 90) u96 96),Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R Z7233 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u16 Z793 16),Z4868,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1862,Z5842,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z7479,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R Z5157 u78 78),Z1154,Z1154⟩,⟨Z2062,Z6528,Z2062,Z2062⟩,⟨Z2816,(R (R Z7672 u64 64) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u70 Z289 70),(R (R Z4150 u78 78) u96 96),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1371,(R Z5303 u112 112),Z1371,Z1371⟩,⟨(R u107 Z2239 107),Z6851,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,Z7837,Z2959,Z2959⟩⟩,⟨⟨(R Z485 u12 12),(R Z4584 u96 96),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5666 u91 91) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z7281,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3204⟩,⟨⟨(R u84 Z921 84),(R Z5064 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1890,Z6148,Z1890,Z1890⟩,⟨Z2681,Z7533,Z2681,Z2681⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1188,(R (R Z5173 u78 78) u112 112),Z1188,Z1188⟩,⟨Z2088,(R Z6600 u64 64),Z2088,Z2088⟩,⟨Z2836,Z7699,Z2836,Z2836⟩⟩,⟨⟨Z325,(R Z4174 u78 78),Z325,Z325⟩,⟨(R u93 Z1506 93),(R Z5469 u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2306 45),Z6879,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4754 u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1774,(R (R Z5763 u96 96) u112 112),Z1774,Z1774⟩,⟨Z2522,Z7421,Z2522,Z2522⟩,Z3255⟩,⟨⟨(R u84 Z1019 84),(R Z5096 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1972,Z6308,Z1972,Z1972⟩,⟨Z2736,(R Z7574 u88 88),Z2736,Z2736⟩,Z3601⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3863,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1210,(R Z5189 u78 78),Z1210,Z1210⟩,⟨Z2177,(R Z6747 u64 64),Z2177,Z2177⟩,⟨(R Z2864 u64 64),Z7771,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z346,(R Z4332 u96 96),Z346,Z346⟩,⟨Z1535,(R Z5545 u96 96),Z1535,Z1535⟩,⟨(R u109 Z2324 109),(R Z7162 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z750,(R Z4808 u112 112),Z750,Z750⟩,⟨(R u107 Z1819 107),(R (R Z5781 u96 96) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z7442,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3325⟩,⟨⟨(R u93 Z1076 93),(R Z5113 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2015,Z6406,Z2015,Z2015⟩,⟨Z2764,(R Z7617 u64 64),Z2764,Z2764⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1131 70),(R (R (R Z5135 u78 78) u91 91) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2050,(R Z6472 u88 88),Z2050,Z2050⟩,⟨Z2787,(R Z7657 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4030 u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5274 u96 96) u124 124),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2226 107),(R Z6822 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),(R Z7795 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,(R Z4564 u96 96),Z386,Z386⟩,⟨Z1592,(R (R Z5616 u90 90) u96 96),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7239,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3189⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4884 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1874,(R Z5853 u112 112),Z1874,Z1874⟩,⟨Z2628,(R Z7488 u64 64),Z2628,Z2628⟩,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3774,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1158,(R Z5161 u78 78),Z1158,Z1158⟩,⟨Z2066,Z6580,Z2066,Z2066⟩,⟨Z2820,(R Z7676 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u70 Z296 70),(R Z4158 u78 78),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R Z1385 u28 28),(R Z5418 u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),Z6857,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2965,(R Z7842 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4632 u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5670 u91 91) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7289 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3208⟩,⟨⟨Z936,(R (R Z5068 u78 78) u112 112),Z936,Z936⟩,⟨(R u109 Z1924 109),(R Z6186 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2700 49),(R Z7545 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R Z5177 u78 78),Z1192,Z1192⟩,⟨(R Z2097 u112 112),Z6674,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2840,(R Z7704 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z331,(R Z4184 u78 78),Z331,Z331⟩,⟨(R u93 Z1513 93),Z5484,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2311 45),(R Z7070 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u45 Z627 45),(R Z4759 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1780,(R (R Z5769 u96 96) u112 112),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z7426 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3262⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z5100 u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u70 Z1979 70),Z6330,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2748,Z7582,Z2748,Z2748⟩,Z3614⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3873,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1217,(R Z5212 u96 96),Z1217,Z1217⟩,⟨Z2196,(R Z6781 u88 88),Z2196,Z2196⟩,⟨Z2868,Z7777,Z2868,Z2868⟩⟩,⟨⟨Z350,(R Z4382 u96 96),Z350,Z350⟩,⟨Z1539,(R Z5550 u96 96),Z1539,Z1539⟩,⟨(R u109 Z2328 109),Z7193,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z773 u80 80),(R (R Z4828 u90 90) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1833,(R Z5785 u96 96),Z1833,Z1833⟩,⟨Z2574,Z7455,Z2574,Z2574⟩,Z3353⟩,⟨⟨Z1091,(R (R Z5118 u78 78) u90 90),Z1091,Z1091⟩,⟨Z2021,Z6422,Z2021,Z2021⟩,⟨Z2771,Z7628,Z2771,Z2771⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,(R (R Z5123 u78 78) u90 90),Z1100,Z1100⟩,⟨Z2032,Z6438,Z2032,Z2032⟩,⟨Z2776,(R Z7634 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z178 76),Z3880,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1225,(R (R Z5237 u90 90) u96 96),Z1225,Z1225⟩,⟨Z2201,(R Z6794 u88 88),Z2201,Z2201⟩,⟨Z2877,Z7782,Z2877,Z2877⟩⟩,⟨⟨Z359,(R (R Z4432 u90 90) u96 96),Z359,Z359⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z5576,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u45 Z2334 45),(R Z7201 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3158⟩,⟨⟨(R u16 Z780 16),(R Z4861 u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1849,(R Z5802 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2590 49),Z7464,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),(R (R Z5150 u78 78) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2055,(R Z6486 u88 88),Z2055,Z2055⟩,⟨Z2805,(R Z7663 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z233 65),(R Z4130 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z5281,Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R (R Z6828 u64 64) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),Z7823,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4571 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1618,(R (R Z5643 u90 90) u112 112),Z1618,Z1618⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7247 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3197⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4896 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1882,(R (R Z5863 u112 112) u124 124),Z1882,Z1882⟩,⟨(R u84 Z2661 84),(R Z7503 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3800,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1164,(R Z5166 u78 78),Z1164,Z1164⟩,⟨Z2076,Z6588,Z2076,Z2076⟩,⟨Z2828,(R Z7682 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z308,(R Z4164 u78 78),Z308,Z308⟩,⟨(R u93 Z1497 93),(R (R Z5440 u90 90) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2250 43),Z6869,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7848 u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4700 u112 112) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1754,(R Z5754 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z7414,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z959 u20 20),(R Z5088 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1943,(R Z6230 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z7566 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R Z5182 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6706 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z7721,Z2847,Z2847⟩⟩,⟨⟨Z336,(R Z4215 u96 96),Z336,Z336⟩,⟨(R u93 Z1518 93),(R Z5501 u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2316 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4764 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u43 Z1792 43),(R (R Z5774 u96 96) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R Z7431 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z1042,(R Z5106 u78 78),Z1042,Z1042⟩,⟨(R u70 Z1985 70),Z6342,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2755,Z7600,Z2755,Z2755⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R (R (R Z5128 u78 78) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2041,(R Z6450 u88 88),Z2041,Z2041⟩,⟨Z2780,(R Z7641 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3884,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1257,(R (R Z5253 u91 91) u112 112),Z1257,Z1257⟩,⟨Z2206,Z6809,Z2206,Z2206⟩,⟨(R Z2888 u88 88),Z7787,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4554 u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1579,(R (R (R Z5588 u90 90) u91 91) u96 96),Z1579,Z1579⟩,⟨(R u45 Z2338 45),(R Z7227 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z787 16),(R (R Z4865 u96 96) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1856,(R Z5831 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z7475,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R (R (R Z5154 u78 78) u96 96) u124 124),Z1151,Z1151⟩,⟨Z2059,Z6498,Z2059,Z2059⟩,⟨Z2811,(R Z7668 u88 88),Z2811,Z2811⟩⟩,⟨⟨(R u70 Z283 70),(R (R Z4138 u78 78) u90 90),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1326,Z5294,Z1326,Z1326⟩,⟨(R u107 Z2236 107),Z6848,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2950,Z7833,Z2950,Z2950⟩⟩,⟨⟨Z459,(R (R Z4578 u96 96) u124 124),Z459,Z459⟩,⟨(R u16 Z1633 16),(R (R Z5663 u91 91) u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2491 49),(R Z7264 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3201⟩,⟨⟨(R Z906 u20 20),(R (R Z5060 u78 78) u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1887,Z6006,Z1887,Z1887⟩,⟨(R u84 Z2670 84),(R Z7521 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1185,(R Z5170 u78 78),Z1185,Z1185⟩,⟨Z2082,(R Z6597 u64 64),Z2082,Z2082⟩,⟨Z2833,(R (R Z7686 u64 64) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z321,(R (R Z4170 u78 78) u112 112),Z321,Z321⟩,⟨(R u93 Z1501 93),(R Z5466 u96 96),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2298 45),(R Z6873 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2999⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4708 u112 112),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1769,(R (R Z5758 u96 96) u124 124),Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z7418,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3242⟩,⟨⟨(R Z988 u91 91),(R Z5093 u78 78),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1967 u6 6),(R Z6302 u88 88),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2726 113),(R Z7571 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3575⟩⟩,⟨⟨⟨Z154,Z3860,Z154,Z154⟩,⟨Z1204,(R (R Z5186 u78 78) u112 112),Z1204,Z1204⟩,⟨Z2155,Z6739,Z2155,Z2155⟩,⟨Z2856,(R Z7729 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z343,(R Z4235 u112 112),Z343,Z343⟩,⟨Z1532,(R (R Z5527 u91 91) u112 112),Z1532,Z1532⟩,⟨(R u109 Z2321 109),Z7141,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z724,(R Z4774 u96 96),Z724,Z724⟩,⟨Z1807,(R Z5778 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2552 113),Z7436,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3318⟩,⟨⟨(R u93 Z1070 93),(R (R Z5110 u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1990,Z6350,Z1990,Z1990⟩,⟨Z2760,Z7608,Z2760,Z2760⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1127 70),(R (R Z5132 u78 78) u91 91),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2047,(R Z6464 u88 88),Z2047,Z2047⟩,⟨Z2784,(R Z7654 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z194,(R Z3980 u78 78),Z194,Z194⟩,⟨(R Z1279 u29 29),(R Z5271 u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2222 43),(R Z6817 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2892 u88 88),Z7791,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z376 u6 6),(R Z4561 u96 96),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1589,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2363 109),(R Z7234 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3185⟩,⟨⟨(R u16 Z797 16),Z4872,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1864,(R Z5843 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z7484,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R Z5158 u78 78),Z1155,Z1155⟩,⟨Z2063,(R Z6530 u64 64),Z2063,Z2063⟩,⟨Z2817,(R Z7673 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u70 Z292 70),(R (R Z4151 u78 78) u96 96),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1374,(R (R Z5304 u112 112) u124 124),Z1374,Z1374⟩,⟨(R u107 Z2240 107),Z6852,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2960,Z7838,Z2960,Z2960⟩⟩,⟨⟨(R u76 Z489 76),(R Z4586 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5667 u91 91) u96 96) u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7282 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3205⟩,⟨⟨(R u84 Z922 84),(R Z5065 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u45 Z1892 45),Z6174,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z7534,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1189,(R Z5174 u78 78),Z1189,Z1189⟩,⟨Z2091,Z6604,Z2091,Z2091⟩,⟨Z2837,Z7700,Z2837,Z2837⟩⟩,⟨⟨Z328,(R (R Z4178 u78 78) u124 124),Z328,Z328⟩,⟨(R u93 Z1507 93),(R (R Z5470 u96 96) u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2307 45),(R Z6880 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z618,(R (R Z4755 u78 78) u90 90),Z618,Z618⟩,⟨Z1775,(R Z5764 u96 96),Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R Z7422 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3258⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R Z5097 u78 78) u112 112),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u70 Z1973 70),Z6314,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2742,(R Z7575 u88 88),Z2742,Z2742⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3864,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1211,(R (R Z5190 u78 78) u124 124),Z1211,Z1211⟩,⟨Z2178,Z6758,Z2178,Z2178⟩,⟨(R Z2865 u64 64),Z7772,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z347,(R Z4350 u112 112),Z347,Z347⟩,⟨Z1536,(R (R Z5546 u96 96) u112 112),Z1536,Z1536⟩,⟨(R u109 Z2325 109),Z7189,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z764,(R Z4814 u91 91),Z764,Z764⟩,⟨(R u107 Z1827 107),(R (R Z5782 u96 96) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R Z7443 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3328⟩,⟨⟨(R u93 Z1077 93),(R Z5114 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2017,Z6414,Z2017,Z2017⟩,⟨Z2768,Z7619,Z2768,Z2768⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1138 70),(R (R Z5136 u78 78) u91 91),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2051,(R Z6474 u88 88),Z2051,Z2051⟩,⟨Z2795,(R Z7658 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4032 u112 112),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1312,(R Z5275 u96 96),Z1312,Z1312⟩,⟨(R u107 Z2227 107),(R Z6823 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),(R Z7796 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4566 u96 96),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1596 u29 29),(R (R Z5620 u90 90) u112 112),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7240,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3191⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4885,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R (R Z5854 u112 112) u124 124),Z1875,Z1875⟩,⟨Z2645,(R Z7489 u88 88),Z2645,Z2645⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1159,(R (R Z5162 u78 78) u124 124),Z1159,Z1159⟩,⟨Z2067,Z6582,Z2067,Z2067⟩,⟨Z2821,(R (R Z7677 u64 64) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R Z4160 u78 78),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z5433 u90 90) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2244 43),Z6861,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2971,Z7843,Z2971,Z2971⟩⟩,⟨⟨(R u43 Z531 43),(R Z4654 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1731,(R (R Z5671 u91 91) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z7292 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3209⟩,⟨⟨Z953,(R Z5069 u78 78),Z953,Z953⟩,⟨(R u109 Z1925 109),Z6190,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z7557,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z5178 u78 78) u112 112),Z1193,Z1193⟩,⟨(R Z2099 u112 112),Z6676,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2841,Z7710,Z2841,Z2841⟩⟩,⟨⟨Z332,(R Z4186 u78 78),Z332,Z332⟩,⟨(R u93 Z1514 93),Z5490,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2312 45),Z7086,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u45 Z633 45),(R Z4760 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1781,(R Z5770 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z7427 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3263⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R Z5101 u78 78),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1980,Z6332,Z1980,Z1980⟩,⟨Z2749,Z7584,Z2749,Z2749⟩,Z3615⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,⟨Z1221,(R Z5217 u112 112),Z1221,Z1221⟩,⟨Z2197,Z6784,Z2197,Z2197⟩,⟨Z2869,Z7778,Z2869,Z2869⟩⟩,⟨⟨Z351,(R Z4384 u96 96),Z351,Z351⟩,⟨(R Z1540 u29 29),Z5566,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u45 Z2330 45),Z7194,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z774 u80 80),(R (R Z4833 u90 90) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1837,(R (R Z5786 u96 96) u124 124),Z1837,Z1837⟩,⟨Z2575,Z7456,Z2575,Z2575⟩,Z3357⟩,⟨⟨Z1095,(R (R Z5119 u78 78) u90 90),Z1095,Z1095⟩,⟨Z2022,Z6426,Z2022,Z2022⟩,⟨Z2772,(R Z7629 u64 64),Z2772,Z2772⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31802 ok31802)
