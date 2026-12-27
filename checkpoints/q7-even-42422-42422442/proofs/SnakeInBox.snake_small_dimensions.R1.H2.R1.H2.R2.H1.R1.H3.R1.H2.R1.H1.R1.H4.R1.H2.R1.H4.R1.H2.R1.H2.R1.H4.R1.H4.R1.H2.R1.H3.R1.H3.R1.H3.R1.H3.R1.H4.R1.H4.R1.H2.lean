import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s30659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 2080579601) (lf 6641584554839210524696) (lf 2080579601) (lf 2080579601)) (node (lf 12282388631) (lf 7379535394676855488558) (lf 12282388631) (lf 12282388631)) (node (lf 1876163) (lf 1153025968144105492) (lf 1876163) (lf 1876163))) (node (node (lf 40134926082057) (lf 878297594512916496) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 92364077334556) (lf 128104984289447) (lf 128104984289447)) (node (lf 34638576148511) (lf 9371873836529263165504) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925227) (lf 8707655927592038826022) (lf 1925227) (lf 1925227))) (node (node (lf 96216999387271) (lf 837768497676632116) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062946280693907596) (lf 7084306415907579953182) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 98531217785703672605851654) (lf 7674728314962298044424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852433461) (lf 8560226095687728234544) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 6641584550441164013584) (lf 29139004497941) (lf 29139004497941)) (node (lf 91880723694654925561987088) (lf 7084387486198430908456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436448841) (lf 8781587004781436207116) (lf 5436448841) (lf 5436448841)) (node (lf 3293455) (lf 1153055660864077932) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 9371720692151699734552) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953493673) (lf 1144009971320127534) (lf 12953493673) (lf 12953493673)) (node (lf 7047258149) (lf 8560036937906308562980) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454313395251101828) (lf 1144021517937393688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90068884532267570048622626) (lf 837765192095219740) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200686117047) (lf 7231754255613330292744) (lf 140200686117047) (lf 140200686117047)) (node (lf 130307833233580) (lf 9003056034351061729318) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 927847081589628992) (lf 1187857) (lf 1187857)) (node (lf 34637770743823) (lf 783713202218582046) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595147973) (lf 6272532573176966791180) (lf 128106595147973) (lf 128106595147973)) (node (lf 1693418338862825560) (lf 1153025970157371442) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 98966248267908) (lf 6641611572038928285712) (lf 98966248267908) (lf 98966248267908)) (node (lf 32439284441139) (lf 6715398563727063498796) (lf 32439284441139) (lf 32439284441139)) (node (lf 974937) (lf 7674584203072756809742) (lf 974937) (lf 974937)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7379535382582227583000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911276715) (lf 98961684267060) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369543845) (lf 8781442902787499622436) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 107215269134364) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 864791188308672540) (lf 1417261) (lf 1417261)) (node (lf 9371810785588751548574) (lf 8560027915313891016712) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140203773452463) (lf 8707718980185845383210) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44533509398541) (lf 684626310076760080) (lf 44533509398541) (lf 44533509398541)) (node (lf 131404458762415) (lf 864777995511398430) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769480) (lf 6493992581253686394892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 14093884496544902529118) (lf 9003083069142965534782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677893641) (lf 7600896307069098344464) (lf 1677893641) (lf 1677893641)) (node (lf 8929061900174174208146) (lf 7084387488397454164012) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385289) (lf 8560081961807954444302) (lf 5973385289) (lf 5973385289)) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 810734797835190300) (lf 1384489) (lf 1384489)) (node (lf 434221) (lf 7379562422871689527354) (lf 434221) (lf 434221)) (node (lf 1908841) (lf 8781587017975575740452) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 107212987531294) (lf 1171471) (lf 1171471)) (node (lf 3020201997) (lf 1144019866924613660) (lf 3020201997) (lf 3020201997)) (node (lf 1613893) (lf 6567833598545164107784) (lf 1613893) (lf 1613893)) (node (lf 7047094321) (lf 7231925414389403238448) (lf 7047094321) (lf 7047094321))) (node (node (lf 792713258540826760) (lf 837748699420655632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715618958) (lf 6641611585233067819048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 1153014972490792972) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 3227907) (lf 8781695128555888640080) (lf 3227907) (lf 3227907))) (node (node (lf 237581) (lf 900803493189877784) (lf 237581) (lf 237581)) (node (lf 99517816152213) (lf 1144008871808434220) (lf 99517816152213) (lf 99517816152213)) (node (lf 1040479) (lf 1153055654555844622) (lf 1040479) (lf 1040479)) (lf 3350935)))) (node (node (node (node (lf 90119) (lf 3408207) (lf 90119) (lf 90119)) (node (lf 4362313753) (lf 7379454317788934766616) (lf 4362313753) (lf 4362313753)) (node (lf 16577454263) (lf 9371783754641110941742) (lf 16577454263) (lf 16577454263)) (node (lf 1892547) (lf 9003056024455457079316) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499207) (lf 1144021517400522768) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 783720896249823260) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638307647519) (lf 1144024264971288648) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040960235) (lf 8560090982201348735014) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198713999) (lf 864791194952532022) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189349415) (lf 6420241643651337650206) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 8781587002582412951560) (lf 15503843527) (lf 15503843527)) (node (lf 16443654324) (lf 1153035865627951152) (lf 16443654324) (lf 16443654324))) (node (node (lf 46731190509573) (lf 756683907872915472) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751783081) (lf 837761895305265192) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912858284177) (lf 9003056020057410568204) (lf 114912858284177) (lf 114912858284177)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 783709903683698712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864791196094234776) (lf 819754093865517108) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 7852564549) (lf 6494019616045590200356) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 95668450738204) (lf 1006739467) (lf 1006739467)) (node (lf 102816082665643) (lf 927837185984806940) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309487) (lf 9002641686692668473352) (lf 105015911309487) (lf 105015911309487)) (node (lf 1957999) (lf 9003083055948826001446) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 1144021520621748288) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585063) (lf 810734799982854174) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013061) (lf 8707502790911056789516) (lf 119311039013061) (lf 119311039013061)) (node (lf 206716105719896) (lf 1153049059901898802) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 3691241495) (lf 9371729694952907980816) (lf 3691241495) (lf 3691241495)) (node (lf 92487031319406406334308386) (lf 783720898263105580) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974919) (lf 1153011674090078222) (lf 974919) (lf 974919)) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 7379562404179991855128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12550815914) (lf 1144013269855010868) (lf 12550815914) (lf 12550815914)) (node (lf 7047274535) (lf 9002812838871671652388) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 10939367452) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 100061195714588) (lf 59926672416811) (lf 59926672416811)) (node (lf 532543) (lf 1153011673687425032) (lf 532543) (lf 532543)) (node (lf 1076488969238724782) (lf 8560226092389193351210) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436219409) (lf 6641512492847125954576) (lf 5436219409) (lf 5436219409)) (node (lf 131403384971431) (lf 86867056361502) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 8560027917512914272268) (lf 59928551710789) (lf 59928551710789)) (node (lf 141304358953199) (lf 8781587035567761784900) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10268876937) (lf 864770298930003984) (lf 10268876937) (lf 10268876937)) (node (lf 3557187605) (lf 9371783753541599313964) (lf 3557187605) (lf 3557187605)) (node (lf 5973286937) (lf 8707718964792682594318) (lf 5973286937) (lf 5973286937)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 900806791724777500) (lf 26940786663433) (lf 26940786663433)) (node (lf 1564735) (lf 9371810782835944980538) (lf 1564735) (lf 1564735)) (node (lf 860233) (lf 8781695104366632828964) (lf 860233) (lf 860233))) (node (node (lf 25840603750411) (lf 864783498371137576) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390292645) (lf 1144024264971190300) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734412128261) (lf 8560081958509419560968) (lf 46734412128261) (lf 46734412128261)) (node (lf 1657385142991847472) (lf 7231979457584931782704) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 936845489248256136) (lf 927820693310242832) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 26941189333009) (lf 783718699239850024) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405666967695) (lf 8707655913298387664908) (lf 131405666967695) (lf 131405666967695)) (node (lf 3293443) (lf 9003074071839315427408) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 1143997876691763224) (lf 4228112407) (lf 4228112407)) (node (lf 16443154581) (lf 6862999539014284247086) (lf 16443154581) (lf 16443154581)) (node (lf 17181638864) (lf 9002749779680795328532) (lf 17181638864) (lf 17181638864)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 319523) (lf 6641602569237720039448) (lf 319523) (lf 319523)) (node (lf 105015642841239) (lf 864786791604420654) (lf 105015642841239) (lf 105015642841239)) (node (lf 1925283) (lf 1153051256911921172) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 864780748853870616) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 864785690750451740) (lf 128104447385737) (lf 128104447385737)) (node (lf 96111964126363120197550110) (lf 140749300195376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 893035) (lf 1153025969352065062) (lf 893035) (lf 893035))) (node (node (lf 113810124955783) (lf 864793393975787578) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637904994343) (lf 774706002426953758) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259970569) (lf 8781695088973470040072) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 1153049059767681072) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 6715389541134645952528) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766673) (lf 7600923341861002149928) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 1153051256375050252) (lf 696403) (lf 696403)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 7084360455804573614104) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565331456152) (lf 9371783757939645825076) (lf 105565331456152) (lf 105565331456152)) (node (lf 16443580645) (lf 8707628904894762926116) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 98966985670684) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 837768490630152220) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866543) (lf 6493920521460625080328) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449927727) (lf 8560081977201117233194) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 1144024269602144328) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510375) (lf 819741999237611550) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 6493920523659648335884) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007723) (lf 8560172060188781084734) (lf 1007723) (lf 1007723))) (node (node (lf 12282175639) (lf 810727103401459728) (lf 12282175639) (lf 12282175639)) (node (lf 102816485367955) (lf 7084360466799689891884) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777863) (lf 7674611224670521081870) (lf 1777863) (lf 1777863)) (lf 3260715))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196615) (lf 9371810764144247308312) (lf 96218610196615) (lf 96218610196615)) (node (lf 3959857181) (lf 864791189114060854) (lf 3959857181) (lf 3959857181)) (node (lf 16577798375) (lf 8707718976887310499876) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 5637431324) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234859) (lf 102259682131996) (lf 7315234859) (lf 7315234859)) (node (lf 17248559295) (lf 7010510420318724866056) (lf 17248559295) (lf 17248559295)) (node (lf 7449976913) (lf 8707908131370195288106) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059469) (lf 684626313834856464) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015105872015) (lf 6420241649148895789096) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124497688531386436) (lf 6494001588452941152268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140754603065534) (lf 8781695121958818873412) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 2080612379) (lf 711652306021744664) (lf 2080612379) (lf 2080612379)) (node (lf 64324987412501) (lf 864785692092792876) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564270233) (lf 9002947934765865107470) (lf 14564270233) (lf 14564270233)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 878285499884830736) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 1144001175226662940) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956091) (lf 900825483691229248) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608430249) (lf 9003074047650059616292) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 94568939356204) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739125925) (lf 113255335444508) (lf 130303739125925) (lf 130303739125925)) (node (lf 125907571875973) (lf 1153018270757289992) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443662515) (lf 8781505959779352690736) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 6346391609265000529936) (lf 10134659219) (lf 10134659219)) (node (lf 3288719377) (lf 7084360464600666636328) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416623758) (lf 8560145011103226118156) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 3227913) (lf 8781713156148537688168) (lf 3227913) (lf 3227913))) (node (node (lf 10671538318) (lf 6641539518842936737816) (lf 10671538318) (lf 10671538318)) (node (lf 34638307680295) (lf 6863008546213539004462) (lf 34638307680295) (lf 34638307680295)) (node (lf 876647) (lf 7674638249566820237332) (lf 876647) (lf 876647)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 7379472332187444281368) (lf 1368227) (lf 1368227)) (node (lf 12282405017) (lf 900815588623450158) (lf 12282405017) (lf 12282405017)) (node (lf 1876069) (lf 6494001601647080685604) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 927848735823216664) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749897) (lf 94563637493788) (lf 15637749897) (lf 15637749897)) (node (lf 106115691405471) (lf 1099008059235991647) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315497005) (lf 8781587019075087368230) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 1144021520219095098) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61027123601455) (lf 6641611579735509680158) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135754491495030974873608) (lf 9003074032256896827400) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 17114783987) (lf 9003083061446384140336) (lf 17114783987) (lf 17114783987))) (node (node (lf 83572884127876) (lf 774698305845559312) (lf 83572884127876) (lf 83572884127876)) (node (lf 797232803100295312) (lf 900812290088566824) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 6125057700878335901710) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 7084369463003828371480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341803) (lf 864790090139303988) (lf 4228341803) (lf 4228341803)) (node (lf 15906676933) (lf 7231916400593078714404) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 102265520603164) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810658) (lf 927840484519739420) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551833759) (lf 6493992579054663139336) (lf 140200551833759) (lf 140200551833759)) (node (lf 69826438094895) (lf 1153018273038991402) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175837705) (lf 139651063988300) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015240155303) (lf 9371783745845017919518) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769540) (lf 9002677717688710758412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007725) (lf 8707908142365311565886) (lf 1007725) (lf 1007725))) (node (node (lf 12282224791) (lf 819734302656217104) (lf 12282224791) (lf 12282224791)) (node (lf 133603213598867) (lf 6863008545114027376684) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630359) (lf 6567833601843698991118) (lf 1630359) (lf 1630359)) (lf 3457327))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 1143997876692221976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 532533) (lf 100061195894838) (lf 532533) (lf 532533)) (node (lf 16040911047) (lf 8707745998485074772004) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 139651063988252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416805) (lf 900825483422728220) (lf 59926672416805) (lf 59926672416805)) (node (lf 565315) (lf 8781397851398063046664) (lf 565315) (lf 565315)) (node (lf 7449747505) (lf 9003074050948594499626) (lf 7449747505) (lf 7449747505))) (node (node (lf 97316510998665) (lf 774698303697944592) (lf 97316510998665) (lf 97316510998665)) (node (lf 7010555477762724118670) (lf 7379472340983537303592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124497688531337228) (lf 6494019602851450667020) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 3162371) (lf 9003074065242245660740) (lf 3162371) (lf 3162371))) (node (node (lf 237595) (lf 810731499300290584) (lf 237595) (lf 237595)) (node (lf 64324987297813) (lf 900814489111822380) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007691) (lf 8781713106670514438158) (lf 1007691) (lf 1007691)) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 878288798419763216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331929608) (lf 819747494782369820) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 35738356146207) (lf 927847081589702720) (lf 35738356146207) (lf 35738356146207)) (node (lf 1049465172316979368) (lf 9002776811174164250662) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 864786796906020910) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577741) (lf 6420223629252828135454) (lf 130304007577741) (lf 130304007577741)) (node (lf 1026930679425286276) (lf 9002812823478508863496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958579) (lf 8707746005082144538672) (lf 958579) (lf 958579))) (node (node (lf 1220629) (lf 711647911599128592) (lf 1220629) (lf 1220629)) (node (lf 35737416572945) (lf 6863008542915004121128) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465229) (lf 8560172032700990390284) (lf 5436465229) (lf 5436465229)) (node (lf 3244301) (lf 1153052362060709992) (lf 3244301) (lf 3244301))) (node (node (lf 104464276177038) (lf 711652309645639704) (lf 104464276177038) (lf 104464276177038)) (node (lf 11437512780695877238806) (lf 7600878309163263246382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 106994141370981130044981282) (lf 9002803822876323872788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 4362330137) (lf 6715371531134182948888) (lf 4362330137) (lf 4362330137)) (node (lf 16577388723) (lf 837765193303277614) (lf 16577388723) (lf 16577388723)) (node (lf 1876131) (lf 8560226080294565445652) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605864921497911300) (lf 878307490117713936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766217) (lf 927833887449874460) (lf 11342766217) (lf 11342766217)) (node (lf 69823216705591) (lf 1144019866924777536) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449976939) (lf 8781442903887011250214) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431687) (lf 864790095440904244) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062944631225090188) (lf 7379454321087469649950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893181639) (lf 8707745983091911983112) (lf 13893181639) (lf 13893181639)) (node (lf 7852433461) (lf 8707800048277673082928) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 6715371526736136437776) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 7379535391378320605224) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436448785) (lf 1153035863212032012) (lf 5436448785) (lf 5436448785)) (node (lf 3490065) (lf 1153055660998295662) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 6641611576436974796824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953493657) (lf 6863008549512073887796) (lf 12953493657) (lf 12953493657)) (node (lf 7852630117) (lf 8707610890496253411364) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 107212987154460) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884478223274941366282) (lf 864786790262095900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691307167) (lf 7674476113383164837896) (lf 106115691307167) (lf 106115691307167)) (node (lf 15906717868) (lf 1153049059096592422) (lf 15906717868) (lf 15906717868))) (node (node (lf 9346855575561) (lf 927848738507571264) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585067) (lf 6862999530218191224862) (lf 61027123585067) (lf 61027123585067)) (node (lf 110514274869385) (lf 6493893502061884063756) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716105818216) (lf 8560226096787239862322) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1237015) (lf 6862972500923845558288) (lf 1237015) (lf 1237015)) (node (lf 63225610018867) (lf 6862972516317008347180) (lf 63225610018867) (lf 63225610018867)) (node (lf 729111) (lf 8560027918612425900046) (lf 729111) (lf 729111)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 837753098675372056) (lf 1368103) (lf 1368103)) (node (lf 104466155454634) (lf 1144013269854945332) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003074085041038983332) (lf 9002803831672416895012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 109955994902556) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 900819985864507420) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371806279240076607646) (lf 8707601867903835865096) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140203773255855) (lf 9002866885365735079978) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3288473609) (lf 6198790635077291409424) (lf 3288473609) (lf 3288473609)) (node (lf 131403519221903) (lf 9371810767442782191646) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 6567779557548658819084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 14093884496544902398014) (lf 1153052359242137662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573011789929414664) (lf 837748701165731856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8929061901273685835922) (lf 7379535393577343860780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729173) (lf 8707655914397899292686) (lf 729173) (lf 729173)) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 819741997224149020) (lf 26940786663461) (lf 26940786663461)) (node (lf 434205) (lf 864793388137316410) (lf 434205) (lf 434205)) (node (lf 860263) (lf 9002947946860493013028) (lf 860263) (lf 860263))) (node (node (lf 25840603766799) (lf 927848736225869854) (lf 25840603766799) (lf 25840603766799)) (node (lf 7315234853) (lf 109956263641116) (lf 7315234853) (lf 7315234853)) (node (lf 46734412161093) (lf 7010555456314998652936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1657385143260479568) (lf 7674647272159237783600) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 936828446616682632) (lf 864770297587531792) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959233624260750) (lf 6715398561528040243240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 7231916387398939181068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3252619) (lf 9003056057440805912656) (lf 3252619) (lf 3252619))) (node (node (lf 1946329101) (lf 83567984214040) (lf 1946329101) (lf 1946329101)) (node (lf 134702322573477) (lf 927836086876094508) (lf 134702322573477) (lf 134702322573477)) (node (lf 778271) (lf 6567779561946705330196) (lf 778271) (lf 778271)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3440975) (lf 155655) (lf 155655)) (node (lf 4362313745) (lf 756688305919426584) (lf 4362313745) (lf 4362313745)) (node (lf 12282290327) (lf 7379562416274619760686) (lf 12282290327) (lf 12282290327)) (node (lf 1892515) (lf 1153049057888632852) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 107212584484888) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 810742494416699420) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216672815) (lf 113255335444556) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906726059) (lf 8707664934791293583398) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 927848737836482614) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994347) (lf 6641602572536254922782) (lf 34637904994347) (lf 34637904994347)) (node (lf 1646665) (lf 9002947931467330224136) (lf 1646665) (lf 1646665)) (node (lf 134706416615604) (lf 8707908134668730171440) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801187861) (lf 9371702673355143708688) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783057) (lf 9371783751342576058408) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027448465) (lf 1153049057351761932) (lf 14027448465) (lf 14027448465)) (lf 3473689))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 9371729699350954491928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565331554472) (lf 9371765743541136310324) (lf 105565331554472) (lf 105565331554472)) (node (lf 7852564517) (lf 7010528450110397169700) (lf 7852564517) (lf 7852564517))) (node (node (lf 1812045835) (lf 95662008287260) (lf 1812045835) (lf 1812045835)) (node (lf 96218878664843) (lf 95663149137948) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911309471) (lf 1152998479547695112) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449960527) (lf 1153055656166457382) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973577) (lf 109964249628744) (lf 1140973577) (lf 1140973577)) (node (lf 61027123585039) (lf 9371756724247253647390) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107132035269) (lf 8781289767206029213708) (lf 128107132035269) (lf 128107132035269)) (node (lf 206715971502168) (lf 9003074055346641010738) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10268893331) (lf 6715425569931664982032) (lf 10268893331) (lf 10268893331)) (node (lf 92487031319405306755432466) (lf 783720898799976492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 581655) (lf 6494001589552452780046) (lf 581655) (lf 581655)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 864774696439644184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466155454634) (lf 7084387493895012302902) (lf 104466155454634) (lf 104466155454634)) (node (lf 7449927719) (lf 1153019372147982372) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098442) (lf 13086851100) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3020251173) (lf 1144014369366392860) (lf 3020251173) (lf 3020251173)) (node (lf 4362592305) (lf 6272640657369000624136) (lf 4362592305) (lf 4362592305)) (node (lf 1144045712696787118) (lf 8707800044979138199594) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 82209907429028706310520840) (lf 6715299469142098378768) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105015105904783) (lf 1144001175227039774) (lf 105015105904783) (lf 105015105904783)) (node (lf 42336231399437) (lf 8707601870102859120652) (lf 42336231399437) (lf 42336231399437)) (node (lf 141304358887615) (lf 9002947964452679057476) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14563877013) (lf 9371810759746200797200) (lf 14563877013) (lf 14563877013)) (node (lf 7852171315) (lf 7379562415175108132908) (lf 7852171315) (lf 7852171315)) (node (lf 729113) (lf 8707745986390446866446) (lf 729113) (lf 729113)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 86866519113756) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356244535) (lf 102260219150394) (lf 35738356244535) (lf 35738356244535)) (node (lf 860201) (lf 9003056033251550101540) (lf 860201) (lf 860201))) (node (node (lf 43432789794827) (lf 900827139132686376) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318390292621) (lf 113254932774940) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926681079912863791333380) (lf 8707655911099364409352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1657384043480219696) (lf 7674701315354766327856) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 936845489248239752) (lf 79170474573840) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3288719401) (lf 783718699776720936) (lf 3288719401) (lf 3288719401)) (node (lf 130855844044998) (lf 8781442889593360089100) (lf 130855844044998) (lf 130855844044998)) (node (lf 3326211) (lf 1153051260938453072) (lf 3326211) (lf 3326211))) (node (node (lf 4228112399) (lf 6198817661073102192664) (lf 4228112399) (lf 4228112399)) (node (lf 134702322458773) (lf 7084360467899201519662) (lf 134702322458773) (lf 134702322458773)) (node (lf 843877) (lf 1153011674492731412) (lf 843877) (lf 843877)) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 352291) (lf 6715389545532692463640) (lf 352291) (lf 352291)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 1153052356423565332) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 864774695835664408) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653513) (lf 900814488306286620) (lf 11879653513) (lf 11879653513)) (node (lf 96114251527134608856891438) (lf 1044949469739245648) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 893029) (lf 8707745999584586399782) (lf 893029) (lf 893029))) (node (node (lf 113811198828687) (lf 878307492936286266) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189316623) (lf 7600833264370896437278) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 9003056017858387312648) (lf 57729796874249) (lf 57729796874249)) (node (lf 1040503) (lf 8781713125362212110384) (lf 1040503) (lf 1040503))) (node (node (lf 99516071190675) (lf 6862963493724590800912) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751733905) (lf 864783493069537320) (lf 106114751733905) (lf 106114751733905)) (node (lf 942163) (lf 1153055654421626892) (lf 942163) (lf 942163)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3260771) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 810731501447970840) (lf 125905424130181) (lf 125905424130181)) (node (lf 105565197238424) (lf 7379562419573154644020) (lf 105565197238424) (lf 105565197238424)) (node (lf 15638241477) (lf 8781415881189735350308) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 98960543219740) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 864790088797028380) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200551866527) (lf 7674512142180183867400) (lf 140200551866527) (lf 140200551866527)) (node (lf 8523735119) (lf 8707655929791062081578) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 113262784528460) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155307) (lf 9371765731446508404766) (lf 105015240155307) (lf 105015240155307)) (node (lf 128106595131529) (lf 7231790286609372577804) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007675) (lf 8560226103384309628990) (lf 1007675) (lf 1007675))) (node (node (lf 10671546515) (lf 9371756716550672252944) (lf 10671546515) (lf 10671546515)) (node (lf 133603213615283) (lf 810742496027377708) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023641) (lf 8560054940210190172174) (lf 2023641) (lf 2023641)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 900803493995544600) (lf 100616656707719) (lf 100616656707719)) (node (lf 483381) (lf 7600923349557583544374) (lf 483381) (lf 483381)) (node (lf 15638257863) (lf 1153025969217847332) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 10939432988) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 927843783054671900) (lf 59926403964941) (lf 59926403964941)) (node (lf 141300197744817) (lf 7674593206973476683784) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976881) (lf 8781695107665167712298) (lf 7449976881) (lf 7449976881))) (node (node (lf 97316511015049) (lf 9371630615761105649680) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458746023) (lf 6715389554328785485864) (lf 131404458746023) (lf 131404458746023)) (node (lf 12248998395249496195084) (lf 7674593209172499939340) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140204243271870) (lf 9003056050843736145988) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3959660571) (lf 756688302966538264) (lf 3959660571) (lf 3959660571)) (node (lf 3557072917) (lf 9371810775139363586092) (lf 3557072917) (lf 3557072917)) (node (lf 1007711) (lf 8707908115977032499214) (lf 1007711) (lf 1007711)) (lf 3522871))) (node (node (node (lf 11208351879) (lf 79167186239504) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 774711497837576220) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356211759) (lf 7600959383852160712768) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474212521) (lf 1153051257985663012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81604190059559036492267526) (lf 94563100811308) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739125901) (lf 1144027563506122780) (lf 130303739125901) (lf 130303739125901)) (node (lf 125357748953282) (lf 7674647250169005228040) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577880243) (lf 9002866888664269963312) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 6641539514444890226704) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 7379508369780556333096) (lf 3288703017) (lf 3288703017)) (node (lf 130855776862350) (lf 8707718963693170966540) (lf 130855776862350) (lf 130855776862350)) (node (lf 3293449) (lf 9003074085033454960744) (lf 3293449) (lf 3293449))) (node (node (lf 12751986838) (lf 6715326495137909162008) (lf 12751986838) (lf 12751986838)) (node (lf 11437260579116744491030) (lf 7084369475098456277038) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 942187) (lf 8560081965106489327636) (lf 942187) (lf 942187)) (lf 3375433)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 774702703892070424) (lf 1400995) (lf 1400995)) (node (lf 12953510057) (lf 95663149383726) (lf 12953510057) (lf 12953510057)) (node (lf 7315726437) (lf 7010510435711887654948) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 107212584943640) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 1144008871808172060) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200686117051) (lf 140753326932051) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315497005) (lf 9002947947960004640806) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581174410) (lf 900827140743299136) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34637770743847) (lf 6715398556030482104350) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485877768) (lf 1153051256106614792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114783975) (lf 1153052358302613552) (lf 17114783975) (lf 17114783975))) (node (node (lf 98966248267922) (lf 7600833256674315042832) (lf 98966248267922) (lf 98966248267922)) (node (lf 864788446912512144) (lf 92364614500392) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544182333624451366932) (lf 6272631653468280750094) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 819738700702728216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 3959840811) (lf 9371810779537410097204) (lf 3959840811) (lf 3959840811)) (node (lf 15906676901) (lf 7674638258362913259556) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 107214866432028) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 98961684070428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551768223) (lf 6567779555349635563528) (lf 140200551768223) (lf 140200551768223)) (node (lf 140203773485263) (lf 8560090984400371990570) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44531361882121) (lf 113262784577614) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524477583) (lf 7379562407478526738462) (lf 97318524477583) (lf 97318524477583)) (node (lf 7969930299079227113608) (lf 1153002877862707212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 958573) (lf 9003056047545201262654) (lf 958573) (lf 958573))) (node (node (lf 12282159239) (lf 9371765723749927010320) (lf 12282159239) (lf 12282159239)) (node (lf 6863008549520194945170) (lf 7084369473998944649260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023575) (lf 7010555459613533536270) (lf 2023575) (lf 2023575)) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 756691601501437980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 532525) (lf 1144014369366573110) (lf 532525) (lf 532525)) (node (lf 16040911015) (lf 8781532974780047196196) (lf 16040911015) (lf 16040911015))) (node (node (lf 94567664820362) (lf 878304192522305566) (lf 94567664820362) (lf 94567664820362)) (node (lf 3288702989) (lf 105558217064476) (lf 3288702989) (lf 3288702989)) (node (lf 581699) (lf 1153012773199069192) (lf 581699) (lf 581699)) (node (lf 7315726417) (lf 1153051258388316202) (lf 7315726417) (lf 7315726417))) (node (node (lf 114908697043081) (lf 783705503086903312) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715651750) (lf 774711499985092648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 7010528436916257636364) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 1153051260133146692) (lf 3187075) (lf 3187075))) (node (node (lf 1946378253) (lf 819738698689249304) (lf 1946378253) (lf 1946378253)) (node (lf 12148170917) (lf 9371846803936382615596) (lf 12148170917) (lf 12148170917)) (node (lf 1007643) (lf 9003074035555431710734) (lf 1007643) (lf 1007643)) (lf 3162431))) (node (node (node (lf 1122313) (lf 756694357259911184) (lf 1122313) (lf 1122313)) (node (lf 11342766245) (lf 837761893560287260) (lf 11342766245) (lf 11342766245)) (node (lf 69823350956079) (lf 105558754033728) (lf 69823350956079) (lf 69823350956079)) (node (lf 1049465172316979368) (lf 7010555472807673069606) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387275) (lf 864786790463569966) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 6641584558137745408030) (lf 130303739076749) (lf 130303739076749)) (node (lf 125357547602052) (lf 7231979435594699227144) (lf 125357547602052) (lf 125357547602052)) (node (lf 958565) (lf 8781532981377116962864) (lf 958565) (lf 958565))) (node (node (lf 46730922074131) (lf 9371657637358869921808) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362477609) (lf 7084369471799921393704) (lf 4362477609) (lf 4362477609)) (node (lf 44535523155985) (lf 8707745985290935238668) (lf 44535523155985) (lf 44535523155985)) (node (lf 3293453) (lf 1153055660595642472) (lf 3293453) (lf 3293453))) (node (node (lf 2080612377) (lf 9371657641756916432920) (lf 2080612377) (lf 2080612377)) (node (lf 11437512784544503480342) (lf 819750795330633774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892581) (lf 1153018271562596372) (lf 1892581) (lf 1892581)) (lf 3490121))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 4362330129) (lf 6862945483724127797272) (lf 4362330129) (lf 4362330129)) (node (lf 12819292327) (lf 7600896323561772761134) (lf 12819292327) (lf 12819292327)) (node (lf 1925351) (lf 9002947938064399990804) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 107212048007184) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637749927) (lf 92364614205468) (lf 15637749927) (lf 15637749927)) (node (lf 69823216705583) (lf 109956800544840) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315742763) (lf 9002803832771928522790) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938927759) (lf 107214463926324) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062946280693858444) (lf 756691604454309918) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15503794375) (lf 8560226073697495678984) (lf 15503794375) (lf 15503794375)) (node (lf 16443654372) (lf 8781587024572645507120) (lf 16443654372) (lf 16443654372))) (node (node (lf 46730922074117) (lf 6862945479326081286160) (lf 46730922074117) (lf 46730922074117)) (node (lf 106114751783085) (lf 837761894768394280) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436416017) (lf 8707908114877520871436) (lf 5436416017) (lf 5436416017)) (lf 3178773))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 6862972505321892069400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12148088985) (lf 7084369478396991160372) (lf 12148088985) (lf 12148088985)) (node (lf 7315693637) (lf 8781397866791225835556) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 92369915805724) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884532266470469812234) (lf 900815587817930780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200686117039) (lf 8559919828922833928200) (lf 140200686117039) (lf 140200686117039)) (node (lf 130307833233580) (lf 9003074048749571244070) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140973581) (lf 105564055699520) (lf 1140973581) (lf 1140973581)) (node (lf 61026049810447) (lf 7084360459103108497438) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035271) (lf 7674485122781442850828) (lf 128107132035271) (lf 128107132035271)) (node (lf 206716105818200) (lf 8707908135768241799218) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 2080579607) (lf 7084333429808762830864) (lf 2080579607) (lf 2080579607)) (node (lf 63225878454323) (lf 7084333445201925619756) (lf 63225878454323) (lf 63225878454323)) (node (lf 680007) (lf 8707601871202370748430) (lf 680007) (lf 680007)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 837753099212242968) (lf 30239724216359) (lf 30239724216359)) (node (lf 12752216242) (lf 927840484922605620) (lf 12752216242) (lf 12752216242)) (node (lf 1892455) (lf 1153018272636338212) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 109955995164700) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703019) (lf 100060658843676) (lf 3288703019) (lf 3288703019)) (node (lf 1581121) (lf 8781388844198808289288) (lf 1581121) (lf 1581121)) (node (lf 1144045712696983758) (lf 1153025969620500522) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5435957257) (lf 6346364587667236257808) (lf 5435957257) (lf 5435957257)) (node (lf 105015105904807) (lf 900806792530427934) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302231115) (lf 7010501415318493364236) (lf 5302231115) (lf 5302231115)) (node (lf 14093884496544365527102) (lf 1153055657777070142) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893333) (lf 9371783738148436525072) (lf 10268893333) (lf 10268893333)) (node (lf 1482805) (lf 837764093791649836) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 8781442890692871716878) (lf 5973385241) (lf 5973385241)) (lf 3195187))) (node (node (node (lf 4764852231) (lf 3359103) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 837756396002066460) (lf 22542605918217) (lf 22542605918217)) (node (lf 368669) (lf 7600923351756606799930) (lf 368669) (lf 368669)) (node (lf 7047274537) (lf 1153035864822644772) (lf 7047274537) (lf 7047274537))) (node (node (lf 43432789811215) (lf 107212987596830) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403915789) (lf 927851479636181020) (lf 59926403915789) (lf 59926403915789)) (node (lf 55530505183301) (lf 7231916385199915925512) (lf 55530505183301) (lf 55530505183301)) (node (lf 1657385143260479536) (lf 8560090987698906873904) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7674638247921714299016) (lf 900799095143366672) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1450033) (lf 7084333443002902364200) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 7674638245168773726220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3260675) (lf 1153049061915164752) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 927825091356753944) (lf 1302559) (lf 1302559)) (node (lf 12148056213) (lf 1144008871808499756) (lf 12148056213) (lf 12148056213)) (node (lf 2105553) (lf 8560027921910960783380) (lf 2105553) (lf 2105553)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3457359) (lf 548871) (lf 548871)) (node (lf 4362280977) (lf 9371702677753190219800) (lf 4362280977) (lf 4362280977)) (node (lf 16577388711) (lf 864786791067549742) (lf 16577388711) (lf 16577388711)) (node (lf 1990891) (lf 8781713109969049321492) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 878304192119652376) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342749833) (lf 819749693805658140) (lf 11342749833) (lf 11342749833)) (node (lf 69823216672799) (lf 139646433132620) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040943787) (lf 8560145025396877279270) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 107214598209590) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189349391) (lf 7084324430306089467934) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874309) (lf 1153035862943596552) (lf 57729796874309) (lf 57729796874309)) (node (lf 134706416615604) (lf 8781695110963702595632) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83417800140907063963435012) (lf 6420241635954756255760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 7379562412976084877352) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027399313) (lf 8781713105571002810380) (lf 14027399313) (lf 14027399313)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 6715425574329711493144) (lf 99517413531813) (lf 99517413531813)) (node (lf 105565331554456) (lf 7084387492795500675124) (lf 105565331554456) (lf 105565331554456)) (node (lf 6778560549) (lf 7674611236765148987428) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 107214061027356) (lf 2885787659) (lf 2885787659)) (node (lf 129204361732267) (lf 1144009971319816220) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866551) (lf 6493893499862860808200) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449960495) (lf 7010555475006696325162) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175854089) (lf 927851487487967304) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 6863008537417445982238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 6051198665889813790732) (lf 114912455598217) (lf 114912455598217)) (node (lf 1040507) (lf 1153051258925187122) (lf 1040507) (lf 1040507))) (node (node (lf 10671562903) (lf 6862999522521609830416) (lf 10671562903) (lf 10671562903)) (node (lf 102816619602099) (lf 9371729710346070769708) (lf 102816619602099) (lf 102816619602099)) (node (lf 974871) (lf 7674593210272011567118) (lf 974871) (lf 974871)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 7600923333064909127704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362559541) (lf 9371783759039157452854) (lf 4362559541) (lf 4362559541)) (node (lf 6912794663) (lf 7674701308757696561188) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136196747268) (lf 113254932701212) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964965) (lf 864793387331960860) (lf 59926403964965) (lf 59926403964965)) (node (lf 532529) (lf 6494001586253917896712) (lf 532529) (lf 532529)) (node (lf 1144045712428351662) (lf 8781587021274110623786) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 79724190736521) (lf 6862873421732043227152) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458746027) (lf 927828390294700062) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388872717) (lf 8781388846397831544844) (lf 44535388872717) (lf 44535388872717)) (node (lf 140754603131118) (lf 1153035866970128452) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 14563877001) (lf 927820693713305616) (lf 14563877001) (lf 14563877001)) (node (lf 29140480991253) (lf 864785691555921964) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777865) (lf 8560226076996030562318) (lf 1777865) (lf 1777865)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 927828389891653660) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356244527) (lf 927843783457488954) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047028777) (lf 1153049058962374692) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750407) (lf 878307491996762156) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577771) (lf 5637767196) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115941660810297348) (lf 8781442887394336833544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990771) (lf 8560145030894435418160) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 1143993478645252112) (lf 1204243) (lf 1204243)) (node (lf 35737416622097) (lf 9371729708147047514152) (lf 35737416622097) (lf 35737416622097)) (node (lf 114363102445710) (lf 9002803818478277361676) (lf 114363102445710) (lf 114363102445710)) (node (lf 3350935) (lf 9003083079038570184784) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572064459407374) (lf 6346391613663047041048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1098977826827436180) (lf 810743596075876398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 876645) (lf 6494001592850987663380) (lf 876645) (lf 876645)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 6862963498122637312024) (lf 417827) (lf 417827)) (node (lf 12953510069) (lf 900815588086579246) (lf 12953510069) (lf 12953510069)) (node (lf 1990819) (lf 1153055654958497812) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111941) (lf 878307490654584856) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637815465) (lf 94563100622876) (lf 15637815465) (lf 15637815465)) (node (lf 106115691405495) (lf 1044949469739343952) (lf 106115691405495) (lf 106115691405495)) (node (lf 893005) (lf 8560226090190170095654) (lf 893005) (lf 893005))) (node (node (lf 6420178585566483398790) (lf 927848738104918074) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 774706002963824670) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485877828) (lf 1153049057083326472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974903) (lf 9003074054247129382960) (lf 974903) (lf 974903))) (node (node (lf 99516071190661) (lf 7084324422609508073488) (lf 99516071190661) (lf 99516071190661)) (node (lf 7084346957107568115856) (lf 9371810772940340330536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 679955) (lf 6493920524759159963662) (lf 679955) (lf 679955)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 9371756720948718764056) (lf 99517413499013) (lf 99517413499013)) (node (lf 1531963) (lf 864790089602433076) (lf 1531963) (lf 1531963)) (node (lf 15638241445) (lf 1153014974101405732) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 100066497314844) (lf 11476787339) (lf 11476787339)) (node (lf 129205167055019) (lf 900818886352863260) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015642808479) (lf 6125057697579801018376) (lf 105015642808479) (lf 105015642808479)) (node (lf 8523735087) (lf 8781442906086034505770) (lf 8523735087) (lf 8523735087))) (node (node (lf 44533509398543) (lf 10939433036) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524510351) (lf 7084387480700872769566) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668971721) (lf 8559955859918876213260) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523833403) (lf 8707800055974254477374) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282159251) (lf 6863008529720864587792) (lf 12282159251) (lf 12282159251)) (node (lf 102816619585683) (lf 810742496564248620) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777815) (lf 8707628892800135020558) (lf 1777815) (lf 1777815)) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 83568521478168) (lf 127005875364007) (lf 127005875364007)) (node (lf 483373) (lf 864791189650931766) (lf 483373) (lf 483373)) (node (lf 15638257831) (lf 7674728330355460833316) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 5637693468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703013) (lf 102260219002908) (lf 3288703013) (lf 3288703013)) (node (lf 17248559281) (lf 8560036922513145774088) (lf 17248559281) (lf 17248559281)) (node (lf 7449944145) (lf 9003056036550084984874) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697059465) (lf 711647907975233552) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384938639) (lf 6862963506918730334248) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531386380) (lf 8560036924712169029644) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17249067201) (lf 1153049061109858372) (lf 17249067201) (lf 17249067201))) (node (node (lf 3959676955) (lf 774702701744455704) (lf 3959676955) (lf 3959676955)) (node (lf 7852171301) (lf 900814488574951468) (lf 7852171301) (lf 7852171301)) (node (lf 680011) (lf 9003056021156922195982) (lf 680011) (lf 680011)) (lf 3178813))) (node (node (node (lf 11208417415) (lf 79169333723152) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 783718697226534940) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356211743) (lf 900825484228100160) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108541542600) (lf 1153055656032239652) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723237347941498886) (lf 107213927055404) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318390243469) (lf 139646433132572) (lf 97318390243469) (lf 97318390243469)) (node (lf 109964384813188) (lf 8560090965708674318344) (lf 109964384813188) (lf 109964384813188)) (node (lf 135256306770098) (lf 7674728336952530599984) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 12013723795) (lf 6862900443329807499280) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 810740297540993064) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 1153025967607234572) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 1153051262549065832) (lf 3178765) (lf 3178765))) (node (node (lf 12751986830) (lf 6862900447727854010392) (lf 12751986830) (lf 12751986830)) (node (lf 11437512784544503578662) (lf 7379517380278345973806) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 876611) (lf 8707655917696434176020) (lf 876611) (lf 876611)) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 7600833261072361553944) (lf 1466531) (lf 1466531)) (node (lf 12953510041) (lf 1144009971320061998) (lf 12953510041) (lf 12953510041)) (node (lf 7852597349) (lf 7231871364596804927524) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 1143997876691820568) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 810743593928343580) (lf 1400875) (lf 1400875)) (node (lf 106115691372719) (lf 5239505895649074839560) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906717924) (lf 8707908129171172032550) (lf 15906717924) (lf 15906717924))) (node (node (lf 7600842271574581174406) (lf 105564055633984) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 25841409253391) (lf 6862972508620426952734) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 1153055654153191432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114783927) (lf 1153055656837546032) (lf 17114783927) (lf 17114783927))) (node (node (lf 810731505810817156) (lf 774698306382430224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864788446778294416) (lf 1144006672785244200) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12544308436063486623764) (lf 7010501416418004992014) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 9371765728147973521432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8254873651) (lf 900818887158333492) (lf 8254873651) (lf 8254873651)) (node (lf 16443547845) (lf 8560081973902582349860) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 105557411520540) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633913990596238000266) (lf 1144013269854748700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7084410014100092207262) (lf 7010501413119470108680) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140203773485231) (lf 8707664936990316838954) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473613) (lf 1144027568137027662) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221927) (lf 864777994974527518) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 6125057699778824273932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 208915397509228) (lf 1153049060707205182) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6715326495144419672198) (lf 7084387473004291375120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8929061901273753084066) (lf 7379517379178834346028) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135254427353238) (lf 7231916388498450808846) (lf 135254427353238) (lf 135254427353238)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 774706000279355420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532509) (lf 927841584434233398) (lf 532509) (lf 532509)) (node (lf 16577781927) (lf 8560226089090658467876) (lf 16577781927) (lf 16577781927))) (node (node (lf 94567463469188) (lf 878307491057238046) (lf 94567463469188) (lf 94567463469188)) (node (lf 7315267629) (lf 927847081589604380) (lf 7315267629) (lf 7315267629)) (node (lf 1614019) (lf 7674611221371986198536) (lf 1614019) (lf 1614019)) (node (lf 7315726385) (lf 9003083058147849257002) (lf 7315726385) (lf 7315726385))) (node (node (lf 114910844559501) (lf 810727101253779472) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781442908838841073806) (lf 774711500521963560) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 8560054939110678544396) (lf 61028331806735) (lf 61028331806735)) (node (lf 3195139) (lf 1153052359644790852) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 837753097467166744) (lf 1946329101) (lf 1946329101)) (node (lf 12148170901) (lf 927836086473424940) (lf 12148170901) (lf 12148170901)) (node (lf 12765696389844098957338) (lf 1153051256509267982) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3211583))) (node (node (node (lf 40133852274697) (lf 878294295977984016) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653543) (lf 864783491727163420) (lf 11879653543) (lf 11879653543)) (node (lf 69823350956063) (lf 1144019866924712000) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108541313192) (lf 7674638259462424887334) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113809185431691) (lf 878307492130979886) (lf 113809185431691) (lf 113809185431691)) (node (lf 792728653582860428) (lf 6715371534432717832222) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1630279) (lf 7674701293364533772296) (lf 1630279) (lf 1630279)) (node (lf 958549) (lf 9002893910262034235440) (lf 958549) (lf 958549))) (node (node (lf 46731190509587) (lf 6346436645261274316816) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288670225) (lf 819747496795750440) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 8560226075896518934540) (lf 5436465225) (lf 5436465225)) (node (lf 3162383) (lf 9003083094431732973676) (lf 3162383) (lf 3162383))) (node (node (lf 2080612369) (lf 6346436649659320827928) (lf 2080612369) (lf 2080612369)) (node (lf 12819292339) (lf 9371765740242601426990) (lf 12819292339) (lf 12819292339)) (node (lf 1925349) (lf 9002812830075578630164) (lf 1925349) (lf 1925349)) (lf 3375437))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 548869) (lf 548869)) (node (lf 1946361873) (lf 7084306412609045069848) (lf 1946361873) (lf 1946361873)) (node (lf 12819292311) (lf 837765193840148526) (lf 12819292311) (lf 12819292311)) (node (lf 1990887) (lf 8781695095570539806740) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 107212048072720) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653541) (lf 1144006672784883740) (lf 11879653541) (lf 11879653541)) (node (lf 69823216705567) (lf 927851480038883400) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449960491) (lf 1153018272770555942) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124972175) (lf 927848737702264884) (lf 113810124972175) (lf 113810124972175)) (node (lf 1433647) (lf 9371702681051725103134) (lf 1433647) (lf 1433647)) (node (lf 13490512007) (lf 8707800026287440527368) (lf 13490512007) (lf 13490512007)) (node (lf 134706416615604) (lf 9002947953457562779696) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 7084306408210998558736) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526737) (lf 7600896320263237877800) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448521) (lf 8781695091172493295628) (lf 14027448521) (lf 14027448521)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 7084333434206809341976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953395353) (lf 819754093328646196) (lf 12953395353) (lf 12953395353)) (node (lf 7315693605) (lf 1153012775078117412) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 107213658325020) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 95662612267036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200686117023) (lf 8707493781512778776584) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906668716) (lf 1153051258119880742) (lf 15906668716) (lf 15906668716))) (node (node (lf 26939175854093) (lf 107215269298240) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770711055) (lf 810734799445983262) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 8559928838321111941132) (lf 114912455614601) (lf 114912455614601)) (node (lf 1693418338862825560) (lf 9003056040948131495986) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3691192343) (lf 783705505637187600) (lf 3691192343) (lf 3691192343)) (node (lf 92484965266054652776169490) (lf 7379481350381815316524) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 974931) (lf 8781388847497343172622) (lf 974931) (lf 974931)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 9371783742546483036184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12752216234) (lf 9371873829932193398836) (lf 12752216234) (lf 12752216234)) (node (lf 7449944167) (lf 8707664933691781955620) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 109964249595932) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 927841584031383580) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362592305) (lf 9002749773083725561864) (lf 4362592305) (lf 4362592305)) (node (lf 1144045712696983726) (lf 8560172049193664806954) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509398537) (lf 6420151563962208682000) (lf 44533509398537) (lf 44533509398537)) (node (lf 96218744414351) (lf 9371846796239801221150) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167996939) (lf 7674584201973245181964) (lf 5167996939) (lf 5167996939)) (node (lf 14093884494345342271550) (lf 8560226106682844512324) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10268893321) (lf 7379562399781945344016) (lf 10268893321) (lf 10268893321)) (node (lf 3557187621) (lf 7600896322462261133356) (lf 3557187621) (lf 3557187621)) (node (lf 729161) (lf 9002803819577788989454) (lf 729161) (lf 729161)) (lf 3227955))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 864777994168942620) (lf 57727112241189) (lf 57727112241189)) (node (lf 11658630516849915559964) (lf 864793388674187322) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 860261) (lf 8707908128071660404772) (lf 860261) (lf 860261))) (node (node (lf 43433863553039) (lf 1144021518340046878) (lf 43433863553039) (lf 43433863553039)) (node (lf 7315234829) (lf 109956800512028) (lf 7315234829) (lf 7315234829)) (node (lf 55531042086981) (lf 7674638242969750470664) (lf 55531042086981) (lf 55531042086981)) (node (lf 1657385143260282928) (lf 9002812845468741419056) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 936845489248256140) (lf 79169937702928) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416622121) (lf 7379481348182792060968) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967751) (lf 8560081960708442816524) (lf 131405666967751) (lf 131405666967751)) (node (lf 3285391) (lf 8781713142954398154832) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 83568521084952) (lf 4228112411) (lf 4228112411)) (node (lf 16443154597) (lf 6715425586424339398702) (lf 16443154597) (lf 16443154597)) (node (lf 17248755921) (lf 8707601874500905631764) (lf 17248755921) (lf 17248755921)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 303139) (lf 6420241640352802766872) (lf 303139) (lf 303139)) (node (lf 105015642841255) (lf 7600923345159537033262) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925315) (lf 9003074038853966594068) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 864774695634100248) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637749925) (lf 837764092583575580) (lf 15637749925) (lf 15637749925)) (node (lf 69823216607263) (lf 1144027563506171982) (lf 69823216607263) (lf 69823216607263)) (node (lf 1941613) (lf 9002866883166711824422) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 1144021519950659638) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060971) (lf 7379472335485979164702) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120437257) (lf 8707908112678497615880) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443539636) (lf 9003056039848619868208) (lf 16443539636) (lf 16443539636))) (node (node (lf 83418980840614172431630340) (lf 6641602564839673528336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318390276241) (lf 864783492532666408) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912791167120) (lf 9003074034455920082956) (lf 114912791167120) (lf 114912791167120)) (lf 3408159))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 6862999526919656341528) (lf 95119098552453) (lf 95119098552453)) (node (lf 100067639099544) (lf 837768492375031860) (lf 100067639099544) (lf 100067639099544)) (node (lf 15906709733) (lf 8560054952304818077732) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 98959536447516) (lf 2885804043) (lf 2885804043)) (node (lf 102815948431499) (lf 819754091852234780) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015911243935) (lf 7674485120582419595272) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449927759) (lf 7674638261661448142890) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361898505) (lf 109964249694280) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122137102) (lf 7084369466302363254814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906181) (lf 6124985642184786214924) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007731) (lf 7674728344649111994430) (lf 1007731) (lf 1007731))) (node (node (lf 10268893319) (lf 7084360451406527102992) (lf 10268893319) (lf 10268893319)) (node (lf 100617462112403) (lf 6862999537914772619308) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038938879508502) (lf 9002758783581515202574) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 864774696976515096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 532539) (lf 7379562420672666271798) (lf 532539) (lf 532539)) (node (lf 16040927463) (lf 8560145024297365651492) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098436) (lf 113262784528412) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3020251149) (lf 900822184887795740) (lf 3020251149) (lf 3020251149)) (node (lf 12953575601) (lf 6567788562548890320904) (lf 12953575601) (lf 12953575601)) (node (lf 7449976937) (lf 9002947950159027896362) (lf 7449976937) (lf 7449976937))) (node (node (lf 97316511015053) (lf 7084234350616960499728) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384971407) (lf 1144001175227105310) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1153011673955860492) (lf 59928551661581) (lf 59928551661581)) (node (lf 140754603131070) (lf 8707908145663846449220) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 972861642219094152) (lf 1143993478645710864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64324987412517) (lf 7600923344060025405484) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777817) (lf 8707800029585975410702) (lf 1777817) (lf 1777817)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 86867055984668) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244511) (lf 1144016568389894202) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047028777) (lf 8781713118765142343716) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794823) (lf 94563100622883) (lf 43432789794823) (lf 43432789794823)) (node (lf 95119232770189) (lf 139646433067036) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681115943859833552900) (lf 9002803816279254106120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852679219) (lf 8707718983484380266544) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 6198817656675055681552) (lf 3422724115) (lf 3422724115)) (node (lf 4362477615) (lf 6862999535715749363752) (lf 4362477615) (lf 4362477615)) (node (lf 130855844044942) (lf 8560090967907697573900) (lf 130855844044942) (lf 130855844044942)) (node (lf 3514795) (lf 1153052360450097232) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 6420178589958019465240) (lf 105014031999119) (lf 105014031999119)) (node (lf 1499191) (lf 9371756733043346669614) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 1153014973027663892) (lf 942181) (lf 942181)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 7084324427007554584600) (lf 1351843) (lf 1351843)) (node (lf 12282405033) (lf 7600959373956556062766) (lf 12282405033) (lf 12282405033)) (node (lf 8929278100447367282850) (lf 6272640672762163413028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 107212584878104) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 927836086473162780) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691405487) (lf 140753058463827) (lf 106115691405487) (lf 106115691405487)) (node (lf 892973) (lf 8707800042780114944038) (lf 892973) (lf 892973))) (node (node (lf 7600770206283894702214) (lf 107214866645050) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 9371720695450234617886) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135164195684672269221896) (lf 8781713103371979554824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523800631) (lf 1153051258790969392) (lf 8523800631) (lf 8523800631))) (node (node (lf 810731505810817156) (lf 7379472327789397770256) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864788446912544936) (lf 900812289551695912) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327135043605) (lf 8707529813608332689422) (lf 64327135043605) (lf 64327135043605)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 6863008534118911098904) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341811) (lf 7600923348458071916596) (lf 4228341811) (lf 4228341811)) (node (lf 16443613413) (lf 7010555471708161441828) (lf 16443613413) (lf 16443613413))) (node (node (lf 93468018966667) (lf 107214597963804) (lf 93468018966667) (lf 93468018966667)) (node (lf 6862972516324592599178) (lf 98961147199516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551833775) (lf 6272631650169745866760) (lf 140200551833775) (lf 140200551833775)) (node (lf 7449731119) (lf 9002803834970951778346) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 13086916684) (lf 1140957193) (lf 1140957193)) (node (lf 131403519221931) (lf 837756397747126302) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 8707529812508821061644) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007733) (lf 8781587032269226901566) (lf 1007733) (lf 1007733))) (node (node (lf 10671546503) (lf 7084369458605781860368) (lf 10671546503) (lf 10671546503)) (node (lf 133603213631667) (lf 9371756731943835041836) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023623) (lf 8781415869095107444750) (lf 2023623) (lf 2023623)) (lf 3359023))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 927825091759816728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 483357) (lf 9371810780636921724982) (lf 483357) (lf 483357)) (node (lf 16577847527) (lf 8560172045895129923620) (lf 16577847527) (lf 16577847527))) (node (node (lf 79174300680324) (lf 13086916636) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055082509) (lf 1144016568389681180) (lf 26941055082509) (lf 26941055082509)) (node (lf 140750441922736) (lf 8707610875103090622472) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449944113) (lf 1153049059365027882) (lf 7449944113) (lf 7449944113))) (node (node (lf 114910844559503) (lf 756683904920027152) (lf 114910844559503) (lf 114910844559503)) (node (lf 131404458745999) (lf 7084324435803647606824) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249124496039062568972) (lf 8707610877302113878028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17249059008) (lf 8781713136357328388164) (lf 17249059008) (lf 17249059008))) (node (node (lf 1946378253) (lf 783709901133414424) (lf 1946378253) (lf 1946378253)) (node (lf 7852171285) (lf 7600959372857044434988) (lf 7852171285) (lf 7852171285)) (node (lf 1007699) (lf 1153049057485979662) (lf 1007699) (lf 1007699)) (lf 3244349))) (node (node (node (lf 13356032135) (lf 107212047613968) (lf 13356032135) (lf 13356032135)) (node (lf 10920688686960707141640) (lf 810740295393411100) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 69823350956087) (lf 9371846814931498893376) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108541542568) (lf 8560054953404329705510) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723245044522893318) (lf 810743594935025710) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577765) (lf 6346436652957855711262) (lf 130304007577765) (lf 130304007577765)) (node (lf 1026930679425286276) (lf 8707664918298619166728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007157) (lf 8560172052492199690288) (lf 2007157) (lf 2007157))) (node (node (lf 97866602414227) (lf 7084261372214724771856) (lf 97866602414227) (lf 97866602414227)) (node (lf 3288702993) (lf 9371756729744811786280) (lf 3288702993) (lf 3288702993)) (node (lf 44535523156041) (lf 7674728317161321299980) (lf 44535523156041) (lf 44535523156041)) (node (lf 3195149) (lf 9003083092232709718120) (lf 3195149) (lf 3195149))) (node (node (lf 104464276177038) (lf 7084261376612771282968) (lf 104464276177038) (lf 104464276177038)) (node (lf 11437512784544503578646) (lf 819750794793762862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 942147) (lf 8781442893991406600212) (lf 942147) (lf 942147)) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 774702704428941336) (lf 1351717) (lf 1351717)) (node (lf 12282306713) (lf 927837186387722286) (lf 12282306713) (lf 12282306713)) (node (lf 7047258181) (lf 7674593222366639472676) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 1143997876692082712) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90067113590792198824411146) (lf 819750793317302300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691372703) (lf 6493884492663606050824) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307833233580) (lf 8781695105466144456742) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7600842271574514024582) (lf 107215269232704) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026049810471) (lf 7084333437505344225310) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 6051171644292049518604) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144050111280365750) (lf 8707718984583891894322) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 98966046916740) (lf 9371720687753653223440) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466419) (lf 6641611587432091074604) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 7231862345302922264590) (lf 729159) (lf 729159)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 7084387477402337886232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576115755) (lf 9371846808334429126708) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443547813) (lf 8707655926492527198244) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 105557613084700) (lf 42334217674763) (lf 42334217674763)) (node (lf 8633913991695749628042) (lf 837769590141796380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9371810785588751548590) (lf 7674584199774221926408) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140203773452495) (lf 1153019372550635562) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957261) (lf 139651063988308) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 7600923336363444011038) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262138234951729288) (lf 6272631652368769122316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2089087) (lf 9003074061943710777406) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 837748700628860944) (lf 1253401) (lf 1253401)) (node (lf 8929043885775664726162) (lf 9371765739143089799212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 7674638246268285353998) (lf 1777753) (lf 1777753)) (lf 3244337))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 783713199668314140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 3557138461) (lf 1144014369366638646) (lf 3557138461) (lf 3557138461)) (node (lf 15503777959) (lf 8707800041680603316260) (lf 15503777959) (lf 15503777959))) (node (node (lf 94567664820356) (lf 900827138461597726) (lf 94567664820356) (lf 94567664820356)) (node (lf 59926672416781) (lf 105558753935388) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630403) (lf 8560054936911655288840) (lf 1630403) (lf 1630403)) (node (lf 7315529777) (lf 1153055656434892842) (lf 7315529777) (lf 7315529777))) (node (node (lf 114910844559497) (lf 819734300642738192) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959783715651726) (lf 9371720700947792756776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 8707628891700623392780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 3219847) (lf 8707908152260916215888) (lf 3219847) (lf 3219847))) (node (node (lf 237589) (lf 864774695634042904) (lf 237589) (lf 237589)) (node (lf 16443154611) (lf 94563637755948) (lf 16443154611) (lf 16443154611)) (node (lf 778319) (lf 9003083042754686468110) (lf 778319) (lf 778319)) (lf 3244351))) (node (node (node (lf 40134926016521) (lf 774698305241579536) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 900812289282998300) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638576148527) (lf 927847081992372288) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108407095464) (lf 8560081975002093977638) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 87420906365063) (lf 1144021519413788718) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062946280693907620) (lf 6862945487022662680606) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302198343) (lf 8560145008904202862600) (lf 5302198343) (lf 5302198343)) (node (lf 958517) (lf 1153029268558086192) (lf 958517) (lf 958517))) (node (node (lf 46732801122323) (lf 6420223621556246741008) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362477585) (lf 9371765736944066543656) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 8707800028486463782924) (lf 5436465169) (lf 5436465169)) (node (lf 3244303) (lf 1153052362329145452) (lf 3244303) (lf 3244303))) (node (node (lf 4362330141) (lf 6420223625954293252120) (lf 4362330141) (lf 4362330141)) (node (lf 12282388647) (lf 7084387489496965791790) (lf 12282388647) (lf 12282388647)) (node (lf 1990885) (lf 1153019371074240532) (lf 1990885) (lf 1990885)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p30659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0a164c24b00c632ba163c23305920a3c682827b19a6192480482c719e6098466e900320020e8c3d6875f0f42092c0068fd51a0e186c80b4fd584f6334c1478d050c920984804823319ba40043d6875f0f42092c00687af0ec620c41638cf320060e8c11782310796342c7ea8fa51a013f5630f85f911df1a0434e423385920a3c682827b19a6192480482c719e609841e2823719ce085c80d801b0062014402c823300aa328c6808cb309b2187c4778cdd1ffa3f8c7ea83a30f5e153c3b18d07106217e434086a491df23bc80ec68b0d4923be6808ca31a0e153c477501b851e34141e2823719ce085c47950198ec61e8a7e5c21704821904680863b1a0e08dc6738ca30a9e3f2a80bd00f0d0a1ed43b6c5f90eda20da164c2c1078a08dc67382170592090480ac63b05ba341a809c05105b6328a808c2c1046e339c10b801901660904651863b05be341a804c237201209ec7d85009860e08dc673821704f60a3c669831506263424657868d016a0aec1788fc59a0a3f0c67342c7878a085c1638cb300aa402412085ff1f1205cc1e28fc4a01f1a14150500d87fa33f2804c2c7196609841e28237042e3fdc66e900904f60a3c8018cd31f6234141f790010c923e243d687af0c0e183437686f10ebe1d8c68587a1106218741258fbf001a32bc2fc86871a12111c1ab900b8d8e1d2c6865001858208dc8008ce6a0133fdc1638cb302e60f1410b83bb07de400e66e82c104c208dc8018ce69fef0bc468382371fee339a7ffc79f10ae1eea7e2c41f032d0b1e11b8ce7058e33747e282f11a0e3fde1478fd78dba34127e2cfd7078a085c120801900363f141e0860d05793f1610b83c504820b240288ca3046e339c2208cfd03c60f5c2638d0b2016106c54842c980a2328c11b82db19cd0b1e1e2823719ce085c8048fc5058e0b246518d0700a218ec1204fc59ffe0fbc804828f1a0a0a7411b827b1f62334c1308ce71f8a0f148058d0b0c3a192410b8241003600c40288059077e328c680860d09b23f542a78ff6a017085c31f86f10482006c1df500984620f141eb90079a16401637887069fff0a74130823719ce3ffc160900384f60a3c6698fb11a0a192412487a10ebe1eb4800cfe30542328c34282fb1a0d3ffe1e28ffd853a098411b8ce7042e09ec1478cd31f62341432482490f421d7c3d68fe319460144120863b1a0e1a1416482a09fc702b4163829e846f3f8c11b4ffb8f4221643d64ff982de0e9a7fbc69f1a0d3f1e18d8fc719b93fd63b387c89f8f0c1c19483271f8d3fce0f180ad059e119c14f8fef0fa93fc63ba8fef90ae1eaa7f4c7a110b21f120cec0230a0e06742e885409fc73fa4680864105ee341c17a8ca305d233747f18fea9fdb20a43bd4feb89ba13ea7f4c2f519460ba466e80ad05ee341c3428213058218942a7803f1fd23fac679843b054a1eac3ad8775019a078c39d8cb307d6342a7f5c03f09b20f841f18cb31a16078c2cb80cd09de1de43f3c8470fcd3fa617a8ca305ee341c1748cdd1fc6085c143823f1fcf18fc7f2c73b1a153f8e056868504260b0410b801b0062016411a80551a0232cc26c86250a9e078c06687750ef21d6c3b187ab0fce0a9427784350876165c6798d0b1fbf1bc41e04237850e085c7ed8d011fbe0064018805100aa328c659823704760f141ed83e719e6342c10a816f0dde165c0f181910f0a1d6c3e183ab086a10ec21b8cdd19fa3f8619982b6846f01546598051194600c400d801909b2085c2fe85ff0c3218d431d863f046e34146838d0b0a9e165c27787e50fce1d6c3b1879f105a1de47f08cdd015a0b4c0f180cc9fc30aec1838337066a0cc46848caf19a61a0c3238063042217e412786ef07de0efc6794fdf850e085c11c823d07ce18ec6858fdd8e76341a7edc21700b2190411e4fd980a203527e8c8470f2d23c63138041045523be5d988f1079a32fc7e882410476339c147827b11de34127e8cfd119660a1c11d8fd78c7e0f5c6854fd180aa0a1c11c4fcb91e223ce7e2824091df3f2c669826b1fa22ecc324830711de23c4479801b0062014402c805519463f046808cb30c3e3f5466e834f1f993f560568fd30eb61e7c3d58249053e0fbc1d08435077633ca7e9c7750fca03340c584ee9fa309ac5ad8421099a2f327e7c763106217e27e6c6d71a113f2e66988f106ca2ea47d88fc986260c547e3ccaf1a1202d434682ba9f8b18ec7e1c6dd1a0d3f066518365195e059409389988d471a8c2fe86a69f7f084c031831d04951e36433878c823b18f4279411b8236008408e4fbd997e0f4c6594fb99f723dea7ddc5810cd23d7a6f2c3d507ae37927dccf810d9e3e0a7dbc6f10c621c127dac0b50d160afa7d9c2c508762e8a581c6690cd62c0a3fcc8430ff13ec66698ce70612337233fc67f0bf619f27d7c26b04c633027d6c211041e084c70b4fab86923e9a7d4c52f0a4216f27d3c68d0d91150e324824c8a7b150c2d8853c9f4b137431e84fa9f47217c409480f8a8a154a3b7c76f101d3e862c38f9f8a0615c27cec5030b0e15b2366c68d057d1b2e36686050d953e6e3c8882b10dd3e661aa825e9f2f18c433a4f9587420fda7c9c5cb0e493e460e7809708553e3e6848d070da6339a7c6c6110bfa01541204f8b84260c8c21c82a09f1305cc1df4f87841e089a7c2c04f01ad) (ReplayFast.packedGroup 6 0x23ce6518d0709ba34042a7890490ff193c7f1461b9f1a0b7c130823719ce085c13d828f19a6341410886490c3610d47e088f30d1a3f2c1778ca310fe0afc1a6834f19fa32bc2638063024e092c7e4c79f10ae1eec1c0487f9f960bbc479868d10fe0b7c13d8cd3055602d47e44fcb91e61a3443f861b086a0b7c1478d051f1a085c15e801901663f2a479c8f305bd21fe30d83db19e610dc67e83e5196605bc16f822d086a0a3c682827b19a619241088f8d04c208dc673821705720af47eb834b014e02cc3d08caf02ca328c3af8063024e21fc01d875d0029186e16f861b11e70a3c68282371f9a339a30dc61b19e60f6c16f828f1a0a09ec669823719ce1a3480988f320421b7468390238c761a7a810ccaf046608dc67382ef0552328c0b28127135923ce47982ef1f91404e34683db05be09ec6698233046e339c10b80b5069e0aec36682ef0882328c67e83111fef05ac09e89a09f93328c119823719ce32bc0b2812706262682479cf8d046608dc67382171f922e7a30dc61b202a0b7c1478d05046e339c10b8ff720260144479501585be09ec669821104660f9c1f28d0b19661bbc0b783aaa027328c6828f8d04663f2c02a8cb303c62a2a7fbcff705bd186e16f826104f6334c1478d050c921f143af87a11fae08dc67382170c360c4c18a8caf1a1202d434690128ecf063423381bf098a10b230dc2df04c209ec669828f1a0a19243e2875f0f423f5c7c68233046e339c3b38d0b07ce186c5cf476785be09ec66987c50ebe1e841088261051e3414324824b00c632bc05a800d1fae1f243b38833046e339c10b861d0dde17e434090138c360aea7ebc211060e092412583f100c633f41a58cae9f1b0b0411b8ce7058a337416d8ca30166014406e4b69826232ba3eac5970f0b3fac680437989b218a42cb84ee85bf08dc673821705be0b041bc901304790de616f8237202a339a16fc2df1a161cec683863b05be342c5b4801b00a2328c02a8cb30e76341c0f18233046e339c10b87850dda1bbc7eb8cf319fa0f6c1e084c7047610d4178846719ba0de43ea478596d2015465982df1a160164680859700a2328c0f18031003208cc810823507b633cc10a816f03221e143ad87c3075610ec7c68cdca0430b7c6858b690062014465180591a020154659873b1a0e165c0f18233046e339c10b823b05e233741bc82130faa408c67e902119e605bc21d819107561e14812c8570f85408e263843908cd408668684d107fa10aa7ebc2170dda1bbc67983db07fa0efa5b4cfd716d232cc16f8d0b0466085c31d823d047e0bc41ed8cdd06f233cc109843b0dde05bc1d590010f8e211c3d74fd7846e339c6838fd7046e18d433b864f1f1d2da610b83e516d208fa80fc35319f9406e32a8676a023165c7fec4fb1a011f5605682130faa1d6c3d588ef05453f9e03b85bc9fc71d2c3634fd580e6096a7e0c307046e339c10b83150626342465780b50d990e9612b82590042181415f42df85be20bc177863f05e2085c1d28ca31a0e08cc02c823500aa3404659854f03c62ada417c63f042e20ba7c6cca31a0208dc6738217086a10dc15e82b719fa1a2c1a58fc11a0d0b7e31f821705be20be1f3823a874b0f9c11f42df9faa337431f821705be10d421d8cf307c63f7c00d823e85bf0f9c16f437999ba08dc6738fb1061a0de40398cae85bf0bec6518cdd042618fc119823719ce085c11f801700aa32cc1bc8ff305be13142638b6f16c233f4254842a86f3337411b8ce7042e0c1c7d8830f04b6196c68442df85f6328c02a8cb303c600c40568213046608dc67390011fe61eac1bc875b0eea0322119c217078a0b7c1198435074a20bc5b4823f00363e346858fd51fbe0bc4679843b19b93e361e283a5042e2da411f80551fc52da631d8fe6905f0e941e28217047618ec7fe43a596d20b7c1198435078a085c1d2863f0482006c02a8fdf19660f2467943a5851e34145b482df0466085c68583a519e6406c1eb8cdd1f1a32ca1d2c28f1a0a187413d8cd30c922da413082df04660f1411b8217074a0e841e88cb300aa090431d86411a0e340426c8f8d19ba3ec434282490bf21e8442c882e9f1b0f147c6805505be08cc21a8217057a02cc8088fca96d30b7c11982171fee33745b48cf3203710d41e2843919fa0ff41de83bb0de205cc6858fe387ae32ca5b4cff719ba0b7c21d82328c47215c3cf42df8422334c13d821319ba0f1410b82df0c760bc411d42df9faa3ff45b48d0a84670f1411b8ce7042e08cc31182c1047608e431d80511a0e0b7c6514623878a08cc10b86230c7608fc02a8cb307ae0f246858fd3a00a33ca311c3c50466405c68084d9042e341c7ea8d0b0c463f8c7fe8b6919ba3f9c11f803100a201546518cb3015a153c7e98fef05493f9e7f38d06a02f085c02c8641047d402631184d9007e153c38184ee9ffb341c1e2823719ce085c11d86351fad3f8e7ea8d0b1a0e0f1411b8ce7042e1a0434186851a1233745b48fdb0472340400c80510576328c1a78fc18a9e3f025b4cd07078a08dc673821705de328c1e583d719e632cc02a8173047e17fc31a86411f120f046828d0107fe0ff4154854f19a62da467e4fd5846e18fc7ea4b6984d60c445b44fd59a0e339c36e8f8f1a0a0b1e3278676846708dc673828f1a0a08cc163861b85e2)) (q (ReplayFast.packedGroup 6 0xb540068cbf0c5610d410787d519ba110467e84c707aa08943ca88590f7a0e0439d8d070d3e0bcc30e47d58f561e7c150829f0be20024125475d886a110467e84c708ce078c34f82f319451a463d58ce7043a003465f820f004e006c016816d02e632cc02086910eba0ef42ff860d0de2342c31583d904521e6441c87891f821f5415e8fdd001a32fc1ec804105e6328c0f1901103211f560068cbf0082083c1ec862b04521e6441c87890f56337415087d508ae06427e0c00d197e0b0416182bd19b91d760068cbf05aa10d40068cbf1966010410782a119ba110467e8fbd098e088c3cb88470fae077c2334691801a32fc0b98cb30082006c01387ab0f3e334c673820f0bda17c4125800900c632bc3ae84351f6633742208cfd1f7a0b5426382290f2a1e5c42c88470f7a1f5c1c084670242078c651869101aa0bcc6834fb3841e0b0c14f475d8d02009c10e83bd0bfe1d747c6c69d1a0d1d7634086850eba1d8e15f8cdc8ebb1a143418cdd069e34222fac00d197e083c1f783ff19a6098c1244521815a003465f8cfd041e148421c829e8a431e4c0068cbf007a33f410787af0ec61f1c2fa8cd30eba08ac11185ef0c3218ac310862d04c2342c6828d010cfe19dc290852f0c0e182c32884390b7a1d7c67983f107511d7e1ef840102ea0efa3aec5f519a61eb43af87a10f260a740068cbf007a02e467e875d06051f96319842b0866100420181cb1f5216f4329867a8ebb0f140068cbf041e1d7468586370fca3e1c2f5824907e23f4a3f2c637078a003465f826104ce341433b86070e151d7600683d5197d17d63c9800d197e00f42fa8d050caa1d746798f8d1f663e1c1308fc11a021f9468382611fef18bc33b47e589b2003465f8793007a3e1c13087e50a9e40242758d0b0a1618c433c4fc18c660f1432a8219001a32fc7e08d0b07b232cc1ff825d1f1201d43798ff39f5219e27e0c633078a40127d9c3c5001a32fc30c862b200d3e3632a800d197e083c7c6475d8bea341432a8793001a32fc01e820f0eba3e3611582230c3223de13086768ebb17d46828655001a32fc1e78d0b0eb70a1430dc6310ced17d63c9800d197e00f4107862105bf08c4115423780ee0972119c0571f4908c61e28219001a32fc7de83c707aa33cc68583ff0de23e22006c2df04f60032008c2a3002217e2006c23719ce133416f82611f1a186c66e8cd3046e3ec41478d050c9208c43bb875b0f76339c1c086d70dba3424683823305f6328c7e08127001a32bc1ab8cfc84670b7c1478d05046e339c36b8d090dba341c34490228463186c66e86810d0a341c31d869f0c3633743438d090d0a341c2fa8fb319a60b7c1478d050c9208dc7d8821304c20bec65180ad1f82003467e8357195e018c7df87a111ee1d7c0b681730eba08c2006c2df045e3ecc1ed8cd3051e3414324800d0c3608dc7d88cdd042609841198ce7042e10e4263900120063fcc3d683ef19661d7c0b98f890f42184c125805d005d3f066518fb307b6186c11b8fb104663fdc6734fb399a633cc16f82610c36337410982371f620a3c68286491f661eb43af87a104920fc467e8fbf195e339c7e0902120260b7a7e0cfb30f5e1d8c3e3861b046e3ec47c68233204e2e7c7e084352029409e66982df04c2186c66e8213046e3ec41478d050c923ecc3d6875f0f4209241f88cfd1f7e32bc673902186ae3f327d9ccd305be0a3c68286490c3608dc7d88cdd1f1a0984119843b04260a8414f85f30012003c1258fe907551dde109879f0f56092c00482a28c3b04f465143e190b21dda118c015007632ca006c3e1046233cc00680270032186c11b8fb119a6337410982df04c2085c14783db1a0a090432485ff04920fbc1df43e1846233cc00680a70032186c11b8fb119ba084c7c682170f421d7c3d682a30d0a341c31d83db048108c6053861b046e3ec466e82131f1a08c43d0875f0f5a10ec14f42318c3a0f8430d82371f624082006ccd305be3ecc30d82371f62003467982310f5a1d7c3d083e12043334c66e821305be098467382491f7e0fc46578cfd051e0d5c806cfcd1a093ff643388488463186c66e821308764002006c61d05be08b411883e1014e00a401380190c3608dc7d88cd319ba084c7c68261042e23dc124824b1f7e0fbc0068caf07760efc21a84470dda1bc414f83571a161ebc68487630d0e20c42fc86291ff923de16f822d0c36337410982170f421d7c3d688f68c3b334c7d982de87c3408416f83e1045a009c30d82371f62337410982170c3a23de8008435087240341dd461da042334c16f828f1a0a192430d82371f6208cc1f0822d11ee009c66e821304c2085c3d687af0ebe1d8c3d0883104920fbc1dd83bf0c0e183437686f1088e342c30e85f90d0e402c684502185be0f84809c22d0c3608dc7d88cdd046633cc21d844917d13f8e3438d089f97183436343e199a60b7c1f08fb38c920a3c68243e1814e186c66e82131f1a08dc7d883e1086a0a7c3d6875f0f4208cc5cf8cd305be09847df8caf01620f946598ca30c3633741098233046e339c2668ff287c308dc30d8fb107c232bc7c6823719ce04c40b4898c8eb31d6400a43e18c3633747c68233173e08dc67380b119463ecc67983e11966078c5444fc19f1a08cc5cf861b19ba08dc67383db1f6633ca482c1270701) (ReplayFast.packedGroup 6 0x93a2fac31b08720a8414f85f10012093a27cc00d197e083c31583c5008208ac3cc88390f1205b41ca81df03210e562cb8d010bea165c680802d003613ea186c4bd001a32fc10783df1a1618ac1e283dd19660104115879b10521fac3cc88390f121e4c42b87ab043a328c0f187630cfa334c1ca82671a0a0c341e1801b005a05b40ba81910b2e34043c2863309f23ea43288616861b003465f83df1a1618ac1ee8cb300821004201867f0a163ea4186467d802208741ff83c30046095c19e83390662342467e8f8b19b90e56651876307ba32cc0f184bd001a32fc10783df1a1618ac1e2804104561e5c42387790f26215c3cf8011043a0e543ea82c90c8a19243258d051a120cdc7d382bf016a15b4281867c859308740068cbf041e0b2415f8027016a0f0c65783ef00c60932164c00d197e083c183833505911f5665187ab0f3e003465f820f19ba02b406481211f1a0a8c3ea85f108723efc67e8caf099e0cfc1cd4f8d99ba0c1c18d8cfd099e0e6a1cacca30ec60f7465981e3097a003465f820f07be342c31583c5008208ac3cc88390f121e5c42387790f26215c3d5879f00221a047c680c902423e6466e82a3060e0c7c18d8d0919fa1a24267830307293e663458fdc9f1b183c2fe800d197e010410e820f0012003c056819119ba165c3468d011a1213ec325801b049a0fbc1e1476387ba32cc0f184bd001a32fc10783df1a1618ac1e2804104561e6441c8789043a105c1e1801b005a05b43b181908f0b17f427d47638b2e340427d85f58c723f7225ec3df1a1617fc306873b1f19124e17582bc862f141c01740d58c0e17fc33b4011843a003465f820f19ce0044130826304e2334c68283ff0caa0974010802300ea03541dd83c3078a0f741ef85ff0c1a1bcc6598d0b1f820104315822b0f3619ec414850b1f521fac186cd0101ef13642cb84ec81ab339c0068cbf0022098c669826107fe08741388d050caa09740398caf00ea01dc012802304b20c1c21a80d5077e0f141ee83df1966342c020862b01ee337415a86170c5e3f7207bc20f058602bc14f87af108e1e5c11540d58bfe1bcc1d985bd085e174433d401199ce124c1ff8011086a0c5c18384bd19ba03547cc800d197e181c32d86551a123414310830c81ab10d400b802300ee01d403980d5195e1bcc37883b30b7a03dc68544bd99ce124c0088317069234247c786d71a0a18bc142901a862f0ffc10e84bd01aa400a186c21d001a32fc10782c3061e1a1c15087af108e1e5c1128227078a01047c48cb281ab10d41ff821d001a32fc00b8021004601cc1df8caf07be342c2fa87930f2a215c42c87ab0f7a035466e830d024f02bc7d940d5801a32fc16a844119fa0c5c263873b0702341c090812719460bcc06a44bd886a0ffc10e860707721bcc37883b304be342c00b807700ea01cc2de8caf01ee3374220823119fa07e418b81eb163103de0068cbf0c56083c18682c3015e0a7c3d788470f2e08941ec8cb30396065a008c49307fe339c10e800d197e083c3b18fb10f0a40047e082bf19ba401c30386ed0de2097c12c8d0b0046017403982850c560eec6578d05078a108405782250f26215c3d5877d105a3ecc00884391a1233f425e86c903ca156c07b5007843a0ffc1e180232007095c12f82850cb64032800c21d0c0a183412f802307851e16673849307fe1d8c10e90072006008c0398251078632bc2ff85f50f26215c3d5878519ba19dc800500799ce124c32d865520191e160578784a007339c24983ff0ec6087412e828520023e6466e40118d0e191c0084f99801a32fc16183ff043a17d43c988570f561e140578caf1f320d446848cfd1f171a1c7c550019a0a339c2498fcd86923f327d8c3ff0ec608740068cbf0042009c05383bb07860f743038cb304be010416a85f50f261e5c42b88470f561de43c28cdd068e02cc6578ca303c61a423c2c00d197e0b5410782a31f661a1c21c901f1a111d8e10e83070ec60084013825f0c0e0f0a3b1c307043a1e1412f802300e60f0c657860d061a1d8a3c2c3070c0a196c15f8d09061e3372249cce7043a334c249830706263ec418a8311195e342467e80b50d1a110415f449399ce124c42b87930be91d760b9819e8beb003465f820f05aa17d468583df0de21d746838627044e0114680875f8c7a1c2a3aec21d0de21d7c1ef800d197e083c31b861d0446089c7de862d0c423e246808d050806137402b8fa909f1187631b800d197e00c402287848beb083c31583d50449124e6698ce7043a003465f820f092618741e283dd07be32cc68582d50bea1d7466e87d5087233f468690011a12192c3438776a00313447e9c74b0ead1d763ae868d0d163e3a3aec00d197e083c67382d50082088c3cb88470ef21d7465181e30d2232bc05a82bd057e0c141a78d090dae34143edc62f0d391d7605982bd05e63f72348c0a9024e03222fac00d197e083c67382d5196601041118797108e1f5c6858cd3086a1cec3ea8d0719ba1a2c220875d19fa18e431784c71a020a6c233859703c6328c1798b5c89271f6c3d5879f043a003465f820f07de17d41fe82470c8a17c43258cfd0012018c6848caf0d220a8c66e868d069e02d415f8435098e124c39f86c68d23003416a8cbe8c3b334c673821d001a32fc34883bb077e17fc30686f11a16))) (q (q (ReplayFast.packedGroup 6 0x32ca16fc01119e6003465f820f05be342c1e786ef045600141ab42df801a32fc107861d05bd0b263e3816d002233cc0068cbf041e17bc11082c9196605bc1abc43b07550b260068cbf0c5617d4685416d802233cc0068cbf041e05b46698339068a0d4c1a88ce719ba342465782c3076e1ebc423879700620f141e78d0b0592186438742c9802233cc0068cbf00620f3c685820f044e18747c74223841e1e5c3d182270002091a0b6c22319ba0044679800d197e0f1c165822319ba003465f803105921e4c657885706ae05b46844785800e17e2111c01119e6003465f8333069a339c684864b1fae1e7c42b879305aa0044679800d197e0f1c018c00d197e083c1118225006201143158d011f4a342a3bdc04f005d1dde31b86a48ec702cc7f040df86823f8c0068cbf041e0c1c19f82a3015e32ba06dc0db0032037a248c4c509211d7e183833109f633722fac62d046634022a7c62f0caa0a0433b416d8d0e05b2290c689060512f66848caf076f1a1c19280af05450b26031831d041e0b2412585eb0be208947cc819c8593083c3cf87a110ae21643c987ad044a17b40ce424d90721f62118c1fd13bd0676057831d054505b618f864b0eed016e3c488390f31004600884bd00b50336176901c80b705b41ff8cd307fa33f416483b5076e0eb41f78011043a003465f820f019a32cc7de804104623374290805b05821dec1718fc71946341c059868b05760cdc19a8d09195e192c35080630c5e093c682879f04ce215c3c9822880b708c466e800d1f7a32fc107819d0f26215c3cf805b1a1609347e38b9f066e1e12126c2ed1fb9016e0068cbf041e3ea468282670c9209241268fc700ba0bb417582af11e600bc3af805a8a43003465f862b0c423f920cec00d197e32cc0208fbd041e0672118c00d197e32cc0208fbd041e0b2c2fa88570f26067611582310c563f92066c16d07fe334c1fe8cfd07de00440068cbf041e03340ce82c105da0be466e8ca3063617d442b8520833b03340068cbf033a34042a78cdd0596004416480cd033a34042a78cdd043a05b41ff8cd307fa33f47e383ad07de10d40068cbf041e17d442b87930ec608c468282950fc91d8e0068cbf041e000c01e829f19461eb442c87dd1f61153e31c901c833b03340b683ff19a60ff467e82c9076e0eb41f7800d197e083c3168045033a3374165854f0f26215c2fac79f0f5617d22a7c00d197e083c115823107aa3414685862f0e1513ee0068cbf0596083c7c5829f1a1202bc1a18cae833b08740b683ff19a60ff467e8fc7019a0b241d683ef086a00440068cbf041e1a2c0ce877b1946013c0598fb101b20aec3ef814f066e211c6578d090f461d8a0ceccfd1f8e06745cf8459174906760068cbf008a18b467e8435041e0cdc19a8d09195e192c031824f0f3e1e8c42b88470f261f7c1138261073a3f040b140cd82da0b241da83ad001a32fc68382e30926328c06690031a02153c5e6845917650336683800d197e083c0b683ef05c640043c988570f560ffc66983fd19fa1e7c2fa8cdd05920aa4157821d00220eb41da849319461e5c423877903c203342a78d0109ba015c27d84f5005e18cc0ce40cd801a32fc01e820f019a033c004812120120934130839aa013192468282950735401e2f8824ea007015c0cf5001801a32fc0b682c9076a0eb4800803d0926328a800c00d197e0b8c313816d05920edc1d6820f045608c41ea8fe59a0a3ea46854fb1809e3f0406c80b11f613f060a78fb1995e1324248c1eb09213ea631887068927013c0cf416d8926341c0b68f8d1fc93e667f787929f1b08741ef86f1077d1fae41487ea8ef700341708cbe89270b2421a8011001a32fc10786a305820bb417c844719ba328c056877b09260a9434086871a121a742fd900a8ef7003465f803d0022133c3d787b3108e20a43cb877b0462341414a81e1019204841cd833f024a32ba3eac6230f251d9e0f080c88927003465f820f060e0d047f182a0877318bc35083958c0a19da118c00d197e1884107822b044e08c4186416d804e006c0b682c1001a32fc17080dd194505b6006817319660b241dc83b102da10d47de83951a0e077c2498d0b09f318dc3834493801a32fc020820f0c5608ac3cb8799108e20e43eb87890ecd0e560b9800d1f7a32cc16483b102da004410e8395037e10b421784cf04fa0e241c68cfd19a63f1c5cf4395801a32fc10788f10f3220e43c4804103be0632186c26719a50b2600884bd001a32fc186821d05920ef43788d0b077605cc65983d90926083c315804104561e6441c878902da10b40df8395031d0b261ff8cd307fa33f41f78493061a004410e800d197e13e468586f11fbe05cc6598fbd00820b2438344f987fa33f4249830d0022003465f83d509f21f54558844f15651f560068cbf07aa13246168bb10872337417581e1194513e600884bd89aa3432164c00d197e083c2fe86190c6208ac68287930c92099c42b879f0592092418d8cdc8927004410e800d092632fa186c011043a003465f830d09270b8416582e31946337468380b30d16124a186c00d197e0f7c685862b07ba32cc02083c500220874107822b0f26215c3cf87ab097a0c3427c83c307de0ff41ff8cfd19a617d466e82eb0166124c15b8fc70d1a1e1619a8d09195e1d8e325867d80c6) (ReplayFast.packedGroup 6 0x16f2018c68d0d8d004e38e874e800f086432f8236800b0044679800d197e083c0038ce70026001416082c305b20b5c66e8d0719461a2c059800b196601041e6816f0062037c114879310ae1f0c1d586ef0eee342a06fc00719ce003465f800505b2341c1618cdd05821a2c30c86a48063001c673800d197e001416c8d0705863374160868b04e205b2005c04f01b90016009800719ce0c1c0088cf3001a32fc107800501be002c66981271a0a09c4018879310ae1eac3e182490756003c7d982228493037c0038ce7001a32fc0938d0504e200c43c988570f56002c6698013060e083c2f982a11f9a3372111ccdd068e2da2093c01119e6088c68586ef001a32fc31580df0016334c142865504320014009800719ce09241428655002233cc0068cbf041e0fbc205840d075209f43e48d0110720114093422381be002c1118cd2849309740398b6881bf0044679800d197e0f3c68583c501be088631b870e81bf037c669801119e6003465f83cf1a160884111c6550eb508860038fc481bf0044679800d197e0f3c685800719ce037c67e8307041e0fc413182211a0a188432482490f3e215c3c982270c3a3f0a110c01119e6003465f83cf1a160f1414f4005800e339c06f8cfd09960012005c00719ce003465f8263002233cc06f8cfd07e2004c183820f00621e4c42b879f0f86091c00583a6824f1e6411540058026001c67380df19fa0c1c0088cf3001a32fc1078005195e049c6698355068e342466e868705421eb442c87bd070209841388280824f0fc413183810f7e211c1108222800b001c67380df19fa0c1c0088cf3001a32fc107800519a60fc4131806307023ffc1234005800e339c0088cf3001a32fc1078127108e1e5c00283c5079e342c16f8d010c5a01141138271053e341216fc63d0e1d0a7e318870e824f004c0038ce7060e003465f87af0f7e049c1c08cdd04c209c41a482819a0a3e3c32a8ff6800b004c0038ce7002233cc0068cbf041e1e5c3e3803104e2341432a80050062098430d40059a1618ac377822b000a0eaa13ec6331fe505b6682862f0d41004e0088cf301be10dc67e400781be33f40088cf3086e004467980071a161bbc0068cbf0c560f3c183820f050233740b68cd3067a0cec13e8d09195e02bc15387af108e1e5c3e3883107560014009822b0bf20b343238d070a9e34120b6c28119ba004467980071a161bbc0068cbf079e037c67e8307041e0fc41d487c910721e943d8829f195e0d0c68486870c9605b214fc0af00c6401c1534281802233cc0038d0b0dde003465f83cf01be33f4183820f066a0cc419b8caf19a634241f880630c960ea47f4824e800f003465f8281000e18643138d07019a0a0400380df19fa0c1c0088cf3001a32fc66e843f053e32bc19d8cd305be0fc43d7884704410b7e06f8cfd002233cc21f830709f508862f785eb041e1e8c3e3824904420ea214fc0df053e003465f8281000e188468286271a0e03842a78362853f0a0400385eb01be33f4183801119e6003465f820f066e0cf41a18cdd19a632bc21f83f100c602bc1278ffb054d0a0606f8cfd060e0044679800d197e083c34085f104fa334c1f882811a120cdc1a1835719ba32bc683843f00c602bc31b824f0f4221643d6829f05930b0434f42818d021a1c3418cdd1a0e0bb43bb427d86620cf47f18cdc800f037c67e801119e6001c322828107e2334c19e827d1a12191c30d8d048503191406f8cfd060e0044679800d197e083c1408d09066e0cf41a18cdd19a632bc21f864900c602bc68282a70c621ebc42387a311ee091a140c6450c96191c6698d050502186a003c0df19fa0c1c0088cf3001a32fc10782df1a0e001c41b87e10f4e1ed41648cdd066a0cc46578cd300c60fc4127435781be33f4183801119e6003465f820f066e0cf41a18cdd19a632bc16483f100c61ebc80c824e800f0b7c68380df19fa0c1c0088cf3001a32fc00388590f2a1eb43e282c919ba10dc0068cbf05c6004467980df19fa0cc466983f1001a32fc1e3820f074e001411542c9841e10fc166900e800f1e840038d050c620b7c68380df19fa0c1c0088cf3001a32fc10782950cee195466983f1049e00040318caf066a337416682c8800f003465f820f06ae001c02280410bf2340465986ed0c7a0fa438544918bfe1c221abc0df19fa0044679800d197e083c1e382c90596337419a8331195e334c03183f104ce150c3ea822885bf187406f8cfd060e0044679800d197e083c21b83c705920b2c1708cdd19460cd41988caf19a6018c1f8824f0f3e1e8c42b88470f261f7c16082291f821244130839c85930044679800d197e0f1c06f8cfd086e0c1c107822b0f26215c3cf87ab05421d7c66e8cd3066a0fc433e8cae82db093c00482a681bf003465f82c919ba037c1668d070586339c0b6833919a6099c68282c10c5e1a9a164c16d001a32fc199834519ce098c66940df82da003465f820f0592211c3d780df19ce098c669835306a212f2164c16d04c20c1c0088cf3001a32fc10787970f4620c416482df06720cfc1a08cd3195e342403186870c96093c26783ef0bea342c1ab842b1a0e0f1430e822a8beb083c1e786ef0f0a08aa1abc00d197e083c1ab42df85921f1c3cb816d001a32fc673826319a60d4c16f8f8e86af10ac1e283e911e2)) (q (ReplayFast.packedGroup 6 0x208632d825e8ed31da44104b578e6a1d0a478c6cf0abd216642c872090cf1a54371485f8cd2147242cc5a90a29215e2a2855e909f1ad42458746909b1acc2af45eb8e5a17aa423c06f0b79210e0da802e907315e434a88378aa2157c41ac8070ff920ce1bd8b56905b1c5c41b4231840208c2093c62d024d0e9610d83a48ec70bac3b1419d84220672415c2691f5d20a610a8ff8904f084c8074825841e23c2123c211048d0ea610a83a8875708541d5424b8422092a127c211049d0a8e10982a2854b084c15242a184260a82153c213054d13ae26c84ea89db136427644ef89b213ba112c20f044908ae107822a8ac3177c2b0459d8b2216722ccc5910b311d0e2f0874283db178c0f647458bc21d123a0c5e10e8115962ef85648abf177c2af45638bbe158a114c20f04511fc641587f08f0720ac3c147fb90561fea3b0c8470ec11dc642387708f0f21643c348039086200a3d4c8430f51206e427881a903f213c426481d90be20723ffc85f0ffd1f86433881e8f6f219c3db476b8fc21daa3f6c7e10fd91e0641487808ee720a43b9478990721e22411c85710451d6642b87588efb215c3be45f9906617e2411c82d0bf1208641a85f88bbb209c2ee481f9046177240ec8250bb916be41085ae903720742d747f1903e16ba3f7c81b0b5d14063f785008ed71fc428040158ed600523b2c76500291d863b080149f630f7c378817508020efa3a3c5e10e8d3e4e38a8f92973f17445cf437980860de21dbc213076d3eae10c8fd49f53086c7da4fa5843a3f7a679c65b1f551b3610d86cc8483085c120423f842e08fa279c4dd09e508ee10b823a847b085c11e4239842e08e212ec21904b9097e10c825e856f086c15b425b8432096a12cc21904b1095e10c825689eb137427a44f789ba13da15fc21b057d0ae610d82b8857b086c15e42bb84360aea65fc00d197d00460088cf2878308741e043c3843a0f0a1dfc21d077d0eee10e83ba877b08741de4f89843a3e2237ac7190de912d60dc84b49f3f140c2c485409f3304147cac4af03e93e3e3c887249f1712e41244d018c621c14303867699bb069c1fd42278e36089a66cc5030b792f3e270853a96a31ba43fbcb510fed2f364318805905620125e5c81710c52f0627f880f0a2e0a0614087fe853f0a7c28a411d823a285c32f866b17a2172c37e87ad0f461caa4cac5cb0dfa1eb4476c7a30e4d217607c80ff005d1eb62e587ac823b047422b8bc0823b21743ef8b0d03fa26545e886fd10ba197c3358bcd0d461a5408e858d14e60e5c25888f702da2f3c58685791ebe3da479a8fb703d6112c19a8dce823b2f345e8865f0cd623b45e5867f09c63dcc08e8f4e99a716e42a04cb38e2a1c9242ecbd30cbe19ac5e887130e5a170c37e87211096217c42e873d0d2a2f32657c7131027170c37e870b8e4a212c42f88130e15191e10b8646896b12d40fb4bb38bc21c4c3a14ba5909e1fda5cfc1ad0132073a432c7291092219c2f088650e851f1e42387c696d31cd42f084830e2e1d0a5afc7150e512d7640387f296b7044c7cf459b8b22166a5acc0c30a8a15525abc66b1e21146e27f851a96ab1bac5a9c84d16a3213c41f4af790921ca23b4c01510521da2539c5d1013205ac0b480b101ba014c02789fd8a7625f62dc81ce8f171fe43c548f782123e723fac7290d661fd442848179056205a479cd11198a099c66c480790ce201a420c64f0d8920c62f08713106120de24587d890631ad4374874710330f3c41d45a38b4616841fd480d8b22170c0c587010b391fd637487e5908621023f1c66b0e511f7e259816c8fbb338c73d82651c6d1f6612283fa8fa721b43dcc8430f711f0e3e1885c8f9f172c2c881830dfa16743e5c7a30e491eb62c881830f591f261ff83ec8f8b12543aa80128f87217c42547a58e5a1c4c2c885c30dfa1e923d8c5910f5b1bf42ce47ab895a004a3d3c56902351e962ce8813102e217c415884b10d2218c39087410d9e1cf23d1cfa310951e860478085005d1a9638087248cbf197c53986a515ee07fc0fd87a08d4b29cc32f85430d491e865ab841d13f91e7e39683568f2f219c3e547959ffa1f2a3c8c3cf10911e1643388190b5d1dde38c871b0c2d1d7e43687099086203232fca7316a6197c3848af68eb71c547ca470983fe07f40fd8b5712fa27f42e7875b16be1d54384475b8e5a0d5c432886710222d742e1870b8b221bf40ef859c8e1317a42c68b5b0d4619fc5ac86838d2a19a47ba465f94e62d4c341865f16be1af625387550e9e1a9e2dd81f28cbf197c4be820713fa06b430e86a68cbf197c353c45716a9197e39685e10e2a187424c81ad03ea27f40828b5109161d0c43288671092197c7c946a588ba2d5a341cb5708ba29ca33ec4b303e5197e37e8b5c8cbb171c33487288bd7178424785ea8c8f18d411d46458b76187624c81f28c370fdc2fac84f0f9d17ce253874e814b12cc3a940a38146005c05245ef8d7a1b0430b45eb8d6a1d122a1c49f049113ee07c81f0897b1f8c3e94237846e204a1e7c86710c90f362f0871708ee1d0a1d3c1f3088a06cc0dc83be86af178438b848d0e850b7e281854085b3217c42e42c38a3a0a7e409828190be1fd213ec4ab049306e40f9423790be21a2113c64f0e99088e415879082db06b40f94127808a089a06fc65f0cba) (ReplayFast.packedGroup 6 0x423e2c180c31ac9422e37683aaa113181433a485da0a621740fa40fb81f60404017508381620462821c5832085420639e80c520210ef62ff83bca0cf126426b505b8b6a16e429f47d58c423e1c3ea824aa0a706cc0f94fc187960fda7dbd03109d5307e24081a9210207543e8822303d92d6624c81f491e306cc30e46458c8a1d3a433c04701ad158e2a28562909b0aa4221475b836e3eda385c5810a8a13fc426441b8b0215144788fc086c304140fa41a38b86062c82e418596b20614385842713ce1c042e1841b13b60d840d181a913a218744ee85f30d7a27a22f9c71520a50d86213870b0836276c38a818513ce1c042e184210be627a439288490f1a1e5c1e7905b13ba0d844e8849903ea41743968fe907921d043a189e507f20ca408989d686c3106c21389db091a0d5c1fd87470bb6090c35486b503da275c0708389092e0d822f9c9e70e02170c3aa85f313a21d6c33489e10b9a278c2f484910b1a161c2298695128227944ee8f8101ca1a8c6f0906502351d6e3aa85f313a21c54393884910a21e5c3f2875b13ba126c3a8874f0d5216cc2f4857510ce278a385c1850dfe2d6420d8421030a307c38584910382347414683d31ce91c2e5ac841b0842419c0c28c1f0e15334e380818719a5307e2688755183e1c040c38cd320431c543898aca99a7172c7fe4c1f8b962b2462f8af50dfe1cb43928fd7109229bc1e78fe90e822bc435a908715552d662318184945b323c35b8c20932b1ad43598c1e915f4084394470b89223852353c5cd0b1a15022f9c4a70d4e17ca0c2cb590b86420c83384270842106c2488185115e28b437e87150e1522ce38a8994915f060c37e8e148c3f17342c685e8830b170c1308aaf115e22cc4ec86fd0e2a385439281c1030a212c68e8fa305b20a4c141828d0532166478e8eab1cea3dec30f86dd0c9208a439e87930e621cbc41148ed8b8623b42ce4b5988422d6440f908b185e109c51985cb1576106c6148cd316bd2d662108abb210620048448669187a173462085e90d2a2d62844c83f10d610848458c2f083630a484190891892126c3a8874f0d5216cc2f4857510ce3102844c71521121e7c24c8b28a11b172c38a8fc2a117108422b8aba96b315d42c3858d188a2d644d850838842420c55d908b08ae30ba845c4210eaa420c624841b1852109c51985cb1576317c268908910d6207c3948cd38cc219a461e908b0b9a07ec1038b29136218742c68cd2a117026c10389b0a1131cb43cf87431fd22ca42458c4517da421e08981f4a1071d5421384210836420c5578a2d1856421638987cea107170c3aa842708421c5484186fd0e5a1c9442582d90e7a32bc34a8ab6a10728d43e78abca10306a43ad502389c6408a3adc4810eb541fe38a905ea0fb3f443bc507ba0f60b5416582e11ab141ee83d8d41059e38a283dc2c505b634fa58dcb1b091e12145964b1b9636121c5f84b1da0f6120c2468b1ca0f7122423f848b167141e602b8fea8a6b1e4439445258a6a14942de46518ca619442de50778b020b0a83ac7a30b3941ce3898715137541c62e187011ff941be271859a97f712342478bfaa0db1bfc7c7c72d1f1e1d0a62fc7130e2a317a835c7130e2a28f2834c0190575419e21384210335419624b90638552111a830c2b10c2d417e2e1905d8dfa3ff282dc4830eb541663c88b68a0af118c2298ad48c371c5c30d43a1834e1c545b484830742186e30d886aa0ab1c543e750539f1e2da2828d03f0a71068624a90388337068400d819aa09f1bf4392504d8b823f0280fd01f1621412e35a8746a0930dc435a86e8a08f02d40175045811a00ba821c6950aa9410605982baa07f01347f541f98b7607e281ec4851fc940ee33886730c2d1dae3b58014a0730eb4222503786aa1b2281ac24307f140ce11590318fda1e7235dc6bf0d76185a817c63909ed40b608681f0a057201c2b04fff8d661cb41e78fff0e8a038423481f6a0531adc373502790b61cf2811c5991f7a15625d8c80f1f7a166241ac6950ac220d42aa4805900a21ba548c8ed0b311c3e39987e0823b1c3c548811d084a118c5d850218fe2214a7e7cfcf0fad407e061901d8d2a364280dc5b70a814056281856aa02719ac39550118bb21552807c81f174a21627f9c6951fe61542806c34f1f4d402e2d985bb039d402627f8856821f042c087802ea00f19bc5af50038c823faa800c53b09c2166a7ffc3cf100e1cb435987410b521592161c4e30586166a7fec7cb0b392f2e5e5873c9ff7157c3af87409ff315547f9c5d90e793fa63968fe18e263f827f2c6b50e893f8e39687409fc31acc3a04fdf8e5a3f7638987409faf0d5c3c88f929fab16442a0853d09fa13843f78fa30b313e5e3188f971f9b181c3824a178d8615ba0dac1b5142d2f3e2e28591034a178c38a8f931092212c3c28fa309fa2f3c2cc4fc789fe1582421c04d09e906ee0dd884281fb03f47ce4fc580a603727e1c81f0e513f06271859b0aa23ef64018814853f138c14f859a8edf157c37185158ede2112140c515050215427dbc1b3005d2f4e3898bd18e5a1d0a5ddc6950dcd285e1d781768e1f285c3878a1717a2060c5484b0d8f461662387cbd10b8a1bf42ce8fa310962a4465781fb17a62c347c58f9317751246248870e9f6b15142b04fb38c423e1a7d7c1b302ed)))) (q (q (q (ReplayFast.packedGroup 6 0x10dc75e516189be16f28afc0d101a600ba586c5c316193e462d985bb0e3a3e428aecd6d0b2e34c233dc5fd0c0a19ea8adc1ab02ed25f671c82e31df116c62d8897ca26f0264443913688e311bc23851598a8214ec8abc6331fd51a962e186a4a2ab164440e4ff591a6235c01748b5916e22d40174cb58cd232d23fac5630a2a1ba2391c7130fe917e67fa85f88b431c8c2d0872aa2a71c4c3a3c6b30e8e1d7c2b151518b8619a42718b0d961a1caa387c1d50e1d429e2e186fd0b321cac27090a6a27f170c89f514f835e022c0e7514d895e07ca8a5c6fd0b861c4c23e8f8ea2931c4c39a86b31ff5451e38e8719077d450634a86690b02151427f876ea277138c3e550fd82121b0c2b850f58d6615e437350c78cd619a4504447188d611c459950c38182431a84cc713213141de2e09076a177172c80942c38b820b0a14fc5c1053d42e623b90f4a073123c87e484f8e2e213a58ec1b303e11916259864496372c6c39f8b1c9bbf12b481c4cd58b962d7a280c4db0a0108c61028230879b1cb41e649398cb6430a499c68d217524b602590b8824f083c093476384361d8a495c6f30c1a181c36487528f4b17843d248f5835a1872445c73508e22eca37ac3b30de91f2e37e87cb0b3120de2a288369073151441c4889810244ba443c6090c0219da43bc6950d2e23d2402c86905b21cf2341c5791009045e30986010e0a1a0c8a1860f0052182401281e51116045c443887703fa233c0728de10eaa24ac4444877910e178c43b892d11121d547c08695110924b60ef914092571b143598dde91171a0c4458cd50d06221c495488b89ba137c30486010b9a161c29c853b0cee027444548878dfa221c0fe88d69257180430486750d2a450c7b986690cd606144754683a2861a0c3aa8931126a24b44958939126624be33487130b8e14d47f4492d8c12183c36286010cea1a54496892f127e24ec33486b31ee124b630986010e0a24b2498c60f09be18242c5913b0ad924b634a86010c1219d426e860f0d8a24b427186691e9d24b6498892d0dfa1acc7be493589ba137c30486010b9a163429c853b013619da341c6130c12180430f87050cea007c0168029004a1a0c49a892b0cd21bf47bd46838d2a1a0c49791458dfa3e0266ac8cb03fa2212479ccd511e609b41398e24a2871804307869c911323640fe8888a2831e94443513f8dfa2f2a89ecf5f1e021b4c7b0513b82121b1c2b551398d8e15ca898c289047923fe35b86b311fd33566888e9f04ca39a2445ccd51116080443b4cd583f607f4438482b84ea44c44158e2104de335289bc4dd09be44d62e8853ea267087c17190ce893b127426b513184ea33a471e82651cfd44be2be851b0fef1fdc375441b89fe172427181830b360a7c408880708352f2e5e5859c9777160c5dd50e3816a1a3487150598b9641645af43f98b961c540d38b5f10921e5c1fc512d80a644ae31c8feaa253271424089baa24f005c00c811ea24b087410d8448a18b014486251238bfa08f215bc0b3056d4486028823ca23f101488ec65504b1446e37783aaa23300f48865117810644563b9879a8d431814350511384062972888cac915aa120c57a510f807a02a4886d07d0455442e32a825ca21309741ae510780da01a41ae50f3a1e62d0a882c4871895440e036825ca203196c12c50ff80e6095a87ec47d091a2fca87dc0f113ad43e6036825695fb2bf4583848916fd2bf6247848b15f943de23e847708e22cb283ed07d019143d62468483166943b603090eca1e7120463450f18cb6096a1d4c6ef075143be09080d6a1db192c12550eb929e25dc0fd89629e8319241254ec3816a1b322d6c45717010fd632d8faa864701cc08f430b86163bcc75b83231e310c2e1858f41061e3b0a185c30b06323b721f9c3f50b5a0fca874c0b5068e0aea873c07700e615b281bc6890cb615a481b50e5807a3e1a871c34f057543862518360a1bf1ae43a24935926e24d401750dd8de20efa856c047029a42b2208c17508220efa86dc6890d39408e2e09022a07b1cd481e50d98372127c0fb47278e2a19bc393500f8b8e19a480742b985720afc059830485e31a2c31d82f10d41425e3899096a1770cdc15d4ccd8a1619d265ac66b14fd2dce3348b7284eb3334138826b04ea32d2666d0bb04e6099c66650bba17632e286bc01b01ad435686a82c505aa38ba86ace3d05963ac2869c68d20813a267448d6705aa3522744c2e105b638f267acd6f1f1234d2667ccf504e6099c6674cf59d12099467a50d183d62c0a867d0cf059e0b8471850cf9abe0b2c6a550cd8032009c0cc50cb802e008c0cc50c99dae0b2c73650c793262a3c0618bc49ab7356c76082cf1ae5356e16882e71ab538de71b82d505ba394271bce3705c63bba862c63b0479430e1a48258937f18fc11d40c1a186031c06089bea18725840628ad0a183014411c50bf830a10ba85ec3370d1a0ae285dc26d1c3142e61448238a16f009c0cf50b58e0223b2859c63b04752d5e3898b56a1630444086802ea15f014c856c0b101ad42ae05980d6a153086410b829aa14f198482d50a58c12183c36450a38bfa1b22850c5d50abd240610e821b0886240284fc5d90abd427640f865c900b15143598555100a1d0284dc6f109f1426639690978e4a42563c88740a127005c06b509181ae) (ReplayFast.packedGroup 6 0x163404c8757084a0f749188445224a12c48f98396918b46f42128b969187489403385cf0e5613140f284251186187c2c68099229e402c2d886a70a764564319801900a6058c3ab86770c9e40543a984b1023d230e0ff923300ce1cac2129207244a10d41e285e321f632d48de90090e2a11d40d488c315022b8c57685c70cba1644457884909fa13fc3cb8aeb07f6162c87e8245154d230e38a8695239a230c4628ae70b22170c37e921b0f961f0c42ac8af10aa139c398872f097a17e40b783f6a39b171c8e65225a46607fc9128179246a1c5482f844f15a948d62278abea37b402438a905f15ce2bb42e386690b0246f2918c5cf0b1a02648ac816b14e6141c06888b520fe3fd2912c1ff00ce173c39584c503ca1094912861f0b1a02648a7900b0b621a9c29d91590c660064029816b02c61d5c33b864f202a1d4c19f811ea44b113c5688ad521ee2b3a903c5cf03fe0d945cb858d013229cc0b585b101a645625cbd0090e2a2e5c1bd8a7f150a44ee2e3913aa013402456250fba44a481c57750078b8e401a2edc5c30dfa32ca033d233040607fc39589e913b606a423a8715040607fc1e285e313c61a5491889e70b861bf487b87c31966176c22d8849109627543c687971f4648bc0f683fb07ee43ec03352338e56106410181ff0e5627a46ef9231889e2772153c325054d448e02880b305de448c15d522f8962418a916c601005d48ae310822aa4530dec54251f3832606548ac8317055e47ca913c4e116192136258884ca09f170c827522583fe2bd2911c62d04554886254884ca4371c54659865d0dfa2b9a804d21b159117be2bb9008896f17bc25b521f8cde1682395c72b03fe116455b47698afa1ba2075c0eb0ed148762e3866909fe16444574b9786f62a022b2c66b0cd22e5a28ac6e90a2a15924fec44f15611cae4fe872b03fe1bf422c91511569481e2e18acb240e2ba290dd0f715851cae39581ff040611644ec472b8e5627f60ff845915751cae2e885c30dfa08140ff914b08b2257455e858d01321cac557871520ba1f2c0bc84e113f91cae2e881b1083e1c7466c872aa43302641c3915f02d51cae53b8ab90d2a15e439551bd8d2a45c2882c6692379216624691048e87138c3a1472b86f619ac395481589c619a442c48038cd62e0a3a1c5c30b311cae5aa872a8aa7204440a83cf1006154c3a152178e3a12b43a948598b8e21622c4c5030b124562905c54501ca482a548c5c31521485680c8778a42703842b648598b3220547d187f910962162908c66b0b41203e2bd880ea41f11f45e9520d86e2289a905c57b0ac148263348cd4a40f1c5489d4401880216f2902c5cd0a06161c29d5203845a10c218bc4df062d155e39e85d90aad478637f91e09ff31ffc16c8ff8a403160c1b89178a3ff4564029853aa0a3161c28185cd20a245ca25bc71d096e1d4a8fec6690dd547ee270804d161a19848b940c58b0603122d2c5a5103947e640e878ea3ef1a542a29026a3eb03847ce46758c5e19d28f9c3dd089147c638d8752a3df15e407891749f871b8c3b7883f0b523f0a8f6c5a116a61b8a8f5c545100e1f842d288568e0f180c30a8706a3d33c540988ddaa3cf16f48cb871f235b17ec8d651e58c12184c38f9160a3c718043048674a3c31bf462451398c12137c3079138a3bf180c30586769ffb170c7fe45538bb2154a8eec5e303aa1ccc2a451db85da1a8a8ecc0690229400e02c9002a3af1a2c15f51d58cde41d63898735090e2192809c701030e41d480943958bfa0e528e9c3e523a3015411f51cf8cd645c229bc5370cfd3ea61a58fa8a39b16048b845358e262ecc3358534a38319a48e051cb84ae096403a80dea3933c5416a8e70a38f3cec0f58dd4a38b085c10d82fca3870404128835ca3830dc441851bf8cd61baa8dec66b17312dce3358b72a37705cc1ee83bea373170c3d851b78c5e46b47fb51b59316080450651b38c7608fa8d8c68b0d3946be3178675235b181434e51ab8e763dd2894d129090e12344da51a980d2027a8cdc72d233512863aa80138942004a8d3c2fb0d452dfe38a871316fd46962fe860d0e09448631f82f52241468e31e91a180a63faa8cfd1970c99467633f8f74a04f1ccc3879026a33720145e9519985f21a8a8cbc5ff0c1a1a726e7cdcf03d63cd2387c5e30e1d1f0e3e18724a32b0abc22351938c7e08fa836c71320d940d681a835a8c9b18dc38245f987ee0fec1d5864d0bf146460b783aaa31f04242b7518d85520d6a8c5c66f09c62c323c3c49b0ea11406354909880cf16442ce85990f0a05bc27480670c9a06343c38500a3130bfc06c51878dfa1bfc6144b57890e2d5a8c2c49b0e9d031634d80c50aa9455631c90788a930b647d185c30dfa16642a49154a30718fc383518188860ffc1ad517fa1b61d4a2a4c5490e79420616c87ff0d3642028bec6610a8145ee330853ca1ef1bf48a8446f88ea11bc6264471a1ee11c459c51798d6e45d428a86e6a2ef160c35b91750a2a2eea8bac6b70ac545ce2e6858705bd45c65aa8728a2df20ec41e83cf0ffe40443a15045a07617342c385030a7215040269044a2db171c2718701152145ae39087c38f861cf28b4ce3f05963aca8b3ced9059639c28b2c7150e26315a8b1c6ff0dfa30e278fcda5059636d275ecebd1d8210ec78f4ebd8872)) (q (ReplayFast.packedGroup 6 0x8fa837c635047d3c268378f110daa3c22837c6d90dae3d9281ac1d5035212040f643eb87d64742804c05f0066048c0414d41a0123502813c0a521c6111a197c245065d078e01d81e30191404e1f39192a02309c4872424b80c60c4c125500985aa0b8c1708d689a83402416e82e71a81402671f82db1a950fee38b83faa00b06b40f85001813a45ca7eac7150fb108be1da83ff005e08bc14d4bab820e15b42dc81f0974f06b40fb4ba38036005c1df860704b92e864c6820715112c265d08bad17562c2454487a5023a060c7cd8a0e97432eac5d486fd22a22e9c30f87551512047432f8209141d2c2637e85c300ce113c5848ba304fa2e8465987910799197e08e806716122ea434a8bab0dfa197c42582d9089e1cf45d1872d0fbe2eb232fc6fd0b8632cc9088ba1083e197a7cdcbab0dfa170c20e8ba11f362c2447a85f317453e6e246919b0d2a2ea279bd0bf085911c62bc917488df11bc23847278b8e1c9a702c5c120dd36fe2e8914e978315dc5e043a782ea0e9a20dc579083534961f190049a0b3cdc79a86cf1e6530ce2588752979f0c048d982fc8273349409c8dbe97971cb43a246578cae1c7a42fc4e310bd2e5e2da841295c719a437148c58e0232ca3f4c7890fd1230e1b88bba8e431bf439048938e0220347d1884b0b41223e6828e5d04ca3a52432c5c30b221c5433587ef115e212c27e8fa3200120c61b5883090c73e6c0f6484d8ca219da40ac7350f19204e33086e28fdf19ac5af47b18356064c0e747a38d662b722ebc5810e161acc2a284ff10163fec2eb881a8f1f2b242718ac48f1b1c4c432476f80aa08e23a4c05b04550d66154835888df11f423746bf875a48822a3c26921d9145e1c78168837b2af40c38af482eb087410d844280cb205403385e300ca292c63d85910dfa170c0ba8c710cd206f462881a90e2a1c84424878d079e1e143cf84fd09fe31f463c858b21fa3034244856d15b603840e881ec837b1bf420f8b8f15b6106461a880d0f46487a0bac6fd0a8e2b6c628841f08322e3c3a48c3480cb019c0328175037a1bf435f91510a2d1afe37e85cf0b1a02642a38ac10d2a1dbc2d8917d0d7d1dbe4848179227e1ccc62588c308ca47cc08e46bf8b62489c29d4547813216342e185910b9e178c0d487151189145e0de817500ce2b642a38c4e837b05d4032806715be315428b8c75037a1afc2128b928d7f160433486950e2a06a480391cd1092214422b836506e60dac3cb83cf0fca319c08e8c110f3e1b8c1548c830d522134258839f2069145e0338adf037a0194212861f0eae019404c858d00ce05d462a8adf0b9e2e4c33585170b3e1dbc63f901522e6481435f86330ced1dbe04c8695124a249c2bc85450ede1adc608878f032a064c8ac85072432119408e478f8132073c8a785b1035614ec2a09159243246dc029811d018e35fa28bc66b0d2a1c545af884908ae1e5c63387d9182223dc9178c7f023a15e41b9917082eb05d487b851682eb01942e7841f00ce145c3c787570c3e17a456c8c77171a15d434a87130cd605d23c7c5c30dfa173c20f81b10e3a1e3c2c680990832073c66c81790f623e8c42585a10cc214f402b819f02e61fbc22b88130cd62e02409c71d095a1d4c2098cf308951fbe3358a7c8f1f1bf456c8b8d083230cc3a4c80d0f46484228bc06500ce2b7c20c81bd88c630e2081c4ff0aee145a032c81500ce178c449888f13be293c37e85c30d2a4544524861f0b9a16343ab88630f1e28e40d4871500ca28fc0818a4d0af205d4330866b1faa026c50341758b861bf4390916b10961ffc7d1901103c61ec2081c58d0b9a07942818f9d0ad6040c3a5874919b206f40ba84448f1f019c40a8a4f0dfa4544524861f0eae1a542c88891112a1e3c5268545204e377c51f478f8e3a16342e6850301fa33640dd809123f614ea2a3c7151025019638a81a90dfa454434a85c30b2207442f1873323ba12048138bcb22d61e3c3f781ed0a8e15140be81890cc601943b548c59faa19843908a91109213843c284fd0a7501ce1af807304b91f660d484890fb1230e2318c2490c7118c51848178afa13fc078878b8d6e14520e1c1c30f16146a40ac1fb00ce2b7c37e8adb102a187c3ab8817037e1bf456d88150b1a17342e58863156612440cd81872026381453e857901362b742c491fb2409218e56686fd15b620542c685cd0dfa06fc6ef8ac1179e026c21848178dfa2b6c40a85cd0d2a16442e5873323ba409c39e884b0a8a218c85d872515ba205c53e871119b2026c85348758e5a1c4c8b54815902a160456c4873845a0e3c1824815902a2b6242ac5cb0e2a22ba395c22d05520bfa11bcbd3046e46e223ac7570c3d019e0ff820500ce11d48a5896a88eb019c907886b0bea207c4348fa3040607fc395847510aa05e40ca81932372116c54c8419159206a44398425150921ce5649007105a2b9c555838724612156907886b103e1c4c2128419209e173c907886b0bea207c23e87131592234c46b8a8503520fdc416845b200e0e7c5558a9915ce16348a7915b243111d68a589e680cf07fc102872b2466019c461895f035211d42f1895f0e2a21cc43a83c512ce1a544b584250b22170c37e905f12ae32cc3e587c3089e19ac42a48c380ce173c91981ff0e56131491288c302f206540c988c50c3e) (ReplayFast.packedGroup 6 0x1c4c50f80db128a030c2c186831afe161c50e4a1f8e261cb434a8b7d143e28743d281dd0d050d6635186bd0b960d642c68b7d0a86438432f86cb15162f945df81830e2a4172545c695210a1ad45f185791ecd0d66103899f08c6263c8428358942b1f0c4f68a1b0d7a2f8450a8fe91fbe2f7435486b50b0e2d6c32f4a1590d23e8c3d68bde8f872a544f689d50d2a1af454d872d0b961c4c54c86fd0f8527b64f68a5d152a275450a89590c3e1d5454c8a9b0dfa1e9434a872d1fae466c5458a8d090e06845474a15840227524f6d08713da41c450d861f0eaa287c51087a50dfa1a540c584572336284450a848d0342284a843c20703f625c4843861f0eaa2c5a843d0851629416e50c8a9320b62a4c8438b0f0d7a2df45ed8bd71fd221a47d187ad17b1416e10389969517416c54551158b161fb2886c1a71059442e0588f849783138c5e0503180ae13d2545d031151543b60e581c50b79437e87f81f4a16b1c5485a50d9840e1252161c08103060b0a867c1fd092942d60c590b4a0b7060482d508783f62a4a838c1fd1289416e0c18bb4a0af08344ac50338d722eb2818c18703022a627f2c33d21e1063e2cb862502de1a6c0c740f7808603da7dfc293039210ca7cdc04b22613e3e22e8aee9c97207c9084e4987060bf2684cd090a223d226ffc587202937f631684ed2062049a5d6cbad1c0937a608284b49bc71d6c2de4dbf8e6a1d1213bc24504ed168e2fa85a29a631bf43898f8e9a5b12bc0b64bad9022201c2f74bab81c207d25d4c02101ad0ea61e583a8901f030c4074ba1835a2eaa584c5b70a752a262b486ca941f18fc6928442909b18d442643eb8c7e0faa4e7ca7b150e29d4247848b14b609f453c49cd8966111a311c1370ecd17c63118fef1f7e17c40ce49c99392387c136888e9393087c139888e9387096488091f08e4715fc391478b81ce1e2a4dccd6d026e33ba02dc05b031926c60958125193d269e09b8ce88c4f06bc42342e581520494172862722191a862fd86a0931b1bf424a443f995a04dc69143f18dfa1bfc594431b887e0c6c1f88bf09313149c050465f8cbe283c5848ba08cbf2c244c68ba90d462a2406d865f0d2a030c6c88f9b0eaa2eb24bcc10721b125ae8d58f7a89d7011481984ea8c8f0a2c3234951a32a00ba437c2852215215e359857f0e5a2eec41d8741900e0f3c42b86458b521d0224ac3591362118c4b54359938634c44e483590936273c4378951092a26e40d3849912f2125c4d385eb10d617d44168de286b334c44e48185139a10541ac8de912f10d664c489b9134e09141ac89c31a6227240f986450b6a273c2458dbe939b34c44e483591386135c6f4897903ea0cd4223499d8d521e1a437cd31084627221acc96b1a5a26e469889c91386273447a89790eaa273c3cf886f044621ac2fa848d03521c540e881ed01c211944ce8dfd13121f641fd89a70486125c1c28358939b25446ff89cc9bc706144c449cd9a6227243aa89cf0e5a34b44dc85cb0e2a1ca43c68849091a122c1e78979134e3fa461389cc9a5b378c4a889c31a5a09f44bc4dff9bfa19ac4c44dfd9a6206144e44de99a6227244b581fb084625424e1c9c308ae25aa6f1cd31083a27226dfd1cb1d2134fe3968fe49a6311744b54d2f80ee096a0fcc1f90ea534b60fd896a988b0eb42254815890a2052412c52b09e51fb62e785e88a4b149433f40758b6a102c03a47eb8c6646823c4c2e310491d9605687598d0a0a9203ac00704ba01d42de42cd859a2092277c1fd15b10de60108019014106460ef819103c234b20c8c1e11a62098c69740bf817e0f4c1ea83c71bf902fe05f83c907ae392205fcde3079637a205ec0210032027a05dd0cf05ce0b4469f401587b2165c107862909b202f411580bb002a1d943f6878906f2031c0c840bb817602fc2778190817b165c26c87930f321e6c3ac87890fd6064405e8378985700e488a808281eb02bc1db80f50f021eca614d0af215a14ea613c4a3210d1d7e3af90de983f1a541b79178975705540f845a7822612d20edc6950a8a1acc39685e109fe1c2c7fd88090b4e1ffc40e81db0aa92df62c58baa8fd306bc07f81f08e8f15e43a3418f831e13be3f484ee831b05bc0c64b7596ea37ac1e48e4a96eb0f4c1e38dfe90cb00a400f80d88ebb1b5c36e8f7e8c1700648a544818c3e120421391370846182c1c884d1013216340b5844501a61d7460f4481884e44dc3058391227e034c5ba8c1f02f22df430f8427226e107421184d110ba219404c85d10b1216343aa816901c2120461487a518551206876905f165230bc6248c4509022c9e2bc915290cb02642e88b27184e31042c685e3035221925bec60b084e44dc89f8c1f02f22df430f4c1f813217446df81cf0356457a5bec41d0eaa415c83887130e2a408422b8c4c96eb174404c8423083a109c2c685e902d245643aa84d101c216c40b6817916fa2ddc3d28b7496fb2df48ad8b8896fb416c8ad8c1f16f9456e5bf9070a29f46dc1825035a06a15148fc514b816a2f3a82dcb7f160a41c457d460b81321744301860b003a00ac2138feb0846416c0cf81cea0b7026433b905aa22b4454093513f81320e442c6816aa24b405c11f86350a7d43f633591eca1f701b412f50ed8e261c5461550e586d639ea85fc861103e413a853c217245a))) (q (q (ReplayFast.packedGroup 6 0xb40cc8f37004a182412f91e30842237447588a7116e22b41228e9e91bb478c21088eb03be381a445c8e111ce131440684dd003e183c309802d0c12180438286c50eae066446f888b0d66226e7c188dd1eb9222e445889a91cf21e42df85bb0c1e1824259875303ea1b2491790268b7f21e433e887923ca16fc473861d03e6249c49484691a61239e43c91e50b7e23840f98469098a237c00f802d00520094698889b04123fd2470c879035a239c48385cf11c1241e43c87df11cf21e446788e7127a244a473c1ad0b9e458430986090d7a107438f48e58e2a069c3c248e184fa479246fc929120e236246ec5971c25236e05288a38b7619f243cc87911ba1174451487991ca228c46788db101a007c30786130052180447088e71072237c49a887901ae030c34e893b0e0a1bf46c748e78d52266c35988e693371d543c3493d88ba22ea077c83b21e903ae07780ea92771a54470451b8cda146a46bc7351fc1233e40688cf1276177c46b81d3127a24fc5108936927b1af408b88e49277233c2c8880d0e661bf422b893d0d7a24ec8fb88a2927b1bf42e1880d11b21acc84b493b8d7a045c47048eb8cd219ac47549239d6a0b5471949159d5e0b54716490b851e474a467c44f119d21560d38854920f08244504895912a220a471c6fd124d225644a82071181233e22b88c0817744cc05d48998d6620e2445c20911ad20364cd8923101a226410488ce901b233c47188cf142a242c49d899f127a266c491827d122a222c4348fa3101a10644834a158b9e06b44cf83ef23c9267e4cd8923133e06b433e844f1229267e46788e39336248c0ff88e29337233c4cf889913362854485827d03f6238a50ac99f143a22624cfc42308c6241a4cdc99b120e2854467899f1216287638a87cf127528562118898933f266c20a89069337114c48a432b99021adc609431986320cac6e3499986763eaa41cc4ff09c620e228bc09b0a2d265e31f8d2493230ba47cd44a7851a404a228c4510e66127c25184a713222ff46108c1d0e2a1bf434a8993a17e1cf24c8c451094611a44c884570dfa466c34a8aa69323115c555497f8b8219a4390445189a2126424f84a317e2129c604871708a2268c2348c0712fe17a455085750e5a2f4460188690d2a030c3ff86830ab230142718587180125fe2e78a25040e2a823a2c74512fd25c60589093210515865528aa709c62aaa081c4ff09c615140818b5d0ac11d164ff820714e911465be84510932127c25184a708d226445f88bfd17f21cd435989710e89264622884a3094e11a44c987150f9e308438a87cf0b9611a4396878d0cd226424c9caad0b9634c4555497190d621b440f870909a2187c4c9897117ee482460a499397f2482460b49718b961c2c5fa87ef030a2d9a228c4a308a21264512845713ad11462118499094611445f48463154111464b8849f0946129c234845117fa2f9c54f818b046d11464b884a3094e11a42e184511a622fba228c4a3094e114455689710b862da43c888c49323134430f8c1892e3128c2118bed08c62aaa4acc2110c961db21dec3bd047d0fee2fa83fa928b07840ef8d348e8307846ba465f8d661d022b3c4ff0afa1acc84f8fdc8a93159c3654475897604145d34359928a0d644c98549023a11d4105820514ba1f7c13e8d2d15362a3432f836d152a213c35a886d0fca2eea23ac549023a11d40ff806512b111d62a489710fbe05b4802827d08d2038423a8999133e264438b87471336161c3ab87ec88eb1f7c23a4971823a117452e454991ea15244cb8a1912e1265e47a854916221a54090858314ba036c50a89970eaa2c4c4f68b168a93178c50c8a1d12b226640e88a1f0eaa267c3968a211336161c24a90150a921aa44348fde94431cb438985790a8a3fa435985a51ff5287e50c8a1d13321a544ac80db0d4607846c84a1d9432036c35181fd152a160c34a8997152e27b454d875508462a642489144932f1a8c2c385030fda35fc09e856d202a3c0c87184d3088d264e4a283591326265a4f6c72d143d264e35189ed1326287454a8a8f1536160c34a8733143e2a5c2c38503153215b480a90e30dfa466c21c8eca943f1a542c185450d66215c3a0813d0ffa155250ec9ed1326286406d86a308ae2f245e290c30d2a1cb42c1841d1afe2ee42c387170d062f1a4c9c9931433163430f84d514e527b63aa86bd0c3e1fb406d8587094227b44c9c99308ae25624f6ca1513da2a3a50ac6a303fa407a4f6ca9514ba2a6454b8a8d0e66178c07281d50b2240d24cbc11d13da117408e494586b22a4c4a2811d142a2f6c5ea820b1432265a2d2c5a510d128663898065161e05b48028b7d08d203843a38bd6942b0d645498945023a019c58787df142925161ac8a93128a2c3c47a8a1588ae2f0a4a2c359128a2f6c3aa8bd90dfa2f5435186951f02108c248494586b22f5434a8bd90dfa466c20e848d17790d664a28a1906b204741048a9293ab044c7ca494586b204744a2845d13a925161ac811d04120474889811d0d462a5434a89450bca08344ac8a9916fa285454b8f8b0af22a3437e87151ffa10c40e0809b1a0d285654d8695023a2df454b85790d663d9c3658f9913db113c54749458c3e415a1acc35920b51f0e7ef886d0e122eac2b143598f86285435189ed0d7a1a541ac8a210e5a) (ReplayFast.packedGroup 6 0x2ff424a435797e231ec5fa8a550b9e178c1ab8c8d0eaa17a430f84a10aea162c6428c59191606a4600880b107e17545ef869708aa2b8c4ce8c6a8bab321427f87150cd2171c1c888af0baa325c648855f235e1b4c64d4c01990a1c5484e435795da2fc463d8bf514aa0d5c20e8c5886af1cb41ab886b103e11945ef8481190a401c2138b9a97fb07f45764bf9840e2bb25fbcc7b04122bb25fac1fb15d92f965f28c7a97e307fc5764be7820a07c25f2c45d15d9082e24a820b15d92f8e10381fb092a2df45a74be19eca46bc7b54bdd97ba0b8c1738d4897bb36141708e6697b71cb438b81a9091a0d5c434886b05b217d47e0873c8a371724040851a8b4b235c2a285a522912f6626a816a97af1adc8a04b0f8b9e2c3a5e4c9fd17912f561df80be97a3014483749298dfe24a250ec21d042e02fa0c0c181143a277a5e4cc2d08ae2aca5e1c169008e059a137cf1d1cea09bc68e4915922a0b2c5e14bc784ba2f1600b802101b92f0e48a82c51c752ef626f856b022d2ed65da8bbd058a0b747184bbd9c7e0b447144bb585aa0b8c8b44bab876211125b6c0b316d90af605982bc971313848bd4b79891e2a7248bc917058a0b7416d8d5e9623009c5884b6d808e03725b3ce29063e38625b1c26f1e212d8600e802b033d2d760118017033d2d6e08781f48ab316042718558962f2c5c5f4848317cd2c5e242848b18452c4600d80dc95fb006485b41978092065a57dc545209904b61b28147025a04e2504c5fb1f9927ae31a86768d831b0438d8c329317243c16389838d96243c8284943892a1e944c5487b804e435a3a0c6071f950e364c08a7703fa2bea086c4d50e820434267838507220e344a18f370942260c4f58b7708a621ec13e8b8a93d7121424789eb160a09f45c449eb8dfa170c4cfc6b52131260e4ff8b6116da2dac4b7c1870f49250e20e87ed02da1d143a787510e361c64588887d888e11147d383bf1f12161c011801b0142402a3a0c38d0722133c3a0841d04921dea43dd1b5160d1d0626a84cf021a0e342488b11088e3d1417482eb1ca61d041ea8a76821b0e441c68423021a1dee3bd896f13d51dee3bd896f12851dee1008b168e8b2bf44cf8b62821b2d6c1c68391070a13542678423082a2dfc08689ff1406283435a848b109e3d0c43586cb103e1974504850313a607d42e6858718521d02086c415071a2d6c1c8838509aa133c21185cb0e8a04341038a79150e122c6988a84821b414c43d887d1316255c4c186b509161d047a186cb03be07d408681110ef638025adc6bd071a0e442118b5b12df25bc10081fb12ad25be4b7820714b52d6e4a186bd13d62c5e0fe89d29627262c1038a8696232c4453b845716dd2c462298b7914f61c5437f8b8903163ff2587c1ad039d2be67f188190dc52a6e33485850dd12a5e259844487c70f8c8c94a93816a0462547c62104e63e1a151c687063e0a8a203c4070b792a360fd8a9c851718d414586769517162c8c74a73868e0582505c1851415086610c821b06b506060c58181149d2976875820703fa27da50fc7951fa928760c38ade942b006c05049fd88ba27f23bec695152900ee01d81eb03ba1df24cfcb6d091a2be2412c6331049210e296884293371c543e5493f8a1619fa125c26b049524f63a586ca927709ac90a824a926f0c4c7e445478c5608aa134c547062a09a47e4424b8c92092a498c04d2255151e18a854692531bf45da49198d121b2248bc91705ce0b446ac49179ad20b3c75949139f1e31f2487c5fb0bfa1b1a16fceab1ef609b468e409d8ba2027416f45218d8e00c429045ed8bda0a9245ac50b205d09fe13f88b4921b45746b148fd8dfa1d0a441c45102d9220644088fd06e2220a440c36f06fe220203ac5bb00e903d619280f4802b010400a42e5807a0b92305c0b10c151c862e1872090bf160442f48c586e2231245bc045116d1f0e16287c2920f01146fe42d785ae404247fc151215d1e261e9878881ef18a407b48eb850a447a473d139022d23864988116894f012c25348df85f643122fcc3471f56181487445ab8b5617e22ebc5e10bad070e2e481c290bf170c42f48dd8bbe47aa46cc4a92301233e2bc9178918b039c8bb47f58af21fd23e5c5c30f95230607392009177170c462485988fa216245bc62d1f6e049a45ac06d1fc9130e7ba8e7304e6346a25fc05507ca08e21fac4bf08a2130a1aac35507e922b645688b51c7609ac72e48b584ce098c78048ad9d2a39f41388e1e914f02d40fa4897847608e42fe8019057922362e88093039d1df609280a900c60324079877d0ee9222e1a78ec290f30154829816d032d21c637e8b408f870c3c343843b05411cae23d8d3e8b7f0e0c39541f989761b0c08981f8822f16fc3e1811703fe07f40328882901b125c1c584d68f87045c46080670b7d18267c08f5b0b2e384208bc1170b7f16fc467887911c2182448c88bb111a421448b46099176223435e8209122516fe43c827d101a21e447085bf0c121af424c888b114221c43e188969117007c0168029004a222c48788b5210a2432445c5cb003e00b40148025111623647fa86b3112b1bf484c488b8e2a1f3c49f8937092a1f0e359857b0f8518262df888b11c222522dfc88b101a21e447085bf0b7624d47cc90a5014a23fc304891f2282246a304cf99003e)) (q (ReplayFast.packedGroup 6 0x8265be861f18fe31d45eb820a83ff031c28a81ff0412113c5224515949e115c28a8c6683ff09f40ff4515a1b201942ea41a5834a2d020ffc20903fe27e20eac4ff0f1506960fd8a4e818f07540d2820b0d2a031c28a8a6f11ea1af457a911123361bfc4574515834a082c34a80c70a2a10742118ac91576124437f8bdb15ea126c3aa844709ae476c7c04515834a031c56a842308a62aea272c0990b11079e1228e8e834b07540f38185018e108c2728495034a23d410585170a2a165228bc20b030a031c21184e5092a030c28b84d5070a2d5a28bc1a5092e082c06388f509ca1a54831851689cb031c0d280eb0cfe124447a820b0d2a317c88285c909ca118c5948c3d17da31242c08bfb1061172647a84970b92418c35145c99ee63ce48f083f1091a461a28ac5830d2a317c33581fd169e145457c459583fa2c122c9d0ab05fd145e105849501861a8c06d81fd1ad20ddc58a44e58d2a2e745b58b990d6a160457c41e783aa031c2118755034a061424d80c70e9e1e1c38c871b0fda079c43e84d7066e111a0f3c0c70fda06942c5880d17c9075620e80c6838745bc5dd41a5818e115c231880a83430dac78840eb89022862063c0c701d61af457a820b034a2d6413e80e115921c5c0d08aab0d6a213c245886d0e8e1f945788b7d0385069606380eb0d7a2bd41058ad503422aac35a903d10d621b42fa87090fca11542298a99157606940e1c8c30929069606380eb0d7a2bd44f3820b16fa10545788ac908e21c2c88680e115ce2a142c685168343031c07586bd15ea082c0d0849513da309c57841a1a1c203ae0638a6f133a031c0758ad514de279c0d0838b07262aac5428bf115ea1cb424785cb0a690686063820b0d2a279c52a8af5034a2b9c2c681c31556123c2f5919b10d621b437f881f0e122aec8f781a115e22b2480a8cd50cc2260a0e1c0c7034a2b9c2c68a5515ea082c34a85e3092e23dc8328af10d4615e451081e71e6906960638a5515ea082c34a89e7034a16040e18aab0d6a17ac43687e515c5070e10580c70b02279c2e48a5515ea1a5433487130bae2be457886a9151503ae0638a6f133a031c53781d50416178c075861f0eaa2bd42438a2110c647d457840eb8416031c573858113ce172434a80eb15e2162c3348a8917c103ae27f820b0a8a160406389e70b921a540ea8733034a23544688185150a020428d866d0fe6070c14088070e1e237402184e51f8e164c2ca86ab0d5e03aa0ebc0171751031e1058995092a030c0eb80c704fa1af42c18a0b14b228ec34a872d0e2e1a0c52b8c2714520dc435a848b22de1b9a505d0d9132b075c0638b5901c209f435e820b16fa43844ca8a591476295c5a48a28932b075c0638a0b0d7a43845be899511c212640f985b90b6a2d64070827d041617940ba885d145a28cc048853b00a62f62519ca3318ba321c34a87170b022e82519c5790ac528b64ca8bdf191e1a5404885cb0a8a15e47e186610d4d158e2b1870910da3f7a505c49903e616d45ac85e902ae419a4cac9951459031e0eb80c713f2433c4fc8a5314522c8452c85eb10d617d42318a33082a28ec7ea8a0a9643082c34a875514aa187c1c88393218e1a8c8ce4a538716295452c849720c627e40e885e304161a8c5908a5311ee2cda590c6950b02076c52b858b0212373a52ac75517350e862c385e8818f43640eb8be317e2082c0fd8b4f0d2a1cb452a85cb0e26068459880c71642122c3c6866b0741031e5a2849711ee418c5a68359018e1a0a5f8c75517e12f8e1058bf50eaa07ec5a787130cd2076c34a858115f22d343548a8b0a292f7e5f18bde97eb142c0eb820b17e207ec5a7869503b616045a6858b0cd22f820edc57903b52fc624d91850f0e16cc38d85e90b162e6c1c58be59f4e111a5cdc49b09ad075e0eb8b9a966f288452b41d7966e2f9486c872d0bc2082c5be845718da1c4c34a8a2103ae1a0a5f2c6bd08ae31ba5efcc8f18422f5c6444ba18cd22be259bcb371737115c5224b3783f6115c59b4b5784161a8c06d901c9693122c5934a5594aa2ca24cec99d09292a263aa907515e91e2e1b8878a90c7279c5378a89034a07544314aed8b0a4702544cb5715e929562318a6e933b08040fe89e68947128c26b48af88462aea405c423185d175613e8b408a2b1ad4590449f8ae6045a1d0c18516090d5e15489cc8417082c1ab875517c90d5e1d08c7b15da118c6208357082a31621abcc8d093e29541ab8b490a2a120c2458c6b1836150e7cc90d88a2b127c52a83a118f632342318c410b961cb43c6866b1015127e1d08c7b06ae14545a443a1841613143ab420b841629545fb820b14aa0d5c5a486bd191a0e842f485b50b9a1874642854318d619a482c8c5887430d5c5a4820b14aa0e8460d845103ea04142ea43a186ae2d2435e8c8d041629544ce8b5903ea31ac24f903d18b221ac1d085f5115d26761ab8b490d7a323435a830715122674635827d093231642458f42933b0d5c5a486bd191a1ad41838a890416295481e848510d63d0c2fa849f18b20e84457d10d1882202e2108b9a84170d5c5a48aed0416145647a845718d5082e1ab8b49035a07c407087ed0aea173c63d820b16fa187c5d0810502ae322c64281cf183613fc35b903106de145477f851119e1082e1058c7a8bab2fe424a435786ae) (q (ReplayFast.packedGroup 6 0x30860a88f08983f1b3c7824c1d88c6115c4d64c1b931a124416f4c1983be078469d4a3588c628d260bc45d08ae28fa2d6c45d0b59305622e8c0988ae3182603c45d08ae312a5efd20307d9197e259865e952709142458e7a94df135474847d386e21f4a32fc8db17be2732204c5790cbd0f460f28408831f0f440c7418d8aee0632019c033152516ae0638a6e89b7136c2d5480b89a2202a2b1c0e70ac500ee193803a821f044c08b810e8f23122c3c847d386fa27fa197c7d3065d2d0e538845d168530162458a36980737a44bc8aa8980337d477c85971e29068e38a81a297fb081c5184bfb83fa271a5edc6fd04152f0638a81a917b5216655b90f715691d2610689e4831b138c42c40419c223cb47398f5b008206343168748901f43dc41847e1906243dc56c46b989c617040618bc1101e04ac35c87fc83a71ccc0e987e0979b081c5244555979a155252ec45d14b92fe62e08bc097ef099c66d418188ba060c0c0485989fe20da237c46f10b1226659e8b4316762cfc44c8b4097eb107c4db491d83fa261a465c45d1195232648e845d119129be5a0845d14dd2fc622e8a64937b26f422e896097db2cec22e8a6897cb271c22e896496a325b41008a7093630194580443f8cda2d4428d4131826226c421f4131828604c409e8c9c943317f4844432b94320caa191c0b5068e0c8a5f1c06516792f5651f84831471216642c90f318ad216642c8bd497c315fc56e4bdfa1c607d25edc5df24392f661038a3e96b7414c5ad4bd5a1722cba5e8c0e110f92ea638a8cdc948b11741bd837f12ad290652090f71489102622e84c500ca08c2203c409080d2e8641f86ea8acf2a942b38aa8966f117459b4141826a050464e413b8276348a5cec48f20d911f623e8a5e973706944184b9983fa2c0242ac8551b412dae2888f4a90ab048c6a340cf806e09cc289911710a903361768331019e0332576c01b009e2f523c3c40b15d9196e32d83490f0d0eee00d83ba96af196c1a480308f0f1e1c018425b84fa0afa067c5fb0bfa033c12d4b4f81660bbc7ec4847934a11744ad406b80d6211a5a6c04b23251966365803121c619625a5c23b047217f48344181830228c23c3c65b1272096c01087ab0d991d8e59087870ec61d4232cc6590ad92d26095813300092d1e12c82570bf6005c11e4b098b662c225a2c64f00612cde0338954966318d416340cf80420aea065d1250ba210ba001c0cb0006033a27bc50b09ed2ca60908114964f0ba419b839896430cdc3468b1585d64102582c5330cfd2be601b907d10a92bb620685bc8be318ec17b8f9a824f17c43c98126952702a409180c88ad315a480647a39526279a236c7a315c10e76160839c88d72bb42368aa108d62a7a576cacd154611fc560446d88da11cc55f4ae395c62a8c1bf895a95c70dc41b7896295bf160c2c08964874317341d04a8f951e1acc35a8aa895772bbc574857715e52a4e43189e881cb038c0728aa8951f2ab435b8af295132bbc2718ae894b326545a74a578d2a2cf2118c23114ce255410689d0846308c44b182031281294e4b686b512b528ee4eb86b513d11df634b877c9453278c535820112cd0c6e76c8f2b1e7e0c6c752486980ca27da2afc5450d6615e42af481d88ba28a459746458dfa319a2afc5e1103a202443486450abd28ce22e897701862cf20ffc1d303fd28b665780c6945307f44db4a218b9619ac40a41ff8af207fa50cc6b50d66303a416c86b0bea20b2505c5870a063e746148d8293930aa4549432f86d60cba4cec6fd018d26565a590f7168d1d7e3af8470924b030c5c748e78e2a069c23983f68f231c4c82587910fdd23960ca888c91bb045c08388e6875f064c1d78fae831f010c0c748d1848a0fca461c179161d159e2be86690acd1c660c98718915f15f48fe41d58afe19a40ea45678d661ba441d8807079e159a43ec579183d21e622c89fc90c7170c6984855806e2a3a16bc62105ad20c60638ade901b0d0c0ab87a68b5716a42d5422fa15208ba405c3e510f11fce2e588e48c4701ec4e444df8066188a24fc4df093d01ce1548072889700bc157844a8ed31adc3b4478b98462fa41228b6e820717042bb810281f7045c07d4719835a13ec5be81170f4200bc0ca8b0e81bf16f406f8d2e8e1f08b41548e488e1312bc83146b989fe15dc4038fb480e701cc8c6429f89fe15dc14f46ab8576006411e468389760d7a2ebc04706f2035a2eac2ff17a20c022cac6070b2917261228e868b4b11cc19645958c1a1b2228dc57d0a35162634a86e48ac71ae42bd85628a871c5c3a341a588ba069228bc0ff00f1082625981f4834b06940638209168206b428b8c830eae1fb40b681f1041611a40708b2718fe2df40898587092a30445768c748a2f0694063820916821f7c28b4515897605b2104c0c700ca433a0ffc7350bc216920d2c45d018e293c0ff8c55034a320c3ab81fb1682145460886b5109e082443684950fca0dc45dd820a8a2b031c62a90d903f62d0428a8f9918cd145682c86690c3e31d20d2c0c703fe31545278589034a150c60890d90966172c493892516fa082433e88db10ba31fc2da85b90d52145410585e518ea1a542a28579012245f47e141a5818e06922c4c0c70a2f115c63345158bbe1c54334857d0cba13fc4248855100e42821b0c4bb06c1) (ReplayFast.packedGroup 6 0x804538804194c617d452f403b830a00ec234849b018e0104211811b0196081c063846903fa052643189fa82371e8c05e81150402218c538411592be256c2fa896c81ab05248db80190a2d032e18c886312a5010601d84d1099e126c0c2842f0922173c3f6804101aa032c0e28afd16ba3e148e98115026217ec2ff863b0c6a263438f85bd0a923ee2065c1850076126c21785cf09a21fb402080d52396031c2678469039e06bc08a842f0b621fb408d80bd0196163c2b9890f047e01440988980823710bc2d887ed0236032c33f858f0ae6243c11f80510262306a065c42f0b62032c028813108c6312208dc42f0fda046c2c781e70ae604c44878051047d046e1d080cb0d9601440988a5312b60dac78d40d5885e071c025823f0bf617fc38f8627131216f2020c1850076134406384cf09360102037c8631579010621785cf239601040bc81c915fa2d747c28149022a04c44158942808310bc2e791cb0fda06fc24882c100de073c02080d501cb118c4fc40d5892209bc4c681fd07e101062348041017b218c5434041892220ac06a91b7104a104405f826f0e760102037c42f038e01bc2eb8a1503d221640c8838c80df024c29391e70a2d00ee03780e5017a06ac01d40bd87b60ba4221403b817a039426a810d030a00ec12c8a09223a44048d684c30e763ee201dc0bd01ca1354063810d00de108c0c2803b088e0bac60c403b945200ec34a84c3233e1bf416f403b8582340433f83a10236111c175803a83cf259487b8966817b039426a80c700de108c0c282c1017a43e48ec8867088a2eac7c6803b8dfa00ea072c06f01ca06ae1ee844482933e148a740e580de108c0c2877b01ca135c3aa806f084606140a490ff018e06ac1ed844305de04c40f38319190a2d420d5c25904ae282487f83ed073e06ac13a8378835743fc12b8243035609d60eb81308357250463f895e8293061403784d701ca1d5421180c703560f9c1ed900308860bbc0a483790262046c90281fd132a2c0c29b41498eaa108c0a4813106fa19ac08d890d240a19fc4d341ab84ea20ac8db867f0a2e0c14029920503560de40fe85250a6f1c4c2e1872910920f3c1038c5e8a4b27ec4598b3286f3079c18cc18303f61e944bd41e792a6252c4168946835709d45a881490b860df439187dd1552123c53640e5830a01bc21184d70eaa1dec06380e507b611120a4c9bb16a1039605e886721f20c140c8868f13262d42037c185058210bc2e785bb232a01bc26a810d0fda031c222844723960bac8ed82e901ca07140e486f30a4a12440a440e589221fb42e780e5039e06ac1df80d50293130c39d82de81cb476429b8843092200ec4c683f103fa0394381885881cb07f41d0898301ca226c6ee86cf1bad00ee7558e151bc23d1401d8d9280df46540c2842f0b7601bc0a48b5d04ae04547c28131130222ec23181e68293061421780c70b7605243a2886313e501be0c2842f0b76173c0e481c7029226048ca886723b2031c4fc8379009608fc48783191f420284037857286f3124418281e9232e46b450a871f19b20c662318a75150623145404149830a10bc2e78149039e06bc08a91cb0b76031c18c813115250c6621785cf23960c6433f882b05de111a08ac60b02290c6621785cf239616c418c805101950c66248882b236e035428b8aed00a6481436581e706320de461e86b506d2077c6fb4379988e2fbc4628c4283cf12444c689731342079c4d54149830a10bc2dd85cf018e12440a483790bae47644d98a1503d2012c11f90a70bf617fc38f862683d30c1405f9197077d05260c2842f038e43e42dd84d70b9e22348ca886723b217947ce8149202e21348d9853909fa2a4c0f4849103c2077c0fe83f11a7107a624880c703d20c6655b8abd153a158c55c41e98b8640842c887010d4a47a44248b770bc21e142e18863213207a418c8a5e96ef1a545774a938922263445d81e103be34e20a4c185179e0ac424880c7085e16ec182819118d61f6c45688bb029204fc48648bb937622ea4f9c9f3150d26064ab8463130127e653b8caf16ed26ee549895e917722ec4dd49b3892219fc5b989b30dfa471a4d9c4910cfe0fc463d8b188b77173c0c287550e9e135c3a887ed088a111c2dd871b228e1bcc40681cf0046006c7d38f9d01411bce37991ba8c0f096412b860700460efa4d4c48b10c5079e24481e6905b20b4245886313f122ee4bd89b3135212547ea87951175321e34789929527256c1b58a92990b257c2fa895a93271c4c39686fd1325186e0d4848d0c361e7a4f9c46316ed20b60d4882d0f3d27be4f9848b13dd17d6886848b0bea21ac5e94c83891e2a7a5cec5cb173931fe33583f898f719ac1b58f0e98df09141b58ea309aa39fa537c489048a29bc6374a1f943e1fba637c489048a43925a8cb5113d131ae06b85170c7231aa636d0e721e125460ba895098d70bf418282b10d39200e33788028d8b1a243624a15804628524bfc71512fd317e4f9884f13dd31760ef8236834319ac0d04c5986fa0dc45b240db8582036a197c32f109d164e212898689f709f44db431781322e7c2e881ad09f610940ca81930832472c18b45178b260c1218bc02f062e145a624ccaf136530f66578bee984730f40c58c22988308dc4e24c3d846e3132426c67f0ba22132617c33b21bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134408a817d040e28da0bec115040e09845128a470fa6122c0db4115929a26d44e285f513450436130842f0b9e043426b80c708d20fd48e584571846091408a83691d0d04564d6818b1881043613084d1183a115c2318c310f162fa458b837d0355032e065806f0076108c22b86bd01d303a410381fd13e903a64ba81fb1299032e35e806f0076032a071cb230f162fa44d686fd01c636ba065c46308ae2c8c0fe89ac80df00ec0378365099e13541c280e9018e098408680cb022a10540d490df03da3a444318aad048a2b2a08ac2491e6d032e0de8415022a032c0e2410d818e170c1308423083a173c3f6816d092215d48e5817d021a2c6c3808f4481d31af4063826101d2039420a826f0dfa48444248797034206fc52f8a6313a2091423f8ba8837f08044ed8fd513ad06864ad895f1faa2552074c6bd018e0984211841d0fda12444e18751021a1e9c3808de11e8a3aac19381a081cb004c217406f80de105421180e501d2135c23484a5037e1cb406387a30b8a14d20d4c9dd15ae2a842fa8abe81d303a407280c704c21bf433581919e3a340478840e580de1054211803b0eaa06440d481bf082a108c07281e703d2120c5b481a720b221ac13583fa83d30df44af41e786fa2502072c4150846079c0f4848301c907a64af89db0b9619ac3918c27158d079e20a80e503a3121c2418a62837f25b44f482df0b962bbc2c1817c835327744b08ad704de172c1be866b0e46079a0c8c75509a2105407481d1035203940c88485153d06a61308acb037e2ab2037c03b03d206a424e806e84df27744b0820114c901be26b80c708d21294037845304dd06a601d81e90eaa06a420e82ef0632114c13a431985de0c64229895d13b208042e5866b14c21c8c25a811315710c662298abc85df27744b08ad70b960df433582010e4629942d38ad283531d5401d81e9035209ba16fc37d12d909d61be895c83531d5401d81a908a62af4241806f018d09be56b8abf156219ac39686ff0b4221241e7879f1fc2088e53281e7984e2b4a0dec1e704ea080452f8a6514c229c42e581bc83d303a40f4841d04de004c111426f81d207a420e87550447088c0d0845313b2288455e422393ba2b5c55082ef156107a6130842f0b9e07a40d081a9239617220f4c4d10eaa07a20f6c191153e121456541e984c206840df81a883a309845508abf037f06440db41bd890a41b20dbc245035739ec1d2910121fe3ab477883251b7506a655f8453155d045608a894083432a842298a9c8323064423f848b15ad06465508483155906260d0866b0ac23d52018c56d0ade1424018410d955e2a745378a6081d30dac1be895a8083170c44a403ba0ca00ec30e81b711e212640ba86bd11ea09f40c2843500820434217818911ba457c42e80c7046a03a4182868f03222dfc3e74191932628320c4c03b00821af447a827d030a10d40c480c701d2031c65781850d7a2c4a0c4ca0d13fe280c24580e590c6031a020c03b0c3a06dc2da8b590932061413e90df11ea010426a83910bd2031c22284471f6227242c380a30dfa19fc16f4041807623d413e8185093210bc30e81b711e205d486f8b590d7a01040728b7d11ba457c42e8235060a46dc415815501220124456819102922aea072c04101ca05262e580c7210a1bf44c990990d2a1ad455340e5830a00ec24c8b5904fa18740db84d7008216e435e85e5088e031c4e486fd01ca05242b5918b040e243c57482c720a105f65bb9021239d05264b690730f9d0396577905518b5010601d88f504fa061424c842f0c3a06dc47881750d7a010407288dd22be21740638235190e0c12072c0410076126426b861d036e16e45ac85e5088e031c4e486fd0b8614042b540d58d2a264a020c03b0932135c30e81b711e205d40c2827d21be1af447a89e9114228ac51e824506d619ac63781df03c237b46a8880b22be035201dc185086a00ec1c88a550082031c07480e5018e07ec6578b0681cb039420a841d08c62802072c0c70e8a06ac21180e481d3273c05e404181d200ec1c88a55018e010420a80ed018e118c84281fb165503b624880ed029225bc53041498e26218c6698b7881db06fc0cd8aad037a47841b58df8808300ec06380e907222954020908503f641545994041818e03b402080c70e5a1bf44318fd7190503b65568a7115963f543cb8849023503a601d839114aa0c640748415083a28d413780c708c607a451140e980760e4452a8319018e03a40a48481195e2962074c03b0722295418c80c706f2108c65781d10bc61644515889f113a28f483586fd0b8612243ec81a90f9a1f443cb84bd0b5e3e8c1118849237207b43908727031205f407880ed01d219943b54379872229540c2842f0902118c6578c3f21ee310a18cc319083a27444eb89e9091e1e8a18cc0c7038a108c2408859063229c453189a914bd0c6638185c30236212c7d18599151215840f4c48f10c500ee0c2803b083a1dec0f48319040e0c640f4803b082a07ec2318972863307a401d87c5082a09d41008a7114c2297c177c5cb0dfe267a13ac95d12da25545ce895a83d300ec3e2841d082a079c0f481fd04df118c4f841e988c625220f3c9d913a2275c4f486ff0bd6392c435414993f627bc0a441c58f46276c4e8848913ad06ae4318a0c8237408433587208197) (ReplayFast.packedGroup 6 0x180c34f8bb509a60c6208bc5fb2145036625983a6805b007c10d904680532a7422e8bea804b42cc11c80510589007e8a18369022e137400f802523c6221c49a920505220a5c28b402581b21174300811720a2231c1bc80d908ba007c0168029004a0d648a88ff486f3232c06c436981b2062e22d811c81b303644ce88e301b30da430986010e0a007c307837911c2247c34e88850026047406c837710ee219478a818b071208f21bcc3690c261804382860f123e1a74009875510ee3e021b4c6130c021c1400f860f0d3a0de41c683690026047443b8f810eaa23844328d8f03160b6c11e83891e290e36300860f0d3a045c26e801f005224d490285871f3a41445de8343069e221c162829123110de6300860f0d3a184c382811709ba03641b48695126a48148288881110e0a5c78a40d98c02183c34e86130e0a007c0148013023a21dc15d8ed9059e363c7c080d90eaa23821b4c92721ee246a1acc01f005a00a401286fd1fe90cbe23d8bb28607143467f430185c639120c5c11d0c1e00a405d8d4103160aea162c9170602047210ac2c51d720b4478b40bb860602ec08e4211842208541f9411d86d20de408e8463176e32bc197411d86b20de41b4845d023a1d54248892903fa07ec0f0846308ae263c5088d93175e29540ae87ec86b30de41b4846306b2115c585827d175d0d6622e811d08c6115c5d78b0b11ea0d621bcc37906d2117408e845708460d621c2c48d18b90d6622e811d06b2284c5dc83850e221c4c5df875523090e163e7832e86b30cbc1ac838510963e8c47e87ad14350e1638a904f065d0de61b4845d082a04721b4c32f06b243dc54a432f865e117454c432f818e04720e2c365038a0742162c2c505ba3b6a18cc3191ce60b4471a431985960b8c76d430d88ba2baa177c90308ba22c216fc8e908ba2292161c21b20c109d668a82651d4509be36a86d11cce3a741328d0e84472c0422e8a5a84033c2478d8f790dc23dba0f6cb6508ba29d20f4c1e71e023c2c3688f0c83cf079c36d86d51e25079e60f8f0283a344f436c86df1ee1071636b86e11ecd070e311888f061a32fa0dfccab1a9e09cc6c541bd95462b842478a66836f0b446cd41ab8356347c1738da483570b8c1708d2883533bdc6f985971e1d06866a082b71769062e19b8335093d06262bc84090d6620ec371410d8b02043207dc10901f5061e2e587e282fb1a542c1848b06e21ad438b81c282931bf48cd411b8d6a412440c8fe2822b0914427848b0f22168c43540d589161ad419740cb97762a02009c185002500ee3838a1c8027004c065803b08ae035453f80c701c743dc54040d5818e187c3aa8a8101aa2a1a01dc0cb0026031c1c8803b14f6038c5028183022a187c26b8b83170a07ec57f86bd16fa11445c59033170d04563aa90851715038e2408b8321ee2e12065c0cb08ae038a086c66f058503b62c688f713164052071c0e3082a108c06580130722043406386fd0e66046c42582d90e7a03b40638b7710c6052487081d0821b031c3aa861f09ae19fc65a84a50dfa489c0c440ed93b6031c37e85c30be648444f4884b0d7a27448ee89e281c7032c0098391021a115c21784a1018e045425080c701da170c0be897908a6038a076c4a1018e187c268824901da23dc0bec6fd2176212422983cf157a235c55c41158b86276438089e90e6a19ac83a9097102a27443598c02821b032c00980c70902115c22988588197004c0638391007604342118415022a1054211803b019605f40c1907f210a31320beca4701aa290a065c415084600ec35e87550c3e032c0be81fb11662cb20beca411485045606386fd157e1c544ee90bb10921e5c1e7811515ae06a43968fd71fd2088a08ac6bd0eaa299426b87d9094a2a82086c013018e00ec08a817d085e12840c5810d018d05f61c8803b083a12040be80cb195e313485a8c3082fb173c20e875509ae12948e5867f01963a8c449878a822b031c01d8ab1022a10bc4ee84a1030e1e9456b41158076004c063841d09022afc0658acf15a21c548b640e987760ef2071cabd14c2475455a4013830a038c22b80e3002600ec4c28207140a108c2318b6e81c70614009803b14f603a453c841501c503a6009803b14f603a43bd86bd150e120c05e80c681d3108c071c45314ed032e130880280df3c8421d8ec4802701bc06580c7070a00ec0098423082a038c35e8457022a081c52381a1180a2892071c45701d1004e130806f0196004c01d84cf070a115c06380e3083a062c086c46303061e9461840e382fa3cdc0b681ab1636218a009c4d5018e0e14267803b0d7a0394009849113861d443f687a708ae118c07140cb80de00ec0658415183a115c086418b88c628ba086c41d082a118c1038a2e819701bc22b803b00de032c086818b084606dc5168207148d06de01d806f019604340c58423036e115c03741b7929a172c4e2872d136a19ac3f7878d109244a41e789751fc2309c4e0418b84c210bc60e84570316128c26b80c708d2218c0d5c1fd1671062e268846303fa05b459140418d6601020bec4631359043603780cb0076043420a841d08ae118c5178be918621cb4389866b0d6a172c84a8728821b032c037803b021a108c0be818b08ae135c23480c7040e06864318a46831704342118457022905f6086842308ae)) (q (ReplayFast.packedGroup 6 0x10fe2be843e8b7b0f1457645bb88ba1d22182cd41060916be03385aa8b4f31cc22e8ae48b47069456a442d84ce33421dac3b1076a10b22ccc20d12ad12a622e8bfc88fb116453e4135886210cc2548c44825f347439d8d1a825b04b44b1402d80d200b2096c463135d0036097800d025a04d4656447988ba11e423e8aac88f3131423c847b1685159e10689d6828304bc0028135028232b209cc5671e0504be09781388b2f10cc1d684308ae715cc16e82e3197115ce67582d51985159e1718e3a8463297411842a78d0e02bc153412d828204b4006456388ba2a9a280c5b3172d0506096814081c7193c071431f9e323adc18f8e84862b39e418a8edc881f103c30341479cb61444662413b81d61d3209ac1350252327a097c12f0a0104e609c81470275158683e8f8687b338d46f783d91dbd15267228dfb07b23c7229bd20d129d14d61ff83fd06b51496292835e88271c74209452781d630ca292c40506b914865ab874b0cb5145e60b89de8a132ac422e8c2c8a0304b409c81231ac9137656e836f1551134678a8f070db63c3a0f4c46509a1074617781f0838b07a40e286dd03a1134622d845515990b061f283db1f5d062e160818a897f0b0441742bd85820af21c6c2c107190476160865e803f007c08e44bda32a04721dcc3b90239004e009811c896f2f7c08e44b590e60472251c2c10cb1127e1608b6c893b0b045a3449b85821dba1acc359023901ce039811c89331c3c08e44978e120472247c2c10d5512362ea811c86af0d5c08e448985822f12243c2c11621120e290811c89030b0425f447f858226fa117c22f0239117e831811c88a348bc08e444b8b7e0472217c6bf02390ade15b811c884f0b048694423858242f220ec2c121c51056160892c88230b04859400b8582002a1fdc2c11fb50bee17d811c85ef0bdc08e4235846a0472120c2c104810bd617a811c85f30be408e42f385e60472174c2e902390bb6176811c85d70bac08e42ad855a0472158c2b102390aae155811c845b08b408e423d858208f21cbc2c1072d0e661608398870f0e1c08e43f385821a8a06ec2c101b90aee16082ba860b0c1408e42fd85fa04721c7c38f02390e0e1c1811c85530aa408e40d181a20472069c0d302390abe157811c85b705b423488628587031c16182db05ba0fc66bd8d8f0b2e34da161cc0105ce243201bc037222e08a2071c68d01c5007e00f82c2877b007c85843bb803e12da18bc01f062d0ee600f8950874f007c5ad4393803e378a1acc01f08950bbe00f875a845f007c11742b7803e457a11dc01f208906ee00f81ba843f007c42e418d803e40ea076c01f0d7503ae00f877681c7007c30b402f803e00ba05ec013043e038c1c9838b002603ac07680bd031a162c5be867f07761df43518f5f1eea134c79c823b091e2a947dd8aa6847729ac2c08a68831b038c1c580bd01da03ac1c9836500261df435186cb0cfe0eec7b886b50acd02f607580e307260e2c53a86b501da29fc0638013023a2a0434c818d15062df452d848f017903b607680e281d7038c07580ed89aa187a075c0c7004a27a42e280e307262a1c1b28013023a2ba4040866d15de2a242c086990fee1472071c0c7030a08ec0718a8701d61054565899d01da2ba4393884b1f461d0c57740ed847606140718a87002604742c680ed15de2bcc1b986990d4615e478140eb8476038c55e801308c20472071c23b018e004c3be8992804b109c01280eb018e08ec0718a7e8477004c10fc465023906fe00986a2804b108c01240cd819a399c1658ed0819b0b8c1688e2e804b098400980cd21820094066815d05de08ec1c58013023a06fc2e8853d0a82133c26a85b1043e0adc8968318843f111c059800a837f0bbc10f8013077a0472066c2ef043e08ec0128013023a06fc26a80cc837f0984009811d1fb61dbc2d891350779033613081bf06b20bfc1708cc91c6a09b40668e2685df00941308013023a191c17783a707720bfa177c261072a00940098647071604741dc8b1509aa0c6210fc02507160984009811d05de0e9c10f90c11cd9087e10f82e321923dd43458b14874f135401242ef84c21354009811d1b160b9c1708f75216639b211dc02502be13543f6423985de0b8c1738d46804b009413080eb0cfd0096012841d0846098400983a7112e08e411d8b4b003617fc24b83bf08890e9e2118013023a0fc41d383f301320ef41fa43f387e20e9c009811d07e60fd61fa82d505c63c2a1face6705ba38f21f9c3f1004a20ac20e8261000e02cc2118013023a0ef42e88fc50a7d0ef613083bc87e3009421182610026047474483f1105617e40b043f184c202641decb7308be0eee1308cb4874f007c01284230056107400980b3074e2c443d043a784c2004c41586a1178d0096211826100260094351819e874b1d2c48743a193861b0412e43919ce20b7472141a18026068408e438d823a02ec4998d4087132cf422e8a6a86f3142c33c4369824a371a1acc2cb059e353a17fc2ff1a9e0b9c73942ff85c60b846c842ef9cbe0b846bf4297824a351a01dc45d115100ae5b0802b00760bba148c21b042e471483d811c833f0bfc5da811c8057185410b802b003a180c10e8291033e1c3405f429185222404009811d0c22086c301821d0d3e1a5c75e429180260474308821b042e) (ReplayFast.packedGroup 6 0x4c23e4231802608c21c6c429071911861a4819e88530f541e98e14871b39d41eb8dea860311044cb909b033d0bfe0098428859f004c53c845d16f506be0d78fe68587004c23041bf802610c2063ceed19c6144477440bd83be1312012c38d071d004e00980250179004e1618607037e031c17f8012830b0c0478b40c7837e031c30382c3059e004a063c185002612fc1fd82f10902031c16186970c1113462688f630dba3da2180c2dd06011a6e25784468d3308345f2421d841a2782015c21d005512a625485d68cb72e0422e8a7a84df23cc13781c28c5b23b40d24589963a0cfc8294129857e03ac05240f585861d5a064c03d1f6500061db87b31fda02a42ae81290192000407a434d869a18b2096c05301b903be37e81a481ab1024077409d8cb64014070816d08d211744b6872d025a2b8c4238bcb10da1f944b386950ebe162437389690cc215d456f809d12ae11744b6900501c2196c42380d512be09f422789bc8cb71174696865a885f20fc40f92110dfa16aa213c42f04910c6618c842705fd18765e4887908a50b3e1678edb05ce3582167c2cf05a2364218fcd130c3a39aa184c309063d1a1e3438f791eea1b4c7884561807a1582343c75d1e2e1b3c36e8f1a8cf3162c2c38be48cbf180c308869d0479183e2d9901a8bf3343c00286d11a2104b6096845d14a517d61a490f086070c0c67e8f2f0a223cca181c30319f6144c79843038a1e0c0a26ac2671d010b0e0df85f50bf206fc26a8013030a0fec25f84810586183c5a742c38586004a316c68d10fd17e626a81bf0bf20b12015c3ed00550e461ef909a85c7472417183908beb004c26a85f5060918761328ea08bc735fc6be86cf1b01136e0328bec862b0cc4539430f861e1b6c36a8e6e861f397c3678e60804b1d540124309862a0c3c1848ea88973136c80544138972104a2c9c0eb0ea5163e01a80391a6515f60018ff10ec9063e0e0818e882706e42094565834a2b22293c4d5052a10aa27dcac1048a2a8a267c925130d062639686950311118623284610bad12ae36f86d905aa39ba0ddc1bb082512961a78168894309ec1f5449d999e32ec09b8d42891f081c1f8442d8c5618b47a944238846331c1e58cba88470f1c1ea8cf8847b085c10d819e834308f40d0441595b615e456e413982720b7416a8e5e873315fc5364385936e0fc44bb812d07321252096c3f1046212544e583f112ee258c1c2812c87e30fc44e58963092a0b6c842865887e312544b183f10dfa1f7c32c87ad1f46212c7c984fa825b26dc20c812c87e3197c4b143998b86258c0fd8659073226f40d189af0b26287c4d2846508a10e6622b8962871706b40f8833f02d9042e08581f08637086c15a852684db09b470b42bd857a39dc1328cde857b09cc1338cca847b08f4746826519fd08f6139842c842b09cc1338cd6836f335c1338d0e8343393c70d826d1979039630e82e705c63512060ce6d1c4e09b466440519c46399c1368cc2804b004c0d0818500a2133c3a881b7166219e40d08013030a031c2508051099e1d442f181bf018200941c5821501ca127434683db08921a5c37e831a8183068400981850902031c02884cf0ea206dc80185e3037e0e6459386c30b1e1734223874f0b6e14fc20a83db0d2e3af406083f0842b06840098185036e01442678751037e187c1c5858b0d92045c38d848f09ae06fc0288013099e356c35e8751036e20340c28565160607ac34d8687059e36d20dbc051099e1292028c0130342061424090030bc606fc16181a1037e01442fe8607002615f415e8214834306fc0db83050342181a0dbc1bf0026133c3a88185036e02ec21183370b661c6c2f48fa70b160e620dbc185099e06fc35e80130ec612ac06d861f029e19fc0db90d101990146028823c8d0f004c69482dd05a2348c6908423a30a004c211874c8cf3057406d42b9857219963468689033d197e22b89bc8cb7258422784550026258a229c45308c62b3232cc659129e004c23289408cb311744a0464f818e319a323c37b06d62a8a313c1a5245220c2210c0c7149e11744f34241849228c211ec0130482108411e42cb8dc21b5449182cb1c81188e6db8db30daa36c230ece5105c235ca30bc5130a1e35e2309cd0f05a2337a307c7550179182e0f988a705dd06de78f82e3036e3c7a303c0db0025180631d80550479135e26b8d5d05ce3b4226bc2d1059e3612252c5e90b661d3a0d0c013017a15f426b84a507e606822fcc0130beb1d5405e80da8be736341708e6e8bd739c41708d8e85931a2c31d82c88bc7004c0c284be8baf09245594559818e30e2255c4ab05a20b2c72844ab9c560b8c760436986d235b2014c4ab1342156451180250051156625589a104922fac05e86bd151a2c62262ce051f7a1562255ca9d0052081c511888303fa2c62124c45d0492019c530424984923cdc22e81ad098a2a742eb895d16fa2ae455b84ab10f9175e22e84c504922abc2eb8abd0fbe21e22ebc45d153a0dbc427886d0fca2a7435a8bbb156d175608981f0898b131469685d4895703840f84249849212ac4fe45d5889e14220dec479037916f602885bc8b9300947c842b98572067a269c4d31fa515de2bb8afa8b7f00940324045808a488a071c21b01c515f652a80bc85fb41ec17e44db88061bca108c21109b5))) (q (q (ReplayFast.packedGroup 6 0x4c525465b802628e2323c01314a1186e0098acc8c2b004c62546098026318a303c013147d177e00989108bab004c56045c980262b6a2d6c01312c5169e00989de8b33004c5704595802622fa2bbc013117910ce00984328acf004c4d7453780262ffa277c013181913960098c1089b7004c5f944cf8026289a260c013154512d60098a66891f004c597448b80262d0223bc013166911d60098b1e88e7004c5924431802627da214c0130981109e0098c3a8837004c60943f7802631a21bbc5b50bd10d8641583178536032a16fc72d100a3f8a167c3ff22010aae14383fa853f0aac1624099813201020bec0130492175c61c8c3502fa26bc30f8041053e09040fd841b164a2df461b429f8026187c0208c39222a30dc111883903b605e43548c3b0b921d320bec013049230d42eb81fd0952030c592861d00261f7c13e8d2d187630940be8028844715dc5d686cf053d0876009839d05d107fe29e80408057180c10b86150e0a00aa0f6c01315a6117463240fd8e3a06e466c40258b16173c27285cd0a06024429d805900a613c47cf80fd202a0b1c86d80250609075680a804080e71b04258921700e5074e1cf861a82db004c020880f15b5036600980d900fa2b6c00980d90fc201f622b807c81b3113c03e40a5882e032a03ec01301b201f44de80a5159a2f6400980410b8e1614334816d18ca07e45ff8f8b18c60dc462586950e2a45c20b6c0130082075428a8bfe814b3e2c009807d08ba03644de8041157e1c540528aa106da11742e385850cd245c434a8ad0814b004c03e845d01b226f425d820d02da277203ec01301b201044e68a97073e1f7c03e845d04fa02944af86590e2a069c904884910a21e5c3f283f708e6211c0fc82a912d20dd434b88ae814b09f44e680a5023a0aa2052c0d900fa11743ef856711b6036403e836d0082171c22e87df0d5219a454d883f103e08345af89da80fb004c45180a50d520fc43ef804100fa0c1c0e989df15c6161433486e9107e09f440f8cd51581074e0098041114601f418380a50d520fc43ef81d30a6e161433486e9107e207c13e8a3912fe293a0e9c013091d01f600983f10fbe273403e84650552081c513407d8026171c3ef89cd13be2a8c03e81f9055219a434b8377225e2b7206cc0d903a5079611a830481b3004c3ef84b302ea27345be8f9904fa04740fa88db043e034c8068595235a036425a843083a7004c02081d303da07947c58c4a83db004c5be8c6508ea318c5eb8bfe83cb004c0e98669159a28fc4598b9a83a72df422e8ad303a61adc1b08aa083a74504568418b858a0bf431d869c81ab004c06a40e78706032a06ac64701950106009804117ca039c06a845d15d2083410289e103162fb2020c01309b6079406a8b7d0081039e009873f01aa11740338bed00822b9c5be80e7043a2f9206ac01301aa31dc0e9822310c631d20e9c01303fe2fb206ac013059e2f9406a8a4905be16fc5f640d5802631d40098ad90306164463882cf17ca07b459d8b7d01aa15142ef87ad1022074c630827d20fe313a111c01304461214245842683db004c0f642cf80260c5c63b8c75059e2cec56c820705b62922213cc6104fa313a18bc013059e2cec56c8bcd05bf004c56c87df1811088e0098c0b00260b7c4e3822316762b6418b8c611a5a2f3218bc01308ae2b6216fc01304462cec56c8f9918290b3e00984ee8447004c0ffc1ff15b216fc5fd41ff802629240f6c1fb15b10106009845d01aa2fb4573804113c2039c0c5c7df0315039e22e82db15d1010622e8ae701ce010457440e788ba039c561827d0317113c56740e780261bf42e1845d0e2a069c659844f10922b3c3cb8a97073e0fdc2398aa51f321a6206ac0130b4d032e00980cb08ba07b44c382070026032c22e8a070316004c0ff85cf019611740f68987171e03541cd8c5901ce07f48478503160230a480240d58026032c22e8b8f01aa2e441118b01035a1752111c013019611740f6891c81ab004c065845d03da03544c341ff8026032c22e81ed130e161c5c88b8f01ce03565cc8013019603540d6914d03fe196a073c01301aa032c22e8b910d6607b426789870e7e2d941cd8c590d96039c6b589711b89062e00980cb08ba062a0f6c0cb01aa004c22e8b9313620b6c8428a0681ab004c065845d01aa062e5c68b8f21ee2e4a06ac0130196117406a842916e1035600980cb08ba2e5416f80d513623e2c5c98b7b0e2a062c3e78a06831711d418b40d58026032c22e8b95130e07f41038b01140e1f7c2d640cb8026032c1678a7d00ce0352089c36f205103567c58a5a81970354065801314fa2df430340d5802629f42668a83150e1cb4540869501a9032e5408013059e29f45228957150e1a542c1818b10ae109c54186e701961ad40f681130445032e00982cf150e29f423b80cb0316109a23bc013059e29f45228957150e29fc2c28a810d2a062c2138cb50dd5088e1028222884f004c53e883b079e1cac22781ed14f610a421340cb802629f452289571f421aa406542cf80260b3c53e8599150e11dc4318a848b3316b4009860914b629f43ef89d30b32004c2598a7d16fa3e6454181f503da2f4454046098026019c53e460780ce088a2d6c0130cb616b42278a7c897f011c02583048903004c5f0447da15a0a0c1ae442988c6) (ReplayFast.packedGroup 6 0x3d42057c035073a00e40ae912111be017e7af80558e763d8a025c035073a00e40ac815d11be184c8918b210bf100e601c8d5d009632944c885f10c7e159c6c2404b806a012c24d847f1a6a36241eb89450bad012e1ed804b1b0a00d41fd8d791ade0f941f38d35031e3622025c0391aba0b2401a403980721ebc3bf8035073a0fec2818d27053a135c2f88ca500be10440578121072e0c1c07981eb1ae20d046c38659054d00e601a839d07f6140c693829d09ae17c4652805f0c02163c69a8411015e084c6bc84d90ec205bc2f0403585ea0bdc6c280350b5a329201ac2e905ea35740258d27015e00d480b8d7909b2084c17b8d8500be00e402a8d6f08761d643d7876102de34d41f5856680ab0bd40258d2700be03dc09082e91aba02bc01a82f71b0a1a141cf80e9094201546aa9193047e0c740ce8d890bfe1ecc1eb878119ea03cc1fe81eb1ae103a607b838705ea012c693803505d2357407480291aaa0c842078d7080ab015469a801b07ae362486e83cb1f4903de17482f51aba012c69380af05ee361401a90171af2189426c86850426004c10e8d5507c60c74031819d0f5e40643f3833f194a03dc01c801b00aa1d8469a817f07ae0f242768d891ade01fc86e83ef048d0cfe17a821d1aaa0f8c01a8b4d1b120f5c39a8d34809700d480b82f505ee36141748d5d0a0608746aa839b0b8a0cfc0258ca4867f0cfc17a8035202e140c1cd83431b0e0ba46ae82f71b0a1a1410e8d551af2136431285c50f6a2564376864b0f5e406418383e301ee018400d824f07820e8c6b7433f85ea00d480b850307360d0c6c382e91aba0bdc6c28685043a35546bc84d90c4a17143da89590dda192c3d79019067e0c1c221804b194a03dc030801b049e0fbc1df450382ae054c6be853d194a185c020403585ea0bdc6c285031aaa087401a8d2702ae0d546be86d11b0d00d617a85031aaa08741c383c505d2357410982f71b0a02bc32e8d6f08761d643d787c70e7636241f58d3502de20a41d583ef0bee43e412b8ca500ba00d43b0465d85ea08d43734503878a0f8e17a865d01d30bd417b8d8505d2357480b8503073617143d787c701d21cec6c483eb07c634d46b7816f2116460a074c2e905ea357417b8d850b8a1ebc80c8307086a10e421d8d711ade03a41f7833f0682349c6c380630c96093a281cd79070e00a418e8d2702ae054c6be853d194a143c02043e385d20f8c378801b07820efc1e5c3fd141d08761ce82f5043a357417b8d850db235c421c83cb1ade12843a382350e7614245078d88894335bc1e284a11b120f5c69a83ff23a617fc67a44a1878a0f8c1ff8ba2879736146ae8d7108720e7c28184430a120f2c1e48d89094234d23a3c39d05ea1b9e17b8d8507c6159a36cc3390735197617b85031b09196621d85e187b635ba07bc39d05ea0bdc6c291930acd012e3d787e7073a0bd417b8d85009601a48d480a10a16140c5a690171b1235e407b81c91a6917163428307104e067421c8d27067e35c22d6c503169a159e39d8d888a071cec1f38d88892b144402043f1860a46c417e4385a2e60102046c08d008102762818040802702741f886e70b5a0e141f785c50ace07ec32c80130db219ac44984948b8b02742e28419070917161f88230870b02741c24187830e029204ec09d089e1d5a04ec45d166e09f424a895f0e8e1d4404e896d152e1f7c1cf86590e2a239c3ca904e813b1d1c3a887c50cc22cdc24a859108ba09f44af84cd0bc21cfc38b884f013a21ac4368659103e1f940d385c5103613f44b3865d0082260c3e789690d2a43d23e7c6790ad51d1e59b845d04fa257c26489d51f2a25a407087cd12da1c5c3a389668f9b047424b47c588ba2cdc13e895f0f8a25b454b87df073e196466a879511cd1f1639f884f013a21ac84686588f5b1984334900100811e9e2e680408f4715d42c081d48f431a9422e8a6c8f3f278c22e86988f232bcc22e86bc8f170a640df477d8b9a140c6148f9c8ef72e6c3be86fd0e261dea3c2cb0f0f620654017477d8b32081c323477b952223b427186990306172211bc2370b32191c0fd87628027004c5fa44a9802612a23bbc01317c50276009809c8edf004c5e444538026114a33cc0130cf113ee00984fa8ed7004c62c441580261052120c01304810e16009838487e3004c1f843b580260ed22ebc0130bad04d600981348b2f004c2cb438980260e2226ec01309b9142600985088a2f004c28b41e9802607a20dec013037912de00984b68ecb004c603476380262d0a236c01308d91d7e00988988303004c0c0475d802621a23adc01317a911be009846e8657004c1954757802626f23aac01311911d4600988468c8b004c322474f8026295a3a6c013146511ae009846a8e93004c40e4745802621c230ec0130c391d0e00989128e6b004c7df406580260192395c01322c51ca600991648e4f004c81c472380262482215c01308551c8600988fa8e3f004c47c439d80260e721cbc013072d0e6e009839a8e37004c448470f8026315a386c01312111c260098c7c8e0f004c63c4703802630d2380c01316791bce0098c508dcf004c4bb46d98026261a369c01315b91afe0098c368d7b004c64046bb8026303a359c01314991aae0098c648d4b004c59f46a38026314a350c013149d1a7e0098c548d33)) (q (ReplayFast.packedGroup 6 0x47608e84b3152e273425e8bab07660ac411d81be847f075c00988c50f3e080622e87df08ae18220ebc07d08ba080411f81a5034641540eb87df173e115c3f485df0e3214220ebc30708ba1c6c22b81d70c0d08fe10080f50c3d087e3c881710d2a1c5c16f420196fa010406c845d00fa080433485c70e2a2bda100c3070656201c1e7884f0e8617bc35e41cb8c660b1a06bc7410cae336203ec45d0396035c5be86a3040201f4379420188ba072c06b8b7d0d461c3418386f30d3e115c2c8861503ae1c3c0ecc72d03b2157a0ebcb7d09662a5c4e6867d11b6087c49585b9022e038c04886a680fb1174020807d03b61c3a06bc1cb08ba004c0eb86f30b06080432d80d7008201f4334870f0e52046a06bc45d00261bcc06180d701ea1f7c3b24201840e004a0ebc01308ba1a8c46286f2839704e40e585bf0e91072e22e813903f6196a006c00d02cb059400941b7861e099c74b86cf1d3106ce2018400833314f40208199036608fc67341b38a1a144c67241998a7a066402041ab848e33b20cccf0119d2143c77b418d9eca14447a6417d840a0e220b8c30d0e0d05b62bf85830402117438340e5835603940fa84c903d612d207dcd77194635f429e849481af173450540b18b0e010200dc2ad0035013e6a48d1f049634f2013c5d10081008e0db805080371994058801b00461a0c027858d004d013e332802306ba181417e818d009e11f4881404f816205a4011c0b10036199417e90ad02a20414011836106a21d4c3078027808201941c490f70b55008e302801b00460bf40588105021205440cf90ad0cca009c1a8860d0cca17f4090870500ca0e242d587a10dfa15e47838d0b1eda3a6c2668268804f1d4c2d985b723fe19d2011c2fd004e02c40a889150cca040400d818d05964354437802306b5009e00d866506be008e25881e8803702c40cf86650c220bf400d802323860fcc15b402380461994013804f122a0b2c86a404f8162008c00d86650c220bf415b8101220e05a2013c6051fee067a011c0b10cca0bf40a8835d02b6067c00d861107e60adc12880cb0b1a010433d866d01ea061200dc01b0046111c22483b1086a0bf4302804f016204840c686650d020c1c243802702a20d7412e82610bca0c0407d80d7054103ee1ec817c81af3fbc3dd817d0a9213341c0402785fa008c30280b1031a1994013835d04ba11f40b4402785fa006c22380b1215a0d441b0816d033d006e0cf82fd0162006c013818d0cca035c07d842908de0d7c0a8912d05a205b607a861f235d03ee0d98be681af1844856835f03a210a2027c2fd009e035c058802302e611240b8818d0cca03d45f3842908de0d6c1af8f4310de308206bc2fd033e05e405886650bfa02e4347912d01ae0d7c8bf90ad02a20414584804100ca0e2426285aa81af02c40bc818d0976019405fc5ab20fe04e2027c6050c2219940cf818d05fa013c05880fb06ba035c341817901721a3c05f82b7220e01dc12880cb1fee06fc0e58169225a14fc02085e510661ddc0b684c50349035e058866505fa013c30880fb06ba067c3028a8b017e0adc07a910700ee09440658ff7033220cc35390050b7e1d7a05fc3f3033d02c617e80bf10f6184412480d7021e4014866819f05fa19940c680bf03ae183407a887b0d360f0c0584249833e0bf4332818d017e075c30680f510f61a6c1e1804f01632dd4058876e83af21ec306869b078618441f980130d0642b4885810f161e467c25b85bd095102fe33280bf05fa18140eb818d215a0d7423e825c8403160c2bf8aea817f0bf40eb819f0c0a063405f8201084a08c2100c0cb04ba3fdc41540b185fa075c43d860d033e18140c686650c9a0fb402780b10332109488440bf90f6183400983bf040221ec27c8493017d08062eb824903fa11ca0c6c66505fa06348568524831b18342fe86110776199446c85350a4a063410082b5882e1872100c2fd033e1994302861d07da442c0a88ff701ea08020c6c60d0c0a17f430883bb033e088407a841701963fdc33581859a2a2d8c73640b1809e184405880fb1f0904e6531845d091d036e22e89d080170c140058573093e067a005c19f060a02cc096830501b60c0c171800b06ea047e37e8b9a80170c54181807b05aa07a40cf83050166061437a811d023e010416e850f057604e425881510d2e38dc0058dc3180207ac2d5411f83d2067c18280b3047a0bd4902858d031a05a424482b5023d0c5603d81e9033e0c1405980cb0cd60dcc1fa81850cfe0e542c68b09057612946194303860a036c03d82d506060bd4902819f060a02cc2c680dd027218c40f4819f060a02cc8d282bb062a21042558184862b0c6c1a78bc285eb0bd429e4303808214447cb83f485eb0c142c680da85bb010450c866907e9061607a818485ab25f416e897d05aa3962173c4c903d611d2168c30303fd0b2665082e71a050a9e393841a854715741928212848f3c342888efa847f3bd42888f00843b117455f42139552117435d419d8cd6032a0c7ca8f08ba0caa0bfc53f008105be14380ba82c30c1431b83f082630c147d482fc81ef0a8c7f884de81d3058407440f3862a0d1c074c131002502be32482670fa9012e2b184ee80730f542a34035806a0e741fd803902ba056446f853d0082012c057850f1e9e0b447638b210da2) (ReplayFast.packedGroup 6 0xb6a0d1c1d702f703d42f440fd8086070403e85a30f4a047203ec07d0c3a0f1402185a30b221bf410e86951f1606e438a905520fe3e4c3e5861b02f6212442584c909ce1e5c16c873d0ba61cc439782110fe501f602181b500fa07ec021407d8406186a02dc043041a081c30d4043840201f40d1811d0b46170c37e81f70c3608140da81dd01fa3e2c235836d03721c54659907f0f9621244288179008607a430e83030f2e1ea4587842500f6032c122827711a209e402d922a83bb08040d1811d00fa07dc30d820503b907de10081a3023a01f401281fd01fa077628a81b4814301b405041a384021cfc03e80f50fda168c37e821d22a227b405881ec83270414074410181a200ba03ec21d00fa075c19081ed125e04745eb90f701fa04040da80670c9d04060d681f681fb2a8422e853680fb0774065821d00fa03f422e845b00ce0c740da8169020e038408281ed10fa2a8207ec1dd019608742e7807d01fa186c327802508ca43dc29b831d083e004c0b481b901a6034408081a3024200bc28481930b61077603e81dd03ae173c33583030a1210640dc871506a211740338ad5036a230c82f43518c36193c322862d161a05e427085b105950776337821d0b02171c130869521ee0c0c284841903721c54313917080fb18741a88367013201f4065866f0c3601ec1b583210d56087403d864f20ee07745fc436b8c36009429b87ed0c9e08741b581ed142e03d21b5c1e117f10d9e30d80250a6e026403d80e102121aac327810304390d660d6810503e10d4603e80cb013203f422e866f06b206b41a881f1037204140a990ff15420d9c122893f1cfd0d6603381b486a306c4042808f075e07c407c802e83ef12ec08281f6867f02742b841218082455c16540a18242028204fc121013d04660908118865b04841cd416b82420e72009c16b0025058e0b1801282cf059c009416982d2004a048c0910025026e04d80128113022400940998132004a192c38700250c862c5801282a30544009415782ae004a0aec15d0025053e0a7801282ab0554009415f82be004a0acc1590025056e0ad8012821304240094105820a004a18ec38f0025021e0438012829b053400940ff81fe004a080c1010025041e083801281f303e400940d181a2004a069c0d3002502160428012811f023c009415382a6004a094c21b025105be0b782c4862b02743e742d385a615f2079c33101e50c3610d860a8607116422943018c4210b217ac37f0ed50b8e1f4849085bf18d448540a18a16028216ec50b09e50b6e28584f48083150402042d58a720102165c53b00810aee2958040856f14b402042ad8a5e0102048c09100810a8629180408523147c020409b8136010204ac095008109d6338804084bb13c402042518ce60102124c5330081091e2948040848314c4020408981120102045c08b0081024e0498040847f141c020423b8a0a0102118c6f308ba2b1210fc65b08ba276a06dc0db08610876304845d15a10806303845d13b906e610e8614836b2fc423b418d8d6611744f241878c8e11744f4411d87ee117456b40fd8bbe117445c403b80761c7a078c72308ba233206cc72108ba22aa060c17506b102960c68d0c8147030413a827317ed025e1d8844880cb1064381402588ae0092018c66b02390096051845d01e203f404b858b00ca11dc06c80a30ec61ad401283ad060e1114224803108d20a740708bcb10da1ee4196836b014903666ef8024812f03f404b802508ba0364051809703f61e8207ec0fd00cb0194078c0f1002607f407ec0a308ba118c23940f1814603f411840a3812e009405180f104fa07b2078c09708ba028c01280f11f161af2078c09708ba028c0da86b301e2009424286b51b7e21ac40f8713030d06d607880fd8832009206cc4190d65028e01280f108322df40dc8307014603640098465043e01042e69173240a3e746ff9003215e194424140a3804a03c420c8b7d060e08040da84170736028c2e685870efa0a4407e8b7d0026087c0208f9d1bfe0ef44878983012a0b1a10fc45d0cd21dea100c02501e210645be90cb0092105c04f40d981b2173407e40f1804a09f430e4097812e03c42ad8307031e1b2c07a857917ae23147b781d78082163400940f1804a3e2c04b80f117ae0102078c09701e2004c22e81fd0e9e2302078c09701e216342a286b70af21a5423888cf1012201c1b587ff1076032c2a886e301362e22078c58d004a1c7404b855b060e1174078857908ae11dc90b874f095a045c8bf8f3506420c9c7658cf31d2d025e22e81a5012e32bc3844097804a025c0098f8b071216fc06bc1fb0f3d025e08d8f8b004901f604b8012804b117403e80d7034a075c82a875d034a01f406b81d70dfa068c22e85bf08e61d3c1c490f7008200943d084250d6e15e487e80ca83af01f406b801303fa117400981a50e8a0e243a6874f0b063fe442585da823b1eb4065411b83fa0e2206bc1d70026081c0d281d7002601f438a86fd01ae010406c858522a219a408d874281af1bf40eb801300fa0c1c22e811d01ea035c10088c50e120b6c3cf40d78b9a161c6ff837701ad080622e832b043d047603e81a303ae004c1b88307047e04740d687df08ae080428481ed084a23942c3902d0736424208ec23f00fa068c22e86b30e36090408e84570c0d)))) (q (q (q (ReplayFast.packedGroup 6 0x4c578411b8026234a088c01311a9043e00989d6821b004c2ea410b80262bd2083c0130b91040e00985a681ff004c2cc40f980261652077c0130aed035e0098aaa8187004c26040bd802612d205bc3f3047101f6159804280df01bc03e408b9dc610dc775401180220f1c65f406f80de10e421b8ebe80e301c4594403189ee1e9a016c01306fe0dc42604029813a1e9c0204025847609d40bf401d9bca38241e98e6a8027004c22e84630ab21c0c2c88695003a109c0ec86bf0026117439585c30f4a21d40188180803b0094009846300521194228861c802711940458013003a117406b802d0026109406580ef06fa19ac22b85a1008621443f280b701ea064205bc0cb06fa117405b858302da07a43618072816f117437486eb0d521a5403981e8805b00b407c84e10026007422e80ff018602dc24586a50e8a170c2bd8bb0805b022c009802508ba00b42678425065900b607c80bd013a02c43d38383020600b4020825d020e0b1c19f4107868615aa081d0031262040c85682a682070274058856c81f303e407fc013003a046a07cc365003a009422e80b708ea0e0c06580f90d4a151400985830186007422e874f20861ffc41e91be81f302dc1b280bd0f4e02c404e82cb05aa01ec33080130b06030c00e845d0e9e1bac42287832426052a06bc1fd086102f622e801d016e122c87b8700816f07f4009408b840e004a032c5790a8a154441b87ff09fa20f4409804080b7010c154819e8077034c0f2402d8f4e0274090401380260c840eb845d005a1c1c105845d003a1c045e086f301ae0f1422e8064805b004c0eb90f70349004e00e802508ba022c23a84ef09ca004c34a803b013200b201dc1e10179004e00e808b0026119406880d308ba009427284ef003a11d401d90f70f4e048411f802f0f6200b2009c01308ca0c74065866b02c603841b2845d004a139427790f70d2a1e9c02d8201224e15142bc81210dd613f4815883a80b71e9c02d8315013a072c020408b88ca115c02182a9012203d404540918962111a045c4570086007422e87ed08a2117c23481df046e0692016c1fb099d007600e808b021602dc0d28465054a009422e802d01a6024401d82ef01f2133c0c181f108ba0094277846501a602e40d280e1020e053410085790a8a088c3d3812109fa20d207cc5cf03e203fc0a6878481230c94082823d163a05a40178359020500b600e810b08ca00b4192810502cd00b600e808b021611940488167058a0c140098235058200b2048c02500760074045810b016e119415284570086024405d8097046a00bc07f81d081231194174831d0196117401284ef09b602dc0d280f9002e095c0878163200a024408684ce821f119418e80cb06ca117401284ef01c2041c0a982010af2070c33087f50d52236c19540f9804a00ec22e81d105de0c3407081070cfa11a41008543083502de23280f901a202dc157821c8217022c00e846503ae0c840858325021e034414f410f803a022c23281d70642042c192823d021e04140e8410f864a034c25f81928217009422e84ef0402042c8a086a911b60872085c201004a11740ed841a8117043c0458f950439022e00e808b03ae171c33483210aea1a3c012845d0215043e00e808b03ae171c33483210aea1a3c012845d020a042e27782010a8a13fc14084e309c9022e04581a48207021c0df408b803a1194152802508ba022c82981f501c2041408380ff01f200ec2778201005e034c11a810b002601ec081809082170c740a98c2f019646dc2bc81c281171a3c00e8465004a1174234814901160c9420d84b30439022e347846902920074012845d0116042c0b4408b8d1e11a40a4801d004a11740458167021704140f7841b0cfa0872045c01d08ca0344069814d0cbe074200ec46508ba007410386990116042c22e8025099e0d5c28b410b840e061c22e87a702f602c44f686b281170074152845d0b0a09dc04582070d32196c0c386a10186138c38b85c10d7206344ea875b0aa6077c2cd408b86ae087200ec45d003a009427780c30b0606b404582010a8a410c3fe8fff0836115c049c7df0085022e21281ad205a0074065832d05ea022c058866d00fe24fc1a8408b803a0bd419681ad205a117401284ef0076173c0f8908f022242b43c2401d835a042c0458603003a085c10d861121de1a7405d408b835a042c69685cf06ce065403c801701261e1203cc589035a042c1d3802f021e0ce4045823f00f10d9e21280cb00fe19b41be81ad021624fc1c5835199d207846b3804721dd0c0e2aa873c856b0aa40214277804a117413b42a7866a02ea152c45704fb09f40214277840e133a10ec457008506560d6810b004e08743d881cf032a43bc08780e8843b06b40858093011643bc1d381f1005e0b0409842118896010a101cd170db63442100c0250425047623c811c83ef08ec02041ed860208920f4c5c9004a012a084c3250212059a0eec63905a906f647782a483730d041d241a3a42e010a0cbc0b321dd06260b981c907ba065a08ec1bd004a0a9c23a40fd889e010a03ec4430085016e04e86790595010e03e80430f4e016c0d1404381fa010c08e81b9241221443fc8188823b19a403e805b023a08742c082b5127e03d47b24189843a217c2d1411d8cd201f408e8321043a06240f641b5809a) (ReplayFast.packedGroup 6 0x10a002c02905b601e40028335014200a41c183250032400c03180cb02da455c0e190ad01d5018e00c81d4800b00642b780fd014201e41c183250032400c06580e705f206dc002811b1b41001600c8079064a0e0c05080fd00c6032c07382eb06c612ec091800500fe1e9c0bd412380c6028403c80e705d60d8c257804309760e0c00c80cb01fa400c17c81b7160a37347af8ec91ec20edc21d81910f5e3c8c2268fd103120b3470140e780f20e0c00c80cb01fa02840738125024636b41328267000a2c146e641259aa609941338005160a35f2091c079024a0c92073c079003203f41929003052e3682031c0fd014201e41c183250032400c031836305da0bac0738135160a0014091826510a9048e6d681231aa504d60db8dcd024a178a031c07901fa0e0c19280192006039c0318da10cd6046e72e893f04922d22031c0fd014201e41c183250032018c49f8249000a09945a48dac80c701e4199866b0142006407e830709c23d8474a8dcd1d92192c03183b70f5e406412783ef0235039e073807881fb01e41928585003203f2050c079064a006419d83390142161419f8141174e04d20a0c0790676006419280a10b0a0cfc2bf85bb03b504d60ed82050359028603c8331067200a41c18325003204d417c8141014209240fb82c0828301e409a82f906620ce41c180190282010c0fb86330caa0de400c807906720cc409a82f90282010c0fb8383036619da0fbcd0508723b2c76486cf1d9906ce12a81b3004e06fa0a0c07906620ce422341358052400c03c833101d744ac05d402980f20e0c19280192006014c026802906760cc405d8135000a03ac06541358b0a03f619f816c81d7153c3358dcd024635f2014d00300f20e0c014866100a613848db80bb055203f410b402980f20e0c19280192006032c02681c30b0a00a40b640798032400c09a80eb00f201340a0882a80f3006403c8fea81d7006409a80eb04c224fc14040eb826a09848ef801900f23fac801801b01d6014c026830503ee45fa09ac01900f2400c00d825d0432164c00c8079026a0b74140c2ad02f504d609a825d06b600640e282f32006006403c83f084bb04d400c8079207e400c1b087eb03ef0064801830505fa0bcc1a58118836719540fb414180a6013417e8347023104d600c9003019604d415382f3050a071209ad00300320bf41a38283023305040b240798c7218cc0e2401984ba0464159801905760adc80181b300f2010c123882b068204d2123c33d08c104d641581a1066e10e4136407984c20acc03c81348367400c00c82bb056e0a040d981a100f209841488247080e06fa0d9c019056e0aec08c9003050211a4159807903ae0a4412381b3055202ec47f8362836720ac1308043087210dc13682eb037e06cc24e428184c201e400c8291048e0a02160c4470085097608c82b30032075c073825c82330acc03c801905760a4415b8247200604641608043026b0aa409a41198566400c1c181188583032c33581bf080e06cc3c381a106c210e421b82ed1d750af60d983df1e6d0ace00c807903ae02c411d820d039f043c3cf88c5031906c646d80428273030c35b814a823318e489683f080f300640eb82bb05220adc12390030232032c03c832d04ea20aa03cc019056e091c03c81cf03622c3c08c80cb09c2046e335821700ce04e44cd85aa80f3006408c80cb03ae0a44270805721da1c4433587cb22aa085c08d825d00ce01e42d541198032075c80181190706006c12e812b8c721a7208cc01903ae02c415d8291056e400c21281a5056608cc87684b9084604ac09b805722aa41e45ae8afd022e43bc08c8d2b1a4e1b3c69442b3834a1794248838c80e30bbc03842a7833e0a9689682fc84db0af465b826d1c5d0a7e07982fc85031e1c0df42758f0e472a12ed00302fb0c140cf8053032d055e21281a4803309d41b285752006138416d8053009a015c00c8321063a0c940ab80cb0cda097434a86eb107a1ffc2a885450296116416e88250c3218e413b401985b6014c13a83650aea400c270801901960cb4336807f040e2e9441f86eb0d1e1a5405d8107055203f200cc2db00a609d41b285752006138414086f7003202ec3478669201e2e8200cc63d0dee0e0c00c836509c219a4807886b100220fc43086eb15363fcc39c86a9020e012c197844f0e86010c158812902f90a0613a82db00ae0d942ba9003104a0a040d2866900390a062708425082e171c334821704721a5487b91710e2a159213bcd851cce07946e94275a00609d431c830500a60b6a13ac4f700a60fc212ec66d02e2012c40b86b7071210fc587879e847b18e416e423b820e052c46280c2847308343cf42379372050c09e8ca8846b112402142238966010a10eca970085085e5cd811f1619081e28c859f0a390806785873b1e1d07f607580f483f7032c335896a83e312b402141ef8ef21dd47e88fef0bda08aa072c03f02cd004e00980e483d3004c88c41e58026443a0f0c0130829077e009878e83b7004c2404001802600020ecc0130ac1074600984fa8397004c16940d5802603520d6c0130731069600985d6832b004c26e419380262dda0c8c01308d9060e0098af88067004c0194181802628ea0b4c01305c9059e009869082c7004c23340038026000a0a6c013153d052e00986d28293)) (q (ReplayFast.packedGroup 6 0xce334809a80470fcc176801505e6004c6b280191ac614440eb401587e61a2c1768661002a008c09581988047005417883f305da00cc053802280671884330818303b207a441583d3078e0f546588ce119de05cc1ff8f8c80470fcc1768015003200f400480a900660324011879b19ca1dcc334808280670bc434583f305da198413082730cde20ac6568679068e43fc12d8322804702a40048661002a19a41f982f305e21a2c1768679185632b4065829b01e633cc19181b719da06c40c7401587e60bcc17882ed02c218841f98015015207940ec83c504c219bc04c8432802b004c1f982ed0d1604ac011803d0c4200cc6e383d5007207a43c98799014e00240079025049a00546ca804902c613246dd81ad223636e2024c04907e60bb410d82c5060e02bc6d5806d068a00bc6dd8173086e36e2019c03d07e60bcc17882ed0436055405a8f0707aa00e40f487930012003c8128069002a37c4024802f02e63b8c37783ab0262022a011cef502aa36f2009c6610aea1b54370816d00260fcc176868b05e20bcc0958eff1df6358c71c813f0c4200f401181e5045636f43cc879b04aa09347f68163000613242c081571dd1008e1ea83c71dfa0e4477040138dc21b6c009802319d6051437086db0026008c675816d1df200348018e3f0aea079c78b8661019e0d8402e834916ae208415b874b07fe06ca011c6e102da1b6c0098ef9036a004c370816d0db63be480183050aea079c029819702f638fa009c00d02da1b6c10d82eb05d2004c19b868d0046161409f832d028a04cc6bd8d91194e34a4026808d0542090405a8b2900e20b540f981b903f9008e0b6800d05d60ba400986db004635ec72c86210066054c13f8dcb1d2602a413381d880671b6c2ba866100b2340a011c00d063a05b417582e900261b6c0118d4b0066329c067805d00c217d46ab4033801a0ba417586db0046352c18e816d002609fc6ab82670195008e006831d02da0bac1748013066e1b6c01180a9006618840c181d903ca19bc13383d5078e014413f82a10482026475282bd1d15014610a82cf19ed00ce01180a9001a05b417582e900260cdc36d8e730066379c0f187790ee2014466185130cd64022028c04d00a100ce00682e90db639cc011831d02da0bac009833700ae08cc738803300a309fc711805103723faa028c0e11ca207d419382e6806705b400682eb05d2004c19b86db0cc2330c28980330ef21f1c3b8900900a20b3c29089391c8e39441f784370751008e006831d02da0bac17480130db619840118da502a60d5402880ca8047003418e816d05d60ba400986db00460f4c1ea80dd02a60d5410a80ca81bb365c1198dda804700f4310800d063a05b417582e900260cdc36d822b03d21e640538009049a070c06781630046377426484d31b91008e36d866102a60d5401180ca80271b5436d85750cc23d5c6c6830f027e188400981e503d237640048153019e080a009c3d307aa38341198f7c801b1b6c0b686d5001a004c59080b3025a3d5a009c6db0daa05b4009841d0be6400c7ab4013801a05b436a86db002617cc1558f568027003436d816d0aea198419b83970946004c6bd82e11cb20a2416480598a2607fa009c01320060c62009c74b2006004a006c16d0dc21b6c2ba81e71df2107406e83051ad2190402c83fb001a04fc27b809a81bb014c05980dc82f7022404d80cb0bea13520b6c50d09c215d433081150aea1984270850d03fe05b404d819c82af1d2c8d686c5022b027410440db9efe025606b86b50215010e04a804308b2055a04ac44f01b608141c48043012a024c3a140958196025406d804b040a04541c4827d0461036e34a85830196010c1bf866b040a113c37584c9107620fc1e7881f17a6484437e85ab0126042a04ac0430b9e081404a85750b0605b40bd81f90711025610280cb0cd6010c1bf80950d2a113c375824f085d02560218389089e093a021c20d012a061c3cf804304720dfc34a885701b60632087c63921b6075206dc6610cd203d43d380b1013a3dac02089310411025610680430cc2116c334866b0f4e032c165844f0446087415781cf01620274020808d012a0acc14b40438472113c1bf820d040a1e7c06d827d043e1a54375883b0f6e0f3c1e68187057e09240d88043021e0a7435480e10b4908e62c1823885cb01dc41042db9e4a10dc79c411985e60d3c08c42d587262ca2169c29502d50b3678e873b1e2d0b2e081806701b507be05681ee84131e9c16a417f847e05fa021c2090085025e04b80428123024402142c5886a475a15fc7cd008504c621a813080e701cc02142bb8d36010a15cc31b00850ade21a82b885670ed402142b18b2e010a060c0c100850abe24b8042855b0e84021401f803e010a154cbab00850a7e25e8042852f0ee402142918932010a140c4350c390976360804284ab10d4445424f9a5a010a124c9cd008508be117804282eb05d4021421991b2010a0fbc6f50085076e3d58042838710d436641b7886a0afa0d9c445008506b6220804283430eb402141918962010a0a0c3b1008504d622c844f04220692092c41f0219048e14f8360823718bc66640fd89920682075cc450085039e6ef804281430ff417f407f8562010a013c02701320b2a03cc9eb127e194c3d382ca80c7002c1614029855e) (ReplayFast.packedGroup 6 0x1ffc34780070092011c06980d1001a3fe42bc85570aea1604270802103fe1f6c332801b0f46084c18488eb0615008604d8089013200bc11a82c102820282006c3f305e646648d68007001a19a408d81071ef63c3c07a836f0122012a006c00707e6034c006810708b2469c8cc80210c321334026404f83ae07fa026ce4309d63bf2019c36f18f6390c45b8efc8043041c8d383f305e64664003869d21b6006c025836f06160c247218efd11d60c04275400d820e469c8cc83f3003222d4087863902e21a7486d801b00960dbc35b8f18800f1bdc00386610b42212c0068021051e058405c8049233e00ca024c0150b061a547fc4033801a001c010828f00c618c40198a09199900ce248800d000e0084147816101a6067c05982990cbe0fa41ef81d70f4e04842dc823f02ee00ba010cd01000d003600382951a01001e248919f001a00841f3800700660c740cf804902b60d841908cf30bca1a1a024c3e7000e0084006841700660c740e28665033e197c06980d107be0fa437b803f0cd21684504884b05b2011c10886c70d920124043802f02ee0aa42da874b0bd101260e2836121ce208201fc09b0f4e0d84020834905c900ce1f9845b00161a5c083815902ba3eec8d181fe801b0084003849107ce058418e83f317ba05bc006866903ae02da010c0070042124402180f901de005434a85830dee0f141f38417084a0584086810306ca1c542e58f9322e2212c331866705b24204015c73d008e1cbc3988fcf02c5008605c80070dee005402185830d2a3fe442580210e4a1c540868417092100862e18b9a800f032c00384910dee19ac2d0884b05b20f7c02381b2800f001c06580210056028c41584d3233e1794137402b87ce1242003c6f7019619ac2d08849079e008401f8469080a2f4c21583e707be001c07a8193030a130c01991ad04b1001e01f802b080a001c37b80cb0cd6168442582d90b9e09d40238190807f00ac01f804900561bdc065866b0b42212c16c802108560fa42e7900b035e011c1564049819619ac01080f51e7a012421583e707be0614037833121be0472024c02b007f1064248402b8dee032c33585a110960b640108433037e0f9c1ef802b0f4e467c01f8405008e03ac0248b5701ea3de43438d15006602040c0404983b6068c07585e719e6091c636403f8146140407a804703e100ae01080cb037e10cc1f3802b07be1bdc33585a110960b6401f80f5008e07c40d940478e66113c08386950e7900fe0c280a3081600cc06f402b881a1c7407a80a280431bdc01f8021019619ac01c8491005606fc1f7871d01ea012201cc0cb06fa00e201fc4a7039a0b8c21981bf078a0f7c1f7807b0dee032c33585a110a21ea43d3919f007e03d42f3804d0d2a3eea01fce0b1cda011c7944021804200fc0df83ef08660f7c03d86f7019619ac2d0884b10a20b643d4804901ea013434a873d009e1ccc31b81f122fd013e792843d01cd0136335810706f609e4121841307a20e22024c3df07d20f142538e0b1cda3ca48cf80479eea1e2434a8793020e40942278828807f032c248802b8dee129c04c866f0b4221443d481c703920214047807b07be106401f816106ca09e40b0866f233e00ac0bb80bb17ba00bc1928029089e074201fc085011e056432f919f02ee002c08040218dee00fc0248047094e0084110804c8043197c01081c70392012402384a707be01ac0bb802f0166467c0cf404d832e067a010c049008e027c01090ee8093129c37b8161007f0d9401cc0cb002a19ac2d086950b062d52019c331067201ba011c019008100560218106802302a40ec400980461a2c3308033009a005400486d707e60bcc176816500720b5c3cc824d05e21a2c0098661047a029468481610232095434e83a505a2131c0b1801107aa2daa01cc3f305e61a2c0098661025603ea019c033002a002413880ca80130144004809b019600e402880090112026c00a86d705e20fcc17680130cc209ac01f81551cc217d4456403f9b4e17d46cc403980a20024044809b0d1604ac00a81d70dae0fcc17982f1002639846a38e550bea039449d8e1e80131a2c028812b002a1b5c1f982f305e2004c01c8e611a8e39540278e1f001201246d0400980260bc401c801500a219bc73286d71cc2013c70f868b025639541f982f31a8e00fc1a784cd00120c4472683a50d39013e03682830be900e6337868b00a204ac00a86d707e60bcc1788155019600e472d8da71a9a03943bc901904960a0c712403980a20554337868b0256005417883f300a600e470e8d9f099a0c4c7e4824a807319bc029803900a2055400a804f08d2132c0f581f50179013e00a84cd007201440aa801507e60bcc178866100b234f449b804e80b300e400a82f107e603943bc8fed20321f0412589051c4e386c1838321127900e617883f300a2055400a82f31b52347c6cc84cd007e0024190803880130e043df87bd20320f847a080090ecd014e1908cf280a3005436b83f305e60bc4176866100a219bc0298019028e03a481b831680a70144178868b002632fc288812b1ca90146345866103ae013609581fe809300fc49d816680730c1c188893d1b3900561f982ed002a0bc40098e3b004719a40eb401587e60bcc1768013002a3594011866f03ad008e1f982f3002a0bb40118c9f0196))) (q (q (ReplayFast.packedGroup 6 0x3c0aa83ab02460b1202cc0030dfe069421286fd01ea047c227821d00a70f442d5404f8006003400e802f00520fcc18e8e3d099a047a017c02f0195012631586291cad00be00186ff0006003401785750dfa082c2c08579041202740a4402f80060074014811f06f61a3c375883f103e00bc0eb832100921bf40d284210832401c2b240498dd621143fd80490a360522024c6eb108a1fec41e8fa30b8222240b884e31c0a0704103402f80520074006800307e6001c78082ed233200ba00ec009001a000c3358669019600dc00e803d807a032a01bc6a9235a0fcc00c8005021e04e4021831d0081002600186ff006e18e486d800923320fcc176800d00061bec024804d063a032c3358ed31cd200b46c3404d8b060052024c3f30c72436c00280191ec239847668d810cd619a4056810f03b2010c11d4037800600740018037023d00be0248e5d060200ba01bc00907e60c74176800d0006013c026844f006e07fc04c82b10469013e00483f3063a032c19282ed001a000c8d6815f009e014c12c8405089e03aa029c8f30146436c0dc80fc809b000c026804f8dfe0692026c00923320fcc1768003078a013486d8f491cc23b346c08629005901361e283f3063a032c8cc82ed001a1864335802f9d9235f472e802d815a07a2004c00d00060fcc347802f05e60fc430c86390dfe013400e8009005a01440278f0080a32f6c2c081ff0136032c1bd8d670a9a3bda016c107005a35f43718e5d19263d1c64a81e90e6e1f942a580ab0bb901368d68003001a00bc1f982f307e2186400e86ff07e60bcc004804d023e013e1b786fd089e0ad406b404d9ace3c3471e856903ca3702024c45907aa041c6a48e5d0a9a395a017c02f00731bfc001402f85fa003400d8039054a00bc0248669099a3c02024c043001a056c1b080430642003426684c90356031c86d8353022d00be15282fd034a006c021865f001a075c017403985fa006c32f800d000644b42ba81a5005e00de2c08bda805f0fcc02180d101a607fc044802f089e025a016c581022a078200dc11f0005003600191ad07e61a3c33087db0c5e1a240069199234e006c01491b7199a1bfc18a81a5082e109401681e10272043408186e316a63352016c7db0d1200348d3919907e6006c014868f235a18bc3458ccd00061bfc37d91b704c20a6414283150df21bf434081d70f4e00dc01c890700920dbc676802d1d0501260258065042500e67208e6106de06542bc804a806f3eb401b822501ae0dbc5b340378f261e7401b86b70d6203c4411403781b2084c357876c805b018401b402980060076021811e801b1f6c34591b7051e0a5417e4003801a000c065801d0c5e0a3c14a83f0803b000c065800d000e00740148d89005a0a4c09e8f0e805b04dc6894029803a010c00180cb07e600a41c18293005708ec33483848053007402180f901de000c065800d07e61a3c01483f10c3200b41e28417084a043408186631f26212c16c802a805b003400e80030196001c0168283046d00b6006802905fa46b41f980070072012401682810569012600a85831e0e15a41b44039834a010c14082b5005a030c78c8e851c860ca41e38ef3035a3b9a014c00301960034003828d046d007600180cb001a0fcc003831d00720074004818b05fa1a2413d822d0612030c1ae835b020a02f41408219032208d408681d301fd007601c800301960fcc18e800d232e001c7878049034a0a0400e863b051a09ec86d8d131d4209a47bb401d85fa39ac00e8029078e3c9c0c491bb06c2094c11740498072041c00180cb07e60c74006822d082e0fc408686390e2a2e6c89d803d8136013a01cc00301960fcc18e800d000e00e42668f0e80730fcc18e800905fa008e116802188b20692001c00d07e6001c0108015020e0dec011803d05ee0bb43358e6b1b1200e4001403d87e635b4787844f000600243ba818b1d6e3fbc2fe80ad037900e63bc8fd1007a113c22c922b03de3b52011c261236d008613091b704c200341f9868f00420d941be837b01aa008c07f872d0e7a216c20480490295008e13083f32422212c16c8047056a01cc344818a8043001c13083f3004600e40d28021037e4844335884b1e1e0b64176804703e203aa010c00701ea0082024c321021100e61e284328047008c13083f30d1e001c01c92110cd6214478787e505ee1bac18f85810131008e13091ad07e6001c03a80230b9e00e43358f0f1ef60c9407a82590e3a037a011c26107e610cc0df866b080a0ffc7878f3b1e4e0bb421b80ea804319ac7bd400d8042041c00a844f00190086010883d101246648d680230b02013408d8048809b02e4347858120460fcc1798b9b00860c840a881490bde151438581130d520c0c08580d706be1ccc0c84049800e19a47b140238046012401088091096469c1f982f3233202e4347800700361a7431c804d0aea075c05880431736052c2a283030e660aec05e920b0b52413a026c1ff215a0134130809b0506160c74d8e631d9e37440938f4a804701243d380211096469c1f982f3233246b4003804d0082030c011891921b6027405881dc80831e9c021845903ae026c0d2804106c2105c11f825e80470c24185840521f6097c03b802302fd013690880ca8093008442586610b4100868cc865f234e0fcc17980b905b2) (ReplayFast.packedGroup 6 0x367c083d507ae39cc16f8e108017002c021800500061984000800700221a4c34a820b0dfa2c34270844f001e0034025836f1c86116427581a5127e105c212801a8023002c0218005000600040038459089e069401d9157001e067c006801101ea2d147c08f7f0dfa0252008c001000a113c021800d033e11640d28003000e07dc00882cd044e004c00f40118002113c22c81a5000e07dc0cf8005008600340018011069a038c00984c91ddd00460008005089e010c006800308b2069401d9157000e004430c80131e2a3be47898e3f0df21bf426c820f008a035c3c986b10d5a208a009c36f01aa012c06b90f704a10046000844f034611640d2800703ee00140cf807f060a02cc021800d0006197c00f812903fa164c32981ad07da05e4008836f029a41fc06b40119e2a43b437e8052801f002c02180030002001c31a828f1662032c49f867706f6075c32982cd00f2009c07a81a30f15002e00280030cc2000400381070d2a00240d282810dfe3e0478a85a101ea212c7d18b9b0b8616741e98e710c6a0a3c598848d05720352004c3c50002041c34a8005000619840038b9b023e085c2e185a110963e8c16c859d008e1cf40b1872f0fae3f443e38045232239c41ed8f2a800b000c00080070586116c34b800501960dcc004811f1e290026000845b0d2e001c004811f1f01002600080030586001449f839705a61a5c22a845b000e03d40eb825d023e0a2c2f58f6922ce2c840a7856f03c1001614782950015000e00184e10012001422d8216800b002400280030002001c00c805f0022001c00080090006006402f900312d600140cf817d038a080436f8e671ee60f540d2841701ea00fc3a58fbb1e72131c0834009800a000c00080070012400c00c800f033e05f40e2801309a21cec72f83d5034a105c334803e801f0a4c18e8383008600aa004c00500061384161845b082e043438a87cb1735001600180010196400c00282c300160e5c22a866b019a2f7403e812c800b000c80180cb0002001c00c8005038a0674100837b01aa041c12386951d3a098c7334005819619ac00080030032001419280092006032c003896b1cce3dcc31583d5034a005468782651d3a005c1ff840505b6003a00bc2572396096400b85fb006100560a9815904ed003e00c8007034203d41f681a303e2015c14f8175055203ac06081bb21ce33ca004c0090db61b4400380032006003c0008695020e0014065873b08b23ddc0d28015063e44047f287c90832432a00ac15302b237540b48d88801f1cec73540098002001c004819d00a90026065866b1ebd001680180cb002a01340be869502d60cb400c80051cbe3d7c12382671d2d000e0018b9b0012003c065828d050e000c08386950002001c08f8f591e2a346427181ff0286075a007c0010006001c00740098002000c00380090196003e0838695023e19ac7b9400980062e6c13080010006041c34a80070b22047c7ac8c991ce2139c27484e30b8600241e28417084a043408187151f26069c40f822910a61fc440088610f3213f4023873d049a08242ec8163018a075a004c1070d2a047c0d283d31c1e41fc092819a8007000400380030012003c021845b063a098437e801d0046009433486cf0dba026c0198f1906c2091c02540258086116c18e8f0f026a0dbc02540239eb239c47b98669116d007622d8043089e43dc00680430136116c18e80410f4e009200dc5c30dfa116c02182310f3e41fc6598179089e21241f6800d0f2e0e7c473804a801f002400380010006190c22d804301960dec37e866b24223d4c735896b1e1e3dcc428862501ea116422783250d2a1f940d28755009613ac0fb876902e20c840768f630da23dda006c32500b5002600380030012003422c81a507da0004227800703f60ac407a80930b5d0026004800d80060004021845b063a067c1308007089e0ad406b836f007a19a41004009800e000422c844f034a0f740fd80f5043a16ba001c00300120f94010400980860004003800901960dec22d86fd0cd63dcc0d4844f0d2a0ba401a81cb1da9002622d80228007116c00080070046116c065866b06f608044b582e901ea113c12485ae8003006c02180090aea000431d90db07e6400c17b82f1001a000c34786ff034a08b41ed80cb0cd60dec4198ef71d623b9437580f5087620fc0eb81a3103e401c0ef400980020fcc17b800d0072069411680cb20060bec00186fd0cd62e6c313804300a23c02000c00f0c721a7434582a70052003c31c869d0d160fcc00486a9000a006400e800d000646b48cc832d005a00041ea802e800338bc6a48001015a368c0a98999198203dc710402f865a032c354862b005e357401b8d270ade0a8a01bc153133232941328d54805f07940f480ad0c46054c4cc826c805b0fcc00486a9001e0014014832d233218e434e868b0032007400680031cba3b246be80390c5600b2014c00f0c72002400682dd006d0046026831c801f00a41f9802f063a0984001800d003a012400486a9000e1bfc37e86f9034a105c212804f03da1e74007839f023e04442b28421089e0fe4121895906c21ab406b8291056a11f2007c00d0006007401786ff000e09841f9804f03da1e4c8128fef0df200a418e8049001201647848f111e521f0c76b82f31b1600440ec8dd7014e)) (q (ReplayFast.packedGroup 3 0x140048043064a000c14a86610002001c0088695089e3e0439b86fd002a06fc0ed80d70842042c2e58012802b3e0437e893f072a477c0658419013244740978ea704ca39cc31a8b310276036a008c00f001600140048043064a000c14a80cb0cc20004003804b0022005420c911d04620914755873b1d4d00560df879f03b6172c3a1872d002711ec3c64011889e0022007c009089e00240058003052a03d40028001000e003c00883db05d208d2008c93f008600441ee821d0026039c0df401382f2106403380be8023075c1f682b1013216c4013400f872a477c07a863320061fac0fe82c720f202ec3a981ad07d9) (q (ReplayFast.packedGroup 1 0x140d28009020e1a5400680050012041c34a8281034a000c005829501960d94330852701ea068c37f92110d5221443f286e480130084002c00f0016) (ReplayFast.packedGroup 0 0x380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30659 : (runProg 6 (evenMask 217) (s30659,get4 s30659 0) p30659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h62 h78 h92 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u62 (R u60 (R u56 Z3275 56) 60) 62)
  have good : Claims4 f s30659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z782 16),Z4939,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u92 Z1389 92),Z5533,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u113 Z2509 113),(R Z7271 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z161,Z3996,Z161,Z161⟩,⟨Z1022,(R (R Z5080 u78 78) u102 102),Z1022,Z1022⟩,⟨Z1584,Z5773,Z1584,Z1584⟩,⟨Z2681,Z7508,Z2681,Z2681⟩⟩,⟨⟨Z332,Z4426,Z332,Z332⟩,⟨(R Z1145 u94 94),Z5198,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1807,Z6863,Z1807,Z1807⟩,⟨(R u60 Z2962 60),Z7673,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z471,Z4786,Z471,Z471⟩,⟨Z1222,Z5363,Z1222,Z1222⟩,⟨(R u56 Z2061 56),Z7024,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3388,(R Z7851 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z898,Z4965,Z898,Z898⟩,⟨(R u92 Z1450 92),(R Z5576 u106 106),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u49 Z2526 49),Z7406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z190,Z4120,Z190,Z190⟩,⟨Z1064,(R Z5104 u78 78),Z1064,Z1064⟩,⟨Z1605,Z6724,Z1605,Z1605⟩,⟨(R (R Z2783 u102 102) u120 120),Z7559,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z353,Z4563,Z353,Z353⟩,⟨Z1162,(R Z5229 u106 106),Z1162,Z1162⟩,⟨Z1866,Z6888,Z1866,Z1866⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7711 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4813,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1255,Z5419,Z1255,Z1255⟩,⟨(R u43 Z2213 43),Z7076,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z5003,Z934,Z934⟩,⟨Z1503,(R (R Z5626 u102 102) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2558 113),Z7431,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,(R Z4152 u78 78),Z261,Z261⟩,⟨Z1095,(R Z5128 u78 78),Z1095,Z1095⟩,⟨Z1621,Z6788,Z1621,Z1621⟩,⟨Z2831,Z7608,Z2831,Z2831⟩⟩,⟨⟨Z369,(R Z4733 u78 78),Z369,Z369⟩,⟨Z1183,(R Z5271 u106 106),Z1183,Z1183⟩,⟨Z1888,Z6934,Z1888,Z1888⟩,⟨(R Z3232 u64 64),Z7815,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4852,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1305,Z5454,Z1305,Z1305⟩,⟨(R u43 Z2244 43),Z7113,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R Z5060 u78 78),Z989,Z989⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5708,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨Z2628,Z7476,Z2628,Z2628⟩⟩,⟨⟨Z300,(R Z4224 u102 102),Z300,Z300⟩,⟨(R u30 Z1112 30),(R Z5156 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1731,Z6818,Z1731,Z1731⟩,⟨(R u56 Z2859 56),Z7636,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4757 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1199,Z5327,Z1199,Z1199⟩,⟨Z2018,(R Z6970 u64 64),Z2018,Z2018⟩,⟨Z3321,Z7834,Z3321,Z3321⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R Z4912 u78 78),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1341,(R Z5487 u102 102),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7172 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z789 16),Z4943,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u92 Z1393 92),Z5541,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u113 Z2513 113),Z7285,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z174,Z4048,Z174,Z174⟩,⟨Z1027,(R Z5088 u78 78),Z1027,Z1027⟩,⟨Z1589,(R Z5806 u106 106),Z1589,Z1589⟩,⟨(R u113 Z2708 113),Z7517,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z336,Z4474,Z336,Z336⟩,⟨Z1149,Z5208,Z1149,Z1149⟩,⟨(R u107 Z1827 107),Z6871,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7677 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z477,(R Z4793 u106 106),Z477,Z477⟩,⟨Z1232,(R Z5367 u106 106),Z1232,Z1232⟩,⟨Z2082,Z7029,Z2082,Z2082⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z4973 u106 106),Z907,Z907⟩,⟨(R u92 Z1460 92),(R Z5592 u106 106),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u49 Z2530 49),Z7411,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4134 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1070,(R Z5108 u78 78),Z1070,Z1070⟩,⟨Z1609,Z6729,Z1609,Z1609⟩,⟨Z2787,Z7564,Z2787,Z2787⟩⟩,⟨⟨Z357,Z4588,Z357,Z357⟩,⟨Z1166,(R Z5241 u106 106),Z1166,Z1166⟩,⟨Z1874,Z6897,Z1874,Z1874⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7726 u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4825,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1276,(R Z5423 u102 102),Z1276,Z1276⟩,⟨(R u43 Z2222 43),(R Z7081 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5012,Z958,Z958⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),(R Z5642 u106 106),(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨(R u49 Z2579 49),Z7442,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z268,(R (R Z4158 u78 78) u102 102),Z268,Z268⟩,⟨Z1099,(R (R Z5132 u78 78) u106 106),Z1099,Z1099⟩,⟨(R u30 (R u16 Z1628 16) 30),(R Z6792 u64 64),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨(R Z2836 u120 120),Z7618,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4738,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1187,(R (R Z5286 u102 102) u106 106),Z1187,Z1187⟩,⟨Z1949,Z6941,Z1949,Z1949⟩,⟨Z3242,Z7820,Z3242,Z3242⟩⟩,⟨⟨(R u92 Z605 92),(R Z4862 u106 106),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u30 Z1313 30),Z5463,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2251 43),Z7148,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R Z5064 u78 78),Z995,Z995⟩,⟨Z1572,Z5716,Z1572,Z1572⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7480,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z314,Z4274,Z314,Z314⟩,⟨Z1122,(R Z5164 u78 78),Z1122,Z1122⟩,⟨Z1749,Z6824,Z1749,Z1749⟩,⟨(R (R u56 Z2865 56) u64 64),Z7660,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4761 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1207,(R Z5332 u102 102),Z1207,Z1207⟩,⟨Z2032,Z6978,Z2032,Z2032⟩,⟨Z3325,Z7838,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z730 16),(R Z4920 u78 78),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u92 Z1349 92),Z5510,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z7200,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4953,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1398,(R Z5545 u106 106),Z1398,Z1398⟩,⟨(R u113 Z2517 113),(R Z7289 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z4082,Z180,Z180⟩,⟨Z1031,(R Z5092 u78 78),Z1031,Z1031⟩,⟨Z1593,(R Z6489 u64 64),Z1593,Z1593⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7545 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z344,Z4514,Z344,Z344⟩,⟨Z1153,(R Z5214 u102 102),Z1153,Z1153⟩,⟨Z1853,Z6875,Z1853,Z1853⟩,⟨Z2999,(R Z7681 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z484,Z4801,Z484,Z484⟩,⟨Z1241,Z5375,Z1241,Z1241⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7033 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3769,Z35,Z35⟩,⟨Z922,Z4981,Z922,Z922⟩,⟨(R (R u92 Z1464 92) u124 124),Z5607,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u113 Z2550 113),Z7419,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4138 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1077,(R Z5116 u78 78),Z1077,Z1077⟩,⟨Z1613,Z6752,Z1613,Z1613⟩,⟨(R u56 Z2794 56),Z7573,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u16 Z361 16),Z4620,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1175,(R Z5252 u106 106),Z1175,Z1175⟩,⟨Z1878,Z6905,Z1878,Z1878⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7798,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4832 u106 106),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1286,Z5433,Z1286,Z1286⟩,⟨(R u107 Z2228 107),Z7101,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z968,Z5020,Z968,Z968⟩,⟨(R u30 Z1525 30),(R Z5664 u102 102),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2603 113),Z7464,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z276,(R (R Z4165 u78 78) u106 106),Z276,Z276⟩,⟨(R u30 Z1104 30),(R (R Z5140 u78 78) u102 102),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u92 Z1658 92),Z6798,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u56 Z2843 56),Z7623,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z383,(R Z4745 u106 106),Z383,Z383⟩,⟨Z1191,Z5313,Z1191,Z1191⟩,⟨(R Z1964 u46 46),Z6947,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7824,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4904 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1317,(R Z5467 u106 106),Z1317,Z1317⟩,⟨(R u107 Z2277 107),Z7161,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3976,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,(R Z5072 u78 78),Z1002,Z1002⟩,⟨Z1576,(R Z5753 u102 102),Z1576,Z1576⟩,⟨Z2664,Z7484,Z2664,Z2664⟩⟩,⟨⟨Z320,(R Z4338 u102 102),Z320,Z320⟩,⟨Z1128,(R (R Z5172 u78 78) u106 106),Z1128,Z1128⟩,⟨Z1773,(R Z6828 u64 64),Z1773,Z1773⟩,⟨(R u113 Z2928 113),Z7664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1211 56),Z5342,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2047 u111 111),Z7011,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3353,Z7843,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z4924,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1371,Z5521,Z1371,Z1371⟩,⟨(R u49 Z2495 49),Z7232,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4957,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1442 92),(R Z5553 u106 106),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2522,Z7399,Z2522,Z2522⟩⟩,⟨⟨Z185,Z4096,Z185,Z185⟩,⟨(R u92 Z1035 92),(R (R Z5096 u78 78) u106 106),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1601,Z6695,Z1601,Z1601⟩,⟨(R u56 Z2750 56),Z7554,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z349,Z4552,Z349,Z349⟩,⟨Z1157,Z5222,Z1157,Z1157⟩,⟨Z1860,Z6879,Z1860,Z1860⟩,⟨(R u107 Z3037 107),Z7685,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4805 u102 102),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1250 u120 120),(R Z5384 u106 106),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2176 u46 46),Z7068,(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z4992,Z930,Z930⟩,⟨(R u30 Z1468 30),(R Z5611 u106 106),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u113 Z2554 113),Z7427,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,(R Z4146 u78 78),Z247,Z247⟩,⟨Z1090,(R Z5120 u78 78),Z1090,Z1090⟩,⟨Z1617,Z6781,Z1617,Z1617⟩,⟨Z2807,(R Z7577 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z365,(R Z4648 u102 102),Z365,Z365⟩,⟨Z1179,Z5267,Z1179,Z1179⟩,⟨Z1884,Z6915,Z1884,Z1884⟩,⟨(R u62 (R u30 Z3167 30) 62),Z7808,(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4843 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1299,Z5443,Z1299,Z1299⟩,⟨(R u107 Z2239 107),Z7107,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z984,(R Z5046 u106 106),Z984,Z984⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R Z5681 u102 102) u106 106),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u113 Z2613 113),Z7470,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4188 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1108,(R Z5148 u78 78),Z1108,Z1108⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6803,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2850 56),Z7628,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z391,(R Z4753 u78 78),Z391,Z391⟩,⟨Z1195,Z5318,Z1195,Z1195⟩,⟨(R Z1969 u46 46),Z6959,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z3317,Z7828,Z3317,Z3317⟩⟩,⟨⟨(R u30 (R u16 Z674 16) 30),(R Z4908 u78 78),(R u30 (R u16 Z674 16) 30),(R u30 (R u16 Z674 16) 30)⟩,⟨Z1327,(R Z5475 u106 106),Z1327,Z1327⟩,⟨(R u45 Z2309 45),Z7167,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3602⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,⟨(R Z1014 u28 28),(R Z5076 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1580,(R Z5761 u102 102),Z1580,Z1580⟩,⟨(R Z2677 u120 120),Z7499,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z328,Z4382,Z328,Z328⟩,⟨Z1137,Z5194,Z1137,Z1137⟩,⟨(R Z1781 u106 106),Z6837,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7669,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z459,(R Z4778 u106 106),Z459,Z459⟩,⟨Z1218,Z5352,Z1218,Z1218⟩,⟨(R u56 Z2052 56),Z7017,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3375,(R Z7847 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4931 u106 106),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R Z1384 u28 28),Z5525,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2505 49),Z7236,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z783 16),Z4940,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1390 92),(R Z5534 u102 102),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u113 Z2510 113),Z7278,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z164,Z4012,Z164,Z164⟩,⟨(R u92 Z1023 92),(R Z5081 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1585,(R Z5778 u106 106),Z1585,Z1585⟩,⟨(R u49 Z2682 49),Z7509,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z333,Z4430,Z333,Z333⟩,⟨(R Z1146 u94 94),Z5199,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z1815 107),Z6865,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u62 Z2965 62),Z7674,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,Z4787,Z472,Z472⟩,⟨Z1228,Z5364,Z1228,Z1228⟩,⟨(R u56 Z2065 56),(R Z7026 u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3397,(R Z7852 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,Z4966,Z904,Z904⟩,⟨(R u92 Z1451 92),Z5587,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u49 Z2527 49),Z7407,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,(R Z4124 u78 78),Z192,Z192⟩,⟨Z1065,(R Z5105 u78 78),Z1065,Z1065⟩,⟨Z1606,Z6725,Z1606,Z1606⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7560 u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z354,Z4564,Z354,Z354⟩,⟨Z1163,Z5236,Z1163,Z1163⟩,⟨Z1867,Z6889,Z1867,Z1867⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7718,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z512,Z4815,Z512,Z512⟩,⟨Z1258,Z5420,Z1258,Z1258⟩,⟨(R u43 Z2214 43),Z7077,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R Z5004 u102 102),Z936,Z936⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5631 u102 102),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨Z2574,Z7432,Z2574,Z2574⟩⟩,⟨⟨Z262,(R Z4153 u78 78),Z262,Z262⟩,⟨Z1096,(R Z5129 u78 78),Z1096,Z1096⟩,⟨Z1624,Z6789,Z1624,Z1624⟩,⟨Z2833,Z7610,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z370 16),Z4735,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨Z1889,Z6935,Z1889,Z1889⟩,⟨(R Z3234 u64 64),(R Z7816 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4853 u106 106),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1306,Z5455,Z1306,Z1306⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7114,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R Z5061 u78 78),Z990,Z990⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z5709 u102 102),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7477,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z308,Z4228,Z308,Z308⟩,⟨(R u30 Z1113 30),(R (R Z5157 u78 78) u102 102),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1742,Z6821,Z1742,Z1742⟩,⟨(R (R u56 Z2861 56) u64 64),Z7637,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4758 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1200,Z5328,Z1200,Z1200⟩,⟨Z2020,Z6975,Z2020,Z2020⟩,⟨Z3322,Z7835,Z3322,Z3322⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4913 u78 78) u102 102),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1342,(R Z5488 u106 106),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7191,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z791 16),(R Z4946 u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1394 92),Z5542,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2514 113),(R Z7286 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,(R Z4052 u78 78),Z176,Z176⟩,⟨Z1028,(R Z5089 u78 78),Z1028,Z1028⟩,⟨Z1590,(R (R Z5817 u102 102) u106 106),Z1590,Z1590⟩,⟨(R u113 Z2714 113),Z7518,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4488,Z340,Z340⟩,⟨Z1150,Z5209,Z1150,Z1150⟩,⟨Z1837,Z6872,Z1837,Z1837⟩,⟨(R (R Z2996 u106 106) u124 124),Z7678,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z478,Z4798,Z478,Z478⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨(R u112 Z2084 112),(R Z7030 u64 64),(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z4978,Z908,Z908⟩,⟨(R (R u92 Z1461 92) u124 124),Z5597,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u49 Z2531 49),Z7415,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4135 u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1071,(R (R Z5109 u78 78) u106 106),Z1071,Z1071⟩,⟨Z1610,(R Z6730 u64 64),Z1610,Z1610⟩,⟨(R u56 Z2790 56),(R Z7566 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4592 u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1168,Z5246,Z1168,Z1168⟩,⟨Z1875,Z6898,Z1875,Z1875⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7728,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4826,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1279,(R Z5425 u106 106),Z1279,Z1279⟩,⟨(R u43 Z2223 43),Z7083,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z959,(R Z5013 u102 102),Z959,Z959⟩,⟨(R (R Z1518 u77 77) u125 125),Z5653,(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,⟨(R u49 Z2588 49),(R Z7443 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z271,(R (R Z4160 u78 78) u102 102),Z271,Z271⟩,⟨(R u30 Z1100 30),(R Z5137 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u16 Z1633 16),Z6793,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2837 u120 120),Z7619,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z376,Z4739,Z376,Z376⟩,⟨Z1188,(R Z5291 u102 102),Z1188,Z1188⟩,⟨Z1950,Z6942,Z1950,Z1950⟩,⟨Z3246,Z7821,Z3246,Z3246⟩⟩,⟨⟨(R u92 Z607 92),Z4867,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u30 Z1314 30),Z5464,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7154,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z996,(R (R Z5065 u78 78) u102 102),Z996,Z996⟩,⟨Z1573,(R (R Z5726 u102 102) u106 106),Z1573,Z1573⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7481,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z315,Z4280,Z315,Z315⟩,⟨Z1124,(R (R Z5165 u78 78) u102 102),Z1124,Z1124⟩,⟨Z1754,Z6825,Z1754,Z1754⟩,⟨(R (R u56 Z2866 56) u64 64),Z7661,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4762 u78 78) u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1208 56),(R Z5334 u106 106),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2043 u101 101) u111 111),Z6979,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z3327,(R Z7839 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u16 Z732 16),Z4921,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1353,Z5511,Z1353,Z1353⟩,⟨(R u49 Z2490 49),(R Z7201 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4954,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1412,Z5550,Z1412,Z1412⟩,⟨(R u113 Z2518 113),(R Z7291 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z4083,Z182,Z182⟩,⟨(R u92 Z1032 92),(R Z5093 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1594,Z6653,Z1594,Z1594⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7548,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z346,Z4516,Z346,Z346⟩,⟨Z1154,Z5215,Z1154,Z1154⟩,⟨Z1856,Z6876,Z1856,Z1856⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7682,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z488,Z4802,Z488,Z488⟩,⟨Z1244,(R Z5376 u106 106),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7036 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,(R Z4985 u106 106),Z925,Z925⟩,⟨(R (R u92 Z1465 92) u124 124),Z5608,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u113 Z2551 113),Z7420,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4139 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R Z5117 u78 78),Z1082,Z1082⟩,⟨Z1614,Z6758,Z1614,Z1614⟩,⟨(R u56 Z2795 56),Z7574,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4624 u102 102),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1176,Z5257,Z1176,Z1176⟩,⟨Z1879,Z6910,Z1879,Z1879⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7803,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4837,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1287,(R Z5435 u102 102),Z1287,Z1287⟩,⟨(R u107 Z2229 107),Z7102,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R Z5023 u106 106),Z970,Z970⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5665,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u113 Z2604 113),(R Z7467 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,(R (R Z4166 u78 78) u106 106),Z285,Z285⟩,⟨Z1105,(R Z5141 u78 78),Z1105,Z1105⟩,⟨Z1660,Z6800,Z1660,Z1660⟩,⟨(R u56 Z2844 56),Z7624,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z385,Z4750,Z385,Z385⟩,⟨Z1192,Z5315,Z1192,Z1192⟩,⟨(R Z1965 u46 46),Z6953,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7825,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4905 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1324 30),Z5472,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2304 45),Z7163,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3977 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z5073 u78 78),Z1005,Z1005⟩,⟨Z1577,Z5754,Z1577,Z1577⟩,⟨Z2670,(R Z7485 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z321,(R Z4339 u102 102),Z321,Z321⟩,⟨Z1131,(R Z5177 u78 78),Z1131,Z1131⟩,⟨(R (R Z1778 u102 102) u106 106),Z6833,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R u113 Z2934 113),Z7665,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4771,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1214 56),Z5343,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2048 u101 101) u111 111),Z7012,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z3357,Z7844,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z4925,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R Z1381 u28 28),Z5522,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2499 49),Z7233,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4958 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1444 92),(R (R Z5560 u102 102) u106 106),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u49 Z2523 49),Z7403,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,(R Z4100 u106 106),Z186,Z186⟩,⟨Z1038,(R Z5101 u78 78),Z1038,Z1038⟩,⟨Z1602,(R Z6697 u64 64),Z1602,Z1602⟩,⟨(R u62 Z2754 62),Z7555,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z350,Z4556,Z350,Z350⟩,⟨Z1159,Z5223,Z1159,Z1159⟩,⟨Z1862,(R Z6880 u64 64),Z1862,Z1862⟩,⟨(R u107 Z3042 107),(R Z7686 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4806,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R Z1252 u120 120),(R (R Z5391 u102 102) u106 106),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2177 u46 46),Z7069,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,(R Z4996 u106 106),Z931,Z931⟩,⟨(R u30 Z1471 30),Z5616,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u113 Z2555 113),Z7428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,(R Z4148 u78 78),Z255,Z255⟩,⟨Z1091,(R (R Z5121 u78 78) u106 106),Z1091,Z1091⟩,⟨Z1618,Z6782,Z1618,Z1618⟩,⟨Z2827,Z7583,Z2827,Z2827⟩⟩,⟨⟨Z366,(R Z4652 u106 106),Z366,Z366⟩,⟨Z1180,Z5268,Z1180,Z1180⟩,⟨Z1885,(R Z6916 u64 64),Z1885,Z1885⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7810,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4848,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1301,Z5444,Z1301,Z1301⟩,⟨(R u107 Z2240 107),Z7110,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3545⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨Z985,(R Z5057 u78 78),Z985,Z985⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z5686 u102 102),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u113 Z2614 113),Z7471,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4212,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u30 Z1109 30),(R (R Z5149 u78 78) u102 102),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u56 Z2852 56),(R Z7629 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z392,(R Z4754 u78 78),Z392,Z392⟩,⟨Z1196,(R Z5319 u102 102),Z1196,Z1196⟩,⟨Z1996,Z6963,Z1996,Z1996⟩,⟨Z3318,(R Z7829 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u30 Z679 30),(R Z4909 u78 78),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u92 Z1335 92),Z5480,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2311 45),Z7168,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3606⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,⟨(R u92 Z1017 92),(R Z5077 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1581,(R (R Z5762 u102 102) u106 106),Z1581,Z1581⟩,⟨(R Z2678 u124 124),Z7504,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z329,Z4383,Z329,Z329⟩,⟨Z1140,Z5195,Z1140,Z1140⟩,⟨(R (R Z1782 u102 102) u106 106),Z6856,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7670,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z463,Z4783,Z463,Z463⟩,⟨(R u56 Z1219 56),Z5353,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2053,Z7018,Z2053,Z2053⟩,⟨Z3378,(R Z7848 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z778 16),Z4936,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1385 u28 28),(R Z5526 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2506 113),(R Z7237 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z785 16),Z4941,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1391 92),Z5535,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2511 113),Z7281,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,(R Z4020 u102 102),Z172,Z172⟩,⟨(R u92 Z1024 92),(R (R Z5082 u78 78) u106 106),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1587,(R (R Z5790 u102 102) u106 106),Z1587,Z1587⟩,⟨(R u49 Z2688 49),Z7510,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z334,(R Z4440 u102 102),Z334,Z334⟩,⟨(R Z1147 u94 94),(R Z5202 u106 106),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z1818 107),Z6869,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7675,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z474,Z4788,Z474,Z474⟩,⟨Z1229,(R Z5365 u102 102),Z1229,Z1229⟩,⟨(R u56 Z2068 56),Z7027,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4968,Z905,Z905⟩,⟨(R u92 Z1453 92),Z5588,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u49 Z2528 49),Z7408,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,(R Z4126 u78 78),Z193,Z193⟩,⟨Z1067,(R Z5106 u78 78),Z1067,Z1067⟩,⟨Z1607,Z6726,Z1607,Z1607⟩,⟨(R (R Z2785 u102 102) u126 126),Z7562,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4566 u106 106),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1164,Z5237,Z1164,Z1164⟩,⟨Z1869,Z6895,Z1869,Z1869⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7723,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4816,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1261,Z5421,Z1261,Z1261⟩,⟨(R u43 Z2216 43),Z7078,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,(R Z5006 u106 106),Z941,Z941⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R Z5632 u106 106),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨Z2575,(R Z7433 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z263,(R Z4155 u78 78),Z263,Z263⟩,⟨(R u30 Z1097 30),(R (R Z5130 u78 78) u102 102),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1625,Z6790,Z1625,Z1625⟩,⟨(R Z2834 u120 120),(R Z7611 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z371 16),Z4736,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1185,(R Z5279 u106 106),Z1185,Z1185⟩,⟨(R u45 Z1892 45),Z6938,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z3235 u64 64),(R Z7817 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z594 92),Z4858,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1307,(R Z5456 u102 102),Z1307,Z1307⟩,⟨(R u43 Z2246 43),Z7115,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R Z5062 u78 78),Z992,Z992⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5710,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u60 Z2637 60),(R Z7478 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z309,(R Z4232 u106 106),Z309,Z309⟩,⟨Z1114,(R Z5158 u78 78),Z1114,Z1114⟩,⟨Z1743,Z6822,Z1743,Z1743⟩,⟨(R (R u56 Z2862 56) u64 64),Z7638,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z402,(R Z4759 u78 78),Z402,Z402⟩,⟨Z1201,Z5330,Z1201,Z1201⟩,⟨Z2021,Z6976,Z2021,Z2021⟩,⟨Z3323,(R Z7836 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z724,(R Z4914 u78 78),Z724,Z724⟩,⟨(R u92 Z1347 92),(R Z5498 u106 106),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u112 (R u110 Z2475 110) 112),Z7197,(R u112 (R u110 Z2475 110) 112),(R u112 (R u110 Z2475 110) 112)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z794 16),Z4951,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u92 Z1395 92),(R Z5543 u102 102),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2515 113),Z7287,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z4080,Z177,Z177⟩,⟨(R u92 Z1029 92),(R Z5090 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1591,(R (R Z5827 u102 102) u106 106),Z1591,Z1591⟩,⟨(R u113 Z2720 113),Z7541,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,(R Z4492 u106 106),Z341,Z341⟩,⟨Z1151,Z5212,Z1151,Z1151⟩,⟨Z1849,(R Z6873 u64 64),Z1849,Z1849⟩,⟨(R (R Z2997 u106 106) u126 126),Z7679,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z480,Z4799,Z480,Z480⟩,⟨Z1238,Z5373,Z1238,Z1238⟩,⟨(R u112 Z2093 112),Z7031,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4979,Z920,Z920⟩,⟨(R (R u92 Z1462 92) u124 124),Z5598,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u49 Z2532 49),Z7417,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4136 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1072,(R Z5114 u78 78),Z1072,Z1072⟩,⟨Z1611,Z6736,Z1611,Z1611⟩,⟨(R u56 Z2791 56),Z7570,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z359,Z4596,Z359,Z359⟩,⟨Z1172,Z5247,Z1172,Z1172⟩,⟨Z1876,Z6902,Z1876,Z1876⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7729 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4827,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1281,Z5430,Z1281,Z1281⟩,⟨(R u43 Z2224 43),Z7089,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,Z5014,Z960,Z960⟩,⟨(R u30 Z1520 30),Z5662,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2591 49),Z7462,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z272,(R Z4163 u78 78),Z272,Z272⟩,⟨Z1102,(R Z5138 u78 78),Z1102,Z1102⟩,⟨(R u30 (R u16 Z1639 16) 30),Z6794,(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R Z2838 u120 120),Z7620,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z380,Z4740,Z380,Z380⟩,⟨Z1189,(R Z5292 u106 106),Z1189,Z1189⟩,⟨Z1956,Z6943,Z1956,Z1956⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7822 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4883 u106 106),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1315,(R Z5465 u102 102),Z1315,Z1315⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7158,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R Z5066 u78 78),Z999,Z999⟩,⟨Z1574,(R Z5732 u106 106),Z1574,Z1574⟩,⟨(R u56 Z2647 56),(R Z7482 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z317,Z4332,Z317,Z317⟩,⟨Z1125,(R (R (R Z5166 u78 78) u102 102) u106 106),Z1125,Z1125⟩,⟨Z1755,Z6826,Z1755,Z1755⟩,⟨Z2893,Z7662,Z2893,Z2893⟩⟩,⟨⟨Z406,(R Z4767 u78 78),Z406,Z406⟩,⟨Z1209,Z5339,Z1209,Z1209⟩,⟨(R (R Z2044 u101 101) u111 111),Z6980,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z3328,Z7840,Z3328,Z3328⟩⟩,⟨⟨Z750,Z4922,Z750,Z750⟩,⟨(R Z1358 u94 94),(R Z5515 u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u49 Z2491 49),Z7203,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4955,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1440 92),(R Z5551 u102 102),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2519 113),(R Z7292 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z183,Z4084,Z183,Z183⟩,⟨(R u92 Z1033 92),(R (R Z5094 u78 78) u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1599,Z6655,Z1599,Z1599⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7552,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z347,Z4528,Z347,Z347⟩,⟨Z1155,(R Z5216 u106 106),Z1155,Z1155⟩,⟨Z1858,(R Z6877 u64 64),Z1858,Z1858⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7683,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z499,Z4803,Z499,Z499⟩,⟨Z1248,Z5381,Z1248,Z1248⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7041,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4990,Z926,Z926⟩,⟨Z1466,(R Z5609 u102 102),Z1466,Z1466⟩,⟨(R u113 Z2552 113),(R Z7422 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4142 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,(R Z5118 u78 78),Z1083,Z1083⟩,⟨Z1615,Z6779,Z1615,Z1615⟩,⟨(R u56 Z2796 56),Z7575,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z363,(R (R Z4626 u102 102) u106 106),Z363,Z363⟩,⟨Z1177,Z5258,Z1177,Z1177⟩,⟨Z1880,Z6912,Z1880,Z1880⟩,⟨(R u45 Z3121 45),Z7804,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4838,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1292,(R Z5437 u106 106),Z1292,Z1292⟩,⟨(R u107 Z2230 107),Z7103,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R (R Z5030 u102 102) u106 106),Z980,Z980⟩,⟨(R u62 (R u30 Z1528 30) 62),(R Z5666 u106 106),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u113 Z2605 113),Z7468,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4167 u78 78) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1106 30),(R (R Z5142 u78 78) u106 106),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u92 Z1669 92),Z6801,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u56 Z2846 56),Z7625,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z386,(R Z4751 u78 78),Z386,Z386⟩,⟨Z1193,Z5316,Z1193,Z1193⟩,⟨(R Z1967 u46 46),Z6954,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u112 Z3300 112),(R Z7826 u64 64),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4906 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1325 30),(R Z5473 u102 102),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2306 45),Z7165,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3979 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R Z5074 u78 78),Z1008,Z1008⟩,⟨Z1578,(R Z5755 u106 106),Z1578,Z1578⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7488 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z323,(R Z4340 u102 102),Z323,Z323⟩,⟨Z1133,(R (R Z5182 u78 78) u106 106),Z1133,Z1133⟩,⟨(R (R Z1779 u102 102) u106 106),Z6834,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R (R Z2942 u105 105) u125 125),Z7667,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z4773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1216 56),(R Z5346 u106 106),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2049,(R Z7015 u64 64),Z2049,Z2049⟩,⟨Z3372,(R Z7845 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z4926,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R Z1382 u28 28),Z5523,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2500 49),Z7234,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4959,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1445 92),(R Z5565 u102 102),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2524 49),Z7404,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,Z4117,Z187,Z187⟩,⟨Z1042,(R Z5102 u78 78),Z1042,Z1042⟩,⟨Z1603,Z6713,Z1603,Z1603⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7557,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z351,(R Z4558 u102 102),Z351,Z351⟩,⟨Z1160,Z5224,Z1160,Z1160⟩,⟨Z1863,(R Z6883 u64 64),Z1863,Z1863⟩,⟨(R u107 Z3044 107),(R Z7687 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4807 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1253 u120 120),(R Z5407 u106 106),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2178 u46 46),Z7074,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5001,Z932,Z932⟩,⟨(R u30 Z1473 30),(R Z5619 u106 106),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u113 Z2556 113),Z7429,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,(R Z4149 u78 78),Z256,Z256⟩,⟨Z1093,(R Z5126 u78 78),Z1093,Z1093⟩,⟨Z1619,Z6785,Z1619,Z1619⟩,⟨Z2828,Z7584,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z367 16),Z4672,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1181,(R Z5269 u102 102),Z1181,Z1181⟩,⟨Z1886,Z6932,Z1886,Z1886⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R Z7811 u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨Z559,Z4849,Z559,Z559⟩,⟨Z1302,Z5445,Z1302,Z1302⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7111,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z986,(R Z5058 u78 78),Z986,Z986⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z5687 u106 106),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u113 Z2616 113),Z7474,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4216,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u30 Z1110 30),(R Z5150 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6812,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2853 56),Z7630,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z395,(R Z4755 u78 78),Z395,Z395⟩,⟨Z1197,(R Z5321 u106 106),Z1197,Z1197⟩,⟨Z2006,Z6966,Z2006,Z2006⟩,⟨Z3319,(R Z7831 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z682 16),(R Z4910 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1336 92),(R Z5481 u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7169 u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3608⟩⟩,⟨⟨⟨Z159,Z3988,Z159,Z159⟩,⟨(R u92 Z1020 92),(R Z5078 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1582,(R Z5767 u102 102),Z1582,Z1582⟩,⟨(R (R Z2679 u120 120) u124 124),Z7506,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z330,Z4384,Z330,Z330⟩,⟨(R Z1142 u94 94),Z5196,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1784,Z6857,Z1784,Z1784⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7671,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z466,Z4784,Z466,Z466⟩,⟨(R u56 Z1220 56),(R Z5357 u106 106),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),Z7022,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3382,Z7849,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z779 16),Z4937,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u92 Z1387 92),Z5531,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u113 Z2507 113),Z7246,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z788 16),Z4942,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u92 Z1392 92),(R Z5536 u106 106),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u113 Z2512 113),Z7284,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,(R Z4028 u106 106),Z173,Z173⟩,⟨(R u92 Z1026 92),(R Z5087 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1588,(R Z5796 u106 106),Z1588,Z1588⟩,⟨(R u49 Z2694 49),(R Z7511 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z335,Z4444,Z335,Z335⟩,⟨Z1148,Z5207,Z1148,Z1148⟩,⟨(R u107 Z1819 107),Z6870,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7676,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z475,Z4789,Z475,Z475⟩,⟨Z1230,Z5366,Z1230,Z1230⟩,⟨(R u112 Z2080 112),Z7028,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,Z4969,Z906,Z906⟩,⟨(R u92 Z1456 92),(R Z5590 u102 102),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u49 Z2529 49),(R Z7410 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,(R Z4128 u78 78),Z194,Z194⟩,⟨Z1068,(R (R Z5107 u78 78) u102 102),Z1068,Z1068⟩,⟨Z1608,Z6727,Z1608,Z1608⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7563 u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z356,(R Z4568 u106 106),Z356,Z356⟩,⟨Z1165,(R Z5239 u102 102),Z1165,Z1165⟩,⟨Z1870,Z6896,Z1870,Z1870⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7725,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4820 u106 106),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1275,Z5422,Z1275,Z1275⟩,⟨(R u43 Z2217 43),Z7079,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z957,Z5011,Z957,Z957⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),Z5637,(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨(R u49 Z2576 49),Z7440,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,(R Z4156 u78 78),Z267,Z267⟩,⟨Z1098,(R Z5131 u78 78),Z1098,Z1098⟩,⟨(R u30 Z1627 30),Z6791,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2835 u120 120),Z7613,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z372,Z4737,Z372,Z372⟩,⟨Z1186,Z5284,Z1186,Z1186⟩,⟨(R u45 Z1899 45),Z6940,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z3236 u64 64),Z7818,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u92 Z599 92),Z4859,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u30 Z1312 30),Z5457,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7116,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,(R Z5063 u78 78),Z993,Z993⟩,⟨(R u30 Z1540 30),(R Z5711 u106 106),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7479,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z310,Z4252,Z310,Z310⟩,⟨(R u30 Z1115 30),(R (R Z5159 u78 78) u106 106),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1748,Z6823,Z1748,Z1748⟩,⟨(R (R u56 Z2864 56) u64 64),Z7641,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4760 u78 78) u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1206,Z5331,Z1206,Z1206⟩,⟨Z2028,Z6977,Z2028,Z2028⟩,⟨Z3324,Z7837,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z727 16),(R (R Z4915 u78 78) u106 106),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u92 Z1348 92),Z5509,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u112 Z2478 112),Z7198,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4952,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1397,Z5544,Z1397,Z1397⟩,⟨(R u113 Z2516 113),Z7288,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z4081,Z178,Z178⟩,⟨(R u92 Z1030 92),(R Z5091 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1592,(R Z5842 u106 106),Z1592,Z1592⟩,⟨Z2734,Z7544,Z2734,Z2734⟩⟩,⟨⟨Z343,Z4512,Z343,Z343⟩,⟨Z1152,Z5213,Z1152,Z1152⟩,⟨Z1850,Z6874,Z1850,Z1850⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7680,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z483,Z4800,Z483,Z483⟩,⟨Z1239,(R Z5374 u102 102),Z1239,Z1239⟩,⟨(R (R Z2098 u102 102) u120 120),Z7032,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,Z4980,Z921,Z921⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5602 u106 106),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u113 Z2549 113),Z7418,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4137 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,(R Z5115 u78 78),Z1076,Z1076⟩,⟨Z1612,Z6742,Z1612,Z1612⟩,⟨(R u56 Z2793 56),Z7572,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z360,(R Z4600 u106 106),Z360,Z360⟩,⟨Z1173,Z5248,Z1173,Z1173⟩,⟨Z1877,Z6903,Z1877,Z1877⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7797,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4828,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1283,Z5432,Z1283,Z1283⟩,⟨(R u43 Z2225 43),Z7093,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R Z5015 u106 106),Z962,Z962⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5663,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u113 Z2602 113),Z7463,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z273,(R Z4164 u78 78),Z273,Z273⟩,⟨(R u30 Z1103 30),(R Z5139 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u92 Z1656 92),Z6795,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u56 Z2841 56),Z7621,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z382,Z4741,Z382,Z382⟩,⟨Z1190,(R Z5302 u106 106),Z1190,Z1190⟩,⟨Z1962,(R Z6945 u64 64),Z1962,Z1962⟩,⟨(R (R Z3260 u111 111) u125 125),Z7823,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4893 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1316,Z5466,Z1316,Z1316⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7159,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,(R (R Z5067 u78 78) u106 106),Z1001,Z1001⟩,⟨Z1575,(R Z5742 u106 106),Z1575,Z1575⟩,⟨(R u60 Z2648 60),Z7483,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z318,(R Z4337 u102 102),Z318,Z318⟩,⟨Z1127,(R (R Z5171 u78 78) u102 102),Z1127,Z1127⟩,⟨Z1756,Z6827,Z1756,Z1756⟩,⟨(R u49 Z2902 49),Z7663,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4768,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1210 56),Z5341,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2046 u101 101) u111 111),Z6987,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z3337,(R Z7841 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z767,Z4923,Z767,Z767⟩,⟨Z1360,Z5520,Z1360,Z1360⟩,⟨(R u49 Z2492 49),(R Z7226 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4956,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1441 92),Z5552,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u113 Z2521 113),Z7398,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,(R Z4092 u102 102),Z184,Z184⟩,⟨Z1034,(R Z5095 u78 78),Z1034,Z1034⟩,⟨Z1600,(R Z6685 u64 64),Z1600,Z1600⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7553,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z348,(R Z4532 u106 106),Z348,Z348⟩,⟨Z1156,Z5221,Z1156,Z1156⟩,⟨Z1859,Z6878,Z1859,Z1859⟩,⟨(R u43 Z3018 43),(R Z7684 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z506 u78 78),Z4804,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1249 u120 120),(R Z5382 u102 102),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2175,Z7049,Z2175,Z2175⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,Z4991,Z929,Z929⟩,⟨(R u30 Z1467 30),Z5610,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u113 Z2553 113),Z7426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z4144 u78 78),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1089,(R (R Z5119 u78 78) u102 102),Z1089,Z1089⟩,⟨Z1616,Z6780,Z1616,Z1616⟩,⟨(R u56 Z2797 56),Z7576,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4628 u102 102) u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1178,(R Z5262 u106 106),Z1178,Z1178⟩,⟨Z1882,Z6913,Z1882,Z1882⟩,⟨(R u62 (R u30 Z3165 30) 62),Z7805,(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4839,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1293,Z5442,Z1293,Z1293⟩,⟨(R u107 Z2238 107),Z7104,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,(R Z5036 u106 106),Z983,Z983⟩,⟨(R u62 (R u30 Z1529 30) 62),Z5671,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u113 Z2612 113),Z7469,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4168 u78 78) u106 106),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1107,(R Z5147 u78 78),Z1107,Z1107⟩,⟨(R (R Z1675 u80 80) u94 94),Z6802,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u56 Z2847 56),(R Z7626 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z389,(R Z4752 u78 78),Z389,Z389⟩,⟨Z1194,Z5317,Z1194,Z1194⟩,⟨(R Z1968 u46 46),Z6955,(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7827,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4907 u78 78),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u30 Z1326 30),Z5474,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2307 45),(R Z7166 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1010 u28 28),(R Z5075 u78 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1579,Z5760,Z1579,Z1579⟩,⟨(R (R Z2676 u120 120) u124 124),Z7496,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z326,Z4371,Z326,Z326⟩,⟨Z1134,Z5193,Z1134,Z1134⟩,⟨(R Z1780 u102 102),Z6835,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2946,Z7668,Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4774,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R u56 Z1217 56),Z5351,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2050,Z7016,Z2050,Z2050⟩,⟨Z3373,Z7846,Z3373,Z3373⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4927,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1383 u28 28),(R Z5524 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2502 49),Z7235,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z4960 u106 106),Z883,Z883⟩,⟨(R u92 Z1447 92),(R Z5566 u106 106),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u49 Z2525 49),Z7405,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z4119,Z188,Z188⟩,⟨Z1063,(R Z5103 u78 78),Z1063,Z1063⟩,⟨Z1604,Z6719,Z1604,Z1604⟩,⟨(R (R Z2782 u120 120) u126 126),Z7558,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z352,(R Z4560 u102 102),Z352,Z352⟩,⟨Z1161,Z5225,Z1161,Z1161⟩,⟨Z1864,Z6886,Z1864,Z1864⟩,⟨(R Z3047 u124 124),Z7708,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4812,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1254,Z5418,Z1254,Z1254⟩,⟨(R u43 Z2212 43),Z7075,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z5002,Z933,Z933⟩,⟨Z1477,Z5624,Z1477,Z1477⟩,⟨(R u113 Z2557 113),Z7430,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z257,(R Z4151 u78 78),Z257,Z257⟩,⟨Z1094,(R Z5127 u78 78),Z1094,Z1094⟩,⟨Z1620,Z6787,Z1620,Z1620⟩,⟨Z2830,(R Z7587 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z368 16),(R Z4692 u106 106),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1182,Z5270,Z1182,Z1182⟩,⟨Z1887,Z6933,Z1887,Z1887⟩,⟨Z3211,Z7813,Z3211,Z3211⟩⟩,⟨⟨Z565,(R Z4851 u102 102),Z565,Z565⟩,⟨Z1304,Z5453,Z1304,Z1304⟩,⟨Z2242,Z7112,Z2242,Z2242⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,(R Z5059 u78 78),Z988,Z988⟩,⟨(R u30 Z1536 30),(R Z5697 u106 106),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u113 Z2617 113),Z7475,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4220,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1111,(R (R Z5151 u78 78) u106 106),Z1111,Z1111⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6813,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2856 56),(R Z7632 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z398,(R Z4756 u78 78),Z398,Z398⟩,⟨Z1198,Z5326,Z1198,Z1198⟩,⟨Z2017,Z6967,Z2017,Z2017⟩,⟨Z3320,Z7833,Z3320,Z3320⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(R Z4911 u78 78),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R u92 Z1337 92),(R (R Z5482 u102 102) u106 106),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7170,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3609⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,⟨Z1021,(R Z5079 u78 78),Z1021,Z1021⟩,⟨Z1583,(R Z5768 u106 106),Z1583,Z1583⟩,⟨(R (R Z2680 u120 120) u124 124),Z7507,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z331,Z4420,Z331,Z331⟩,⟨(R Z1143 u94 94),Z5197,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z1789 43),Z6858,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7672 u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z469,Z4785,Z469,Z469⟩,⟨(R u56 Z1221 56),Z5362,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),Z7023,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3385,(R Z7850 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z780 16),Z4938,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1388 92),Z5532,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u113 Z2508 113),(R Z7247 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30659 ok30659)
