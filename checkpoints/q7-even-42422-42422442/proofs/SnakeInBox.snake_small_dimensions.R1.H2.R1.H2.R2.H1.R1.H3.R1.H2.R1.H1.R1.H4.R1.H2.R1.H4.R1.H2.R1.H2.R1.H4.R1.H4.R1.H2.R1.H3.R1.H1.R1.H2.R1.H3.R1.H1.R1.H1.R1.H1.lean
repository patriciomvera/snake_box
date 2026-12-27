import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 8707908115977032499214) (lf 57349)) (node (lf 57727649128457) (lf 136352529055820) (lf 936849882932019256) (lf 57727649128457)) (node (lf 141300197744825) (lf 9298239963929923944478) (lf 141300197744825) (lf 141300197744825)) (node (lf 1597603) (lf 8855446074954330406990) (lf 1597603) (lf 1597603))) (node (node (lf 92919001391241) (lf 3326259) (lf 129754318340146) (lf 92919001391241)) (node (lf 96768634470564) (lf 100065222426678) (lf 8781713156148537688168) (lf 96768634470564)) (node (lf 1663051) (lf 105564659515436) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 738665108095467528) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220755) (lf 3195245) (lf 8560081973902582349860) (lf 1220755)) (node (lf 16443138213) (lf 819738698689396760) (lf 16443138213) (lf 16443138213)) (node (lf 64327135043605) (lf 864791189114060854) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 8707745983091911983112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302559) (lf 1080971123556745246) (lf 7010591503803715354666) (lf 1302559)) (node (lf 16711622809) (lf 7084306415907579953182) (lf 16711622809) (lf 16711622809)) (node (lf 1827037) (lf 138550948364346) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 1044936275599491084) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 96768029491236) (lf 7158066364012550996100)) (node (lf 128105521225897) (lf 1117015865977405536) (lf 1153051259327840312) (lf 128105521225897)) (node (lf 55531042086981) (lf 9297978760649094119464) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 138552693194836) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3506497) (lf 16375513148) (lf 11476885643)) (node (lf 61026049810471) (lf 1008916277358231624) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 9150666019036560490540) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 104462731952136) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3691241495) (lf 3408249) (lf 8781505953182282924068) (lf 3691241495)) (node (lf 93696104730989123407855654) (lf 9297978751853001097240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 1116992771199696950) (lf 974919) (lf 974919)) (node (lf 132507057660081) (lf 1062927584632881164) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1368227) (lf 1135014320024813612) (lf 8707800044979138199594) (lf 1368227)) (node (lf 105015911276715) (lf 1116979577059917854) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 9150539929242110165056) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302006923448) (lf 936856480001851404) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 127554489745446) (lf 13221798021)) (node (lf 129205167022219) (lf 837753103238774808) (lf 140751447654460) (lf 129205167022219)) (node (lf 1646665) (lf 105564391079976) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 129756532932620) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3408207) (lf 130855843250256) (lf 87420906365063)) (node (lf 11216124826914795126824) (lf 14228258900) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8781650092016033906830) (lf 1008911876090232878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 1153011673687425032) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573011789929414664) (lf 136352529055779) (lf 1153055656032239652) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 105563317338136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 9298276005921082507318) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 765702099425329164) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368103) (lf 1008906383028650038) (lf 1044931877553012784) (lf 1368103)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 13422395464) (lf 1827023) (lf 1827023)) (node (lf 14020088513050138345532) (lf 90169483231246) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 97868346441776) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 900812294115098664) (lf 1153052359242137662) (lf 59926403964941)) (node (lf 128107132035271) (lf 9298167911833444024360) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 950356289404665892) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 936845489248256136) (lf 3375457) (lf 7674593222366639472676) (lf 936845489248256136)) (node (lf 1080969475564830864) (lf 9297870665461944008728) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709085573265) (lf 1080987063388209198) (lf 123709085573265) (lf 123709085573265)) (node (lf 1080995317913796814) (lf 8781442887394336833544) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3959676955) (lf 1597584) (lf 140748628918310) (lf 3959676955)) (node (lf 11511308769138242404392) (lf 8265096191712208519192) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711950553) (lf 1135009369000869946) (lf 16711950553) (lf 16711950553)) (node (lf 16443547861) (lf 140748628738060) (lf 16443547861) (lf 16443547861))) (node (node (lf 22542605918217) (lf 1116999922857476160) (lf 8781695110963702595632) (lf 22542605918217)) (node (lf 105565935583414) (lf 1080950779504328734) (lf 105565935583414) (lf 105565935583414)) (node (lf 942115) (lf 1080977167783411788) (lf 942115) (lf 942115)) (node (lf 141304224686273) (lf 8707655914397899292686) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 1153052356020912142) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1008919579315667022) (lf 140749836877880) (lf 92919941079177)) (node (lf 1153027620231119024) (lf 138549069316126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852597349) (lf 9150666037728258162766) (lf 7852597349) (lf 7852597349))) (node (node (lf 6198790635083801870468) (lf 3277113) (lf 107764488110136) (lf 6198790635083801870468)) (node (lf 129754184655012) (lf 12214992950) (lf 1153055660595642472) (lf 129754184655012)) (node (lf 13893197963) (lf 9150485875051465343020) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 936823494652559368) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 3285391) (lf 1153019372147982372) (lf 14295441557)) (node (lf 16443187349) (lf 1080947480969199640) (lf 16443187349) (lf 16443187349)) (node (lf 102762974708232082422267924) (lf 9150449851752004452406) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363565) (lf 8707908112678497615880) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572064459407374) (lf 13087522846) (lf 936842186350624810) (lf 86441664369572064459407374)) (node (lf 9150449853405433495704) (lf 8264898036627138740254) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1810587) (lf 109964048269376) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 104457765879820) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 107763145932836) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 15033172003) (lf 1062953972912341052) (lf 8560081976655523119240)) (node (lf 97926681115943859833552900) (lf 837761894768394280) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 138553498501216) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206988890263601156) (lf 3227973) (lf 127556100358206) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 13422952520) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 837769590141796398) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 129751499767816) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282175639) (lf 3506553) (lf 8707745998485074772004) (lf 12282175639)) (node (lf 105015777091763) (lf 837753098675372056) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777875) (lf 8265069186607118663734) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 11408850956) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10773096719422698307588) (lf 102259078152238) (lf 1153051258388316202) (lf 10773096719422698307588)) (node (lf 855786745484361882) (lf 7084369466302363254814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 9298167925027583557696) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 1044949469739221004) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 96768432144426) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 954846693550620696) (lf 140753058463804) (lf 8633913990596238000266)) (node (lf 57729259986953) (lf 927833887450169384) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 14966620196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955783) (lf 3391829) (lf 130857453863016) (lf 113810124955783)) (node (lf 97318390276241) (lf 15033565280) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843434573) (lf 1080973869248479278) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152620) (lf 7010510420318724866056) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573028832560971784) (lf 107213927612460) (lf 8560081975002093977638) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 9150485864056349065240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 864793388137316410) (lf 5973385241) (lf 5973385241)) (node (lf 13724936101522781798484) (lf 855774093314916364) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88859811120685952352403462) (lf 900827140340645946) (lf 8707718983484380266544) (lf 88859811120685952352403462)) (node (lf 35738356211759) (lf 864777994974527518) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517712) (lf 8265096218100487585864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719085) (lf 104463134605326) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 79791760605869319544422404) (lf 3244331) (lf 107763951239216) (lf 79791760605869319544422404)) (node (lf 33538393350157) (lf 1116985076229275688) (lf 1153049061109858372) (lf 33538393350157)) (node (lf 114912455598217) (lf 131952670539816) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 950373881590972452) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3490145) (lf 6494019616045590200356) (lf 1204243)) (node (lf 11289920813158002606098) (lf 6862945483724127797272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178546321) (lf 16107044910) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 1153022668803866632) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 954870333587488792) (lf 8560226090190170095654) (lf 1532059)) (node (lf 16711622839) (lf 116558433779736) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 8265096210403906191418) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 855777391849848844) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727649128487) (lf 927851487487967304) (lf 1153051258790969392) (lf 57727649128487)) (node (lf 105015844192414) (lf 8265069173412979130398) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990885) (lf 1080980466318344268) (lf 1990885) (lf 1990885)) (node (lf 141303956119745) (lf 1153022669206519822) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 129752305074196) (lf 1335429)) (node (lf 101716168335497) (lf 1008922871206674499) (lf 8781505964177399201848) (lf 101716168335497)) (node (lf 1597507) (lf 864783491727212584) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 9150593983432754987092) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399556) (lf 3244349) (lf 134152767569976) (lf 7379454317793767399556)) (node (lf 61026184060971) (lf 1135009370343440442) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710789) (lf 11543347244) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 639585917903945736) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408773) (lf 3482023) (lf 1153022670682914852) (lf 14295408773)) (node (lf 134152768077972) (lf 6863008534118911098904) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406036) (lf 8265042165009354391606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 9003074032256896827400) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999903581552459926) (lf 1080971124227833896) (lf 7231979454286396899370) (lf 999903581552459926)) (node (lf 34638710399003) (lf 92369580261406) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728715) (lf 1080969471202000960) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 129749620326412) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 130852890460196) (lf 2483200005)) (node (lf 1400875) (lf 1135039060579942512) (lf 1044942872669356092) (lf 1400875)) (node (lf 1026937276495052932) (lf 9297996775047603634216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 1728524) (lf 7047274567) (lf 7047274567))) (node (node (lf 1207006484530044932) (lf 3408201) (lf 17181425726) (lf 1207006484530044932)) (node (lf 35737416622121) (lf 136349106503756) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929432590) (lf 1135007169977434158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 6125057697579801018376) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282224791) (lf 3375485) (lf 8781587017975575740452) (lf 12282224791)) (node (lf 101717107859607) (lf 9150422813661565763608) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 9298113876334496874550) (lf 1777815) (lf 1777815)) (node (lf 9445818463007429755056) (lf 12751192076) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10773348923200854310916) (lf 138551552344110) (lf 7010591507102250238000) (lf 10773348923200854310916)) (node (lf 1126002723126591642) (lf 8264961087021922041886) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 131954281152576) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 1062977062656868364) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 104465013653546) (lf 10134560903)) (node (lf 33538393350187) (lf 10201727000) (lf 140753863868476) (lf 33538393350187)) (node (lf 57729796874249) (lf 1116985074618302504) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 679996) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764486) (lf 3539285) (lf 17181802604) (lf 927828394321764486)) (node (lf 132503030833297) (lf 16644178040) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 138546787221550) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 7010528434717234380808) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 13087408204) (lf 8560118003799113007142) (lf 972861642219094152)) (node (lf 66524816023607) (lf 1080947480969445400) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 105565599039546) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028069) (lf 1071946878649925644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 819747502366670982) (lf 1135009369000722467) (lf 8707746005082144538672) (lf 819747502366670982)) (node (lf 34638576148511) (lf 9150449838557864919070) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345441489) (lf 123158724870216) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153060609606975708) (lf 17181032462) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 92919001325703) (lf 3178801) (lf 130853695766576) (lf 92919001325703)) (node (lf 59927477723173) (lf 927836090902626348) (lf 8707908152260916215888) (lf 59927477723173)) (node (lf 119311039013001) (lf 837764092583591980) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835670185) (lf 950363987328352312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7748434236364146507923) (lf 3260771) (lf 7674611236765148987428) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 8855193843688383250456) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898670224) (lf 7084387493895012302902) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856913489) (lf 1044909887320457224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 1116999920173121560) (lf 1153051258119880742) (lf 12550627475)) (node (lf 101717107875993) (lf 9150666008041444212760) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 9150593969139103825978) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 828759092217905164) (lf 16712130791) (lf 16712130791))) (node (node (lf 31339370061861) (lf 1135017070347386952) (lf 1062947375842558002) (lf 31339370061861)) (node (lf 35738356228145) (lf 8265096195010743402526) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 1135030259721961548) (lf 1990887) (lf 1990887)) (node (lf 1157563659344150720) (lf 1062927584633257998) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1153049057888632852) (lf 1597575)) (node (lf 128104984289445) (lf 1135023667417153620) (lf 1153035866164822072) (lf 128104984289445)) (node (lf 1630403) (lf 11274666024) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9298239993616737894484) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3375425) (lf 13959299132) (lf 2885804043)) (node (lf 34637904994319) (lf 12886081600) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 116559775957036) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 93467615510536) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080579607) (lf 3309941) (lf 1062939679261163556) (lf 2080579607)) (node (lf 31339772796967) (lf 7600878297068635340824) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 109963377180726) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 9529573388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 319523) (lf 107213926809644) (lf 1153025969620500522) (lf 319523)) (node (lf 67624059232307) (lf 837756396002197534) (lf 67624059232307) (lf 67624059232307)) (node (lf 1663131) (lf 9150512907644345892928) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812360920) (lf 1044939574134423564) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11074084997) (lf 3473689) (lf 101166210285606) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 16644595832) (lf 1044949469739221052) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 7600923341861002149928) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 116010288283660) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879698046982) (lf 3375437) (lf 134153572876356) (lf 9961448981879698046982)) (node (lf 62125695672361) (lf 1080977169931173966) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297862) (lf 1008908577555300398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 7010501413119470108680) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301641) (lf 3473789) (lf 8781713118765142343716) (lf 31337759301641)) (node (lf 100617327796375) (lf 7822284261949826400280) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023623) (lf 9298167919530025418806) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 15972810764) (lf 16577880243) (lf 16577880243))) (node (node (lf 15369314469) (lf 864791194952532022) (lf 1153022671488221232) (lf 15369314469)) (node (lf 68723839311917) (lf 7084387480700872769566) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 927851479636213832) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 140753326931980) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 129753781469226) (lf 11208351879)) (node (lf 24741897609229) (lf 1008893187614048286) (lf 8560226103384309628990) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 113260972589096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 14966980688) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114910844559503) (lf 3359067) (lf 6494001601647080685604) (lf 114910844559503)) (node (lf 132504104607889) (lf 711652309108768792) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573321) (lf 1008922871206674478) (lf 123709085573321) (lf 123709085573321)) (node (lf 110620845065368920025317422) (lf 792708305234821128) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972878684850651272) (lf 138551552508028) (lf 882796790993616934) (lf 972878684850651272)) (node (lf 35737953443865) (lf 7822347312344609701912) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 109963645616186) (lf 14564368585) (lf 14564368585)) (node (lf 16712114389) (lf 855775192826560524) (lf 16712114389) (lf 16712114389))) (node (node (lf 1035927981061849222) (lf 107215269232704) (lf 8781587024572645507120) (lf 1035927981061849222)) (node (lf 106115691405471) (lf 8855337962174994251806) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 9298276015816687157320) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751857) (lf 8781388847497343172622) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 92918464454789) (lf 3195187) (lf 11945869362) (lf 92918464454789)) (node (lf 97318390292645) (lf 123154966773806) (lf 9003074071839315427408) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 8264961094718503436332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 140751649882174) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243006692703223812) (lf 3228009) (lf 792723698397610020) (lf 1243006692703223812)) (node (lf 8929061901273685835922) (lf 774702703892070424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 9150422830154240180278) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8560145008904202862600) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14765211796) (lf 819744752982736926) (lf 8707655929791062081578) (lf 14765211796)) (node (lf 12953526425) (lf 136349643374616) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 9298239979323086733370) (lf 1007691) (lf 1007691)) (node (lf 1117028513516142774) (lf 1062946276330831884) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 57728185999397) (lf 116559171977292) (lf 1153035865762168882) (lf 57728185999397)) (node (lf 1441187619047702576) (lf 9150593953745941037086) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 16107044940) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8781505941087655018510) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 1153049057485979662) (lf 90117)) (node (lf 57728185999369) (lf 138551552344140) (lf 1044936275599523896) (lf 57728185999369)) (node (lf 141300197744817) (lf 131951999451166) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 9150593980134220103758) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187435657) (lf 3359031) (lf 17181327410) (lf 110511187435657)) (node (lf 1062946280693907620) (lf 1008906381753581622) (lf 9003074085033454960744) (lf 1062946280693907620)) (node (lf 5302231115) (lf 7822320301741961707564) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 74770817318920) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295408787) (lf 3244397) (lf 8707655926492527198244) (lf 14295408787)) (node (lf 16443138197) (lf 864774695634190360) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632900) (lf 7600923349557583544374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 1153029265873731592) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 8707691958588081111082) (lf 10551960982613777399830)) (node (lf 136902151184553) (lf 7379454321087469649950) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810643) (lf 900825483691229248) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 1062950674377408524) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 872488965) (lf 3293453) (lf 101166076067876) (lf 872488965)) (node (lf 128104984289417) (lf 1135030259721961507) (lf 1153052358839484472) (lf 128104984289417)) (node (lf 46734412128261) (lf 100066832859176) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 131956428636256) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3522881) (lf 2097212) (lf 13624500363)) (node (lf 34637770743823) (lf 1080973871396290632) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 131952938975276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 107761266884616) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268893331) (lf 3424633) (lf 1153025969217847332) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 100065759117336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 1135007169977614390) (lf 581655) (lf 581655)) (node (lf 141303419314385) (lf 140747017928716) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1400995) (lf 11544059948) (lf 1153035865225297962) (lf 1400995)) (node (lf 105015911211163) (lf 1134993975837835294) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 116561118134336) (lf 6510321741) (lf 6510321741)) (node (lf 9445854496202495295672) (lf 1062957271447273484) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1105927) (lf 3440927) (lf 129753513033766) (lf 1105927)) (node (lf 837764100167843978) (lf 900803498022076440) (lf 1062977062656868412) (lf 837764100167843978)) (node (lf 57729259987013) (lf 900812289551695912) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 129757338238988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431687) (lf 3457359) (lf 134154378182736) (lf 113809185431687)) (node (lf 11216124835161333678124) (lf 1080987065535823968) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 1116998268757737518) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 6494001586253917896712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988180) (lf 107212585435160) (lf 1153014974235623462) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 7822320290746845429784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 136351656640566) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 792723697592205324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30239724216359) (lf 1135007172595253302) (lf 1062946276330930224) (lf 30239724216359)) (node (lf 35738356244535) (lf 9297996769550045495326) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 8265069196502723313736) (lf 1826975) (lf 1826975)) (node (lf 14020088509751603462204) (lf 91268994875406) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1122313) (lf 3457321) (lf 101166881374256) (lf 1122313)) (node (lf 33538393350181) (lf 92368641032232) (lf 8707800059272789360708) (lf 33538393350181)) (node (lf 114912455614601) (lf 123156577386536) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 1004399484933111844) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114361021636750) (lf 3408225) (lf 8560036937906308562980) (lf 114361021636750)) (node (lf 1466419) (lf 86871619387416) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 1135030259721961518) (lf 132505178595473) (lf 132505178595473)) (node (lf 131957436268750) (lf 1153018270757289992) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1302683) (lf 107212584632344) (lf 8560145025396877279270) (lf 1302683)) (node (lf 12953526455) (lf 8855392002071987912728) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 12482871354) (lf 15101272217) (lf 15101272217)) (node (lf 9298276040563618513108) (lf 792726996127137804) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57727112241189) (lf 1135014321366990912) (lf 1153049059767681072) (lf 57727112241189)) (node (lf 864796144299327646) (lf 1116979577060163614) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 106994141370981130044981282) (lf 1135020364117164108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224555201) (lf 1153018271159943182) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1153055654555844622) (lf 1106053)) (node (lf 128104447402149) (lf 13826023502) (lf 7674701319752812838968) (lf 128104447402149)) (node (lf 140750441922744) (lf 9150359772062875484200) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 131955220676686) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3359035) (lf 114361557975096) (lf 7379382255801213173892)) (node (lf 26941189349415) (lf 102264245682234) (lf 1153052362329145452) (lf 26941189349415)) (node (lf 1053955576127045770) (lf 9298059827641410191404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1062924286097981448) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 3342703) (lf 828752495416639524) (lf 10268876933)) (node (lf 16443023509) (lf 1116976278525034520) (lf 16443023509) (lf 16443023509)) (node (lf 134704470204565) (lf 9298023804341949300790) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 8781695088973470040072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014032031887) (lf 107213658374184) (lf 1062942977796046890) (lf 105014032031887)) (node (lf 1531963) (lf 8855193846986918133790) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 927847081589702720) (lf 1827019) (lf 1827019)) (node (lf 141303956300009) (lf 107756703416332) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1409392645) (lf 3326223) (lf 114360215797796) (lf 1409392645)) (node (lf 8560118005452542083208) (lf 15033172035) (lf 1071961172301299772) (lf 8560118005452542083208)) (node (lf 1026937276696404162) (lf 7822257249148155150376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 9298276037806919712880) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006482449645572) (lf 3260741) (lf 129755123646526) (lf 1207006482449645572)) (node (lf 1450033) (lf 113259361976396) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 864791188308672558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 130851011411976) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671546515) (lf 3539321) (lf 8781532974780047196196) (lf 10671546515)) (node (lf 101717107957927) (lf 7822257240352062128152) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827033) (lf 9298086854736732602422) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014928) (lf 11811553292) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10773348923201055662114) (lf 116561319460910) (lf 1153055656434892842) (lf 10773348923201055662114)) (node (lf 1126004372998078634) (lf 7379517371482252951582) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369933) (lf 123158187999296) (lf 8389369933) (lf 8389369933)) (node (lf 16980599027) (lf 1062963868517138444) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 97867943788586) (lf 2617368583)) (node (lf 1053944578863022218) (lf 1008889889079164952) (lf 1099008059235991612) (lf 1053944578863022218)) (node (lf 57729796874309) (lf 954855485617045544) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 14161412144) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 711647915559436422) (lf 3424597) (lf 17181769832) (lf 711647915559436422)) (node (lf 132503030833321) (lf 1117024658647875696) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412361) (lf 1135017065582231598) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399415980) (lf 8560036922513145774088) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 84122774184073) (lf 13087408174) (lf 1153018272770555942) (lf 84122774184073)) (node (lf 1515577) (lf 109961363914776) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 7822284280641524072506) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 936838887815544844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100616656707719) (lf 107214866579514) (lf 1153025970023153712) (lf 100616656707719)) (node (lf 35738356211743) (lf 7600923336363444011038) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 116561655005256) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224653533) (lf 114358739402766) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 84122371432583) (lf 3309867) (lf 114361021104176) (lf 84122371432583)) (node (lf 59927477755949) (lf 1134999474738790440) (lf 9003074065242245660740) (lf 59927477755949)) (node (lf 119310502109321) (lf 9298275998224501112872) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 950360688256548912) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3422724115) (lf 3514795) (lf 6789167521225479897124) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 7084306412609045069848) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353681) (lf 1135043453861691438) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946281) (lf 855758700152324104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 1008889885857439768) (lf 1153035864956862502) (lf 10671579283)) (node (lf 106115288719529) (lf 9150593950447406153752) (lf 106115288719529) (lf 106115288719529)) (node (lf 9150593986187708924056) (lf 8855392020763685584954) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 7986896951) (lf 936842186350477324) (lf 7986896951) (lf 7986896951))) (node (node (lf 31338833174537) (lf 1008916280780783688) (lf 1153052358302613552) (lf 31338833174537)) (node (lf 1581121) (lf 8855364983772758523934) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 14227767372) (lf 1876163) (lf 1876163)) (node (lf 141303419248833) (lf 855761998687207438) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1153014973027663892) (lf 1597573)) (node (lf 128105521160359) (lf 1008922877850550356) (lf 1153025970560024632) (lf 128105521160359)) (node (lf 565315) (lf 92364077383720) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9298167936022699835476) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3277117) (lf 17181376568) (lf 1138699)) (node (lf 34637904994343) (lf 12483428410) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 113261241024556) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1152999579059339272) (lf 16040943819) (lf 16040943819))) (node (node (lf 1745045) (lf 3506545) (lf 855774093315112996) (lf 1745045)) (node (lf 134152365310100) (lf 7084369463003828371480) (lf 134152365310100) (lf 134152365310100)) (node (lf 9002984002601856041108) (lf 8855337975369133785142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363505) (lf 1153051256106614792) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 999903581552459918) (lf 1116985077504344104) (lf 8560145027595900534826) (lf 999903581552459918)) (node (lf 67624193466427) (lf 774706000413687838) (lf 67624193466427) (lf 67624193466427)) (node (lf 2056403) (lf 1116998268757835840) (lf 2056403) (lf 2056403)) (node (lf 141303956185305) (lf 130849266171916) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 17181212708) (lf 4630683653)) (node (lf 32438747504683) (lf 16107044931) (lf 1071964470836232252) (lf 32438747504683)) (node (lf 5302198343) (lf 102265856147496) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 116009482878988) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3424585) (lf 114362363281476) (lf 1171471)) (node (lf 62125695688745) (lf 138548129792076) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967755) (lf 12214255662) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630434348) (lf 6493992579054663139336) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12282159239) (lf 3391869) (lf 1153035864822644772) (lf 12282159239)) (node (lf 135802102669479) (lf 9297996766251510611992) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 116560447045686) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 13959299084) (lf 7852679219) (lf 7852679219))) (node (node (lf 11611218085) (lf 1335342) (lf 7674674293757002055728) (lf 11611218085)) (node (lf 35738222026797) (lf 9150404802561591132190) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353237) (lf 9298276011418640646208) (lf 16980353237) (lf 16980353237)) (node (lf 16846250171) (lf 140753058463756) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 107763548586026) (lf 11208302727)) (node (lf 26941055131661) (lf 756691608480841758) (lf 7674728344649111994430) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 1134999473396219944) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 1728572) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394254614662) (lf 3359063) (lf 134156391448686) (lf 927828394254614662)) (node (lf 106114751733905) (lf 16912613500) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843418185) (lf 622638) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 7674611221371986198536) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 972878684850667668) (lf 123158389719136) (lf 8781478932684030279718) (lf 972878684850667668)) (node (lf 31339772715033) (lf 1116976278525280280) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 7822320309438543102010) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028053) (lf 140748494503948) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035927981128999074) (lf 1135009369000796218) (lf 1153029268558086192) (lf 1035927981128999074)) (node (lf 34638576082975) (lf 9298023791147809767454) (lf 34638576082975) (lf 34638576082975)) (node (lf 9445746397716005191888) (lf 9150666034429723279432) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1153060609606910172) (lf 6493992582353198022670) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 110511187370119) (lf 3211569) (lf 134152230699056) (lf 110511187370119)) (node (lf 59926403915789) (lf 1135001673762045996) (lf 8781695128555888640080) (lf 59926403915789)) (node (lf 128107132035209) (lf 1008900880973807660) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 1004407182856798264) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 3309923) (lf 8707628904894762926116) (lf 1220629)) (node (lf 12550824083) (lf 9150341748868272947224) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898621072) (lf 837769591349788726) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856913457) (lf 1071931485487333384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 1135014318682636312) (lf 1153052357631524902) (lf 12550627467)) (node (lf 136901614297257) (lf 9298239960631389061144) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007709) (lf 9298167921729048674362) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 96761050169356) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940786647049) (lf 13423108168) (lf 140749434224690) (lf 26940786647049)) (node (lf 35738222010417) (lf 8855392005370522796062) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 15033172044) (lf 1892547) (lf 1892547)) (node (lf 1157563658807279808) (lf 1071934784022216718) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 1153051256911921172) (lf 1204363)) (node (lf 101716168319113) (lf 14228414548) (lf 8707908139066776682552) (lf 101716168319113)) (node (lf 1663171) (lf 7084369471799921393704) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 131955623329876) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033287691) (lf 3408193) (lf 15570108476) (lf 5033287691)) (node (lf 61026184060943) (lf 109960827076680) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 8855446056262632734764) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 96766150443016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691192343) (lf 3342709) (lf 140748494700580) (lf 3691192343)) (node (lf 34638441930791) (lf 7822239225953552613400) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 927841584031563830) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 738668406630367244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 352291) (lf 107213927055404) (lf 7674728333653995716650) (lf 352291)) (node (lf 34638576115755) (lf 864777994169073694) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 113262583201856) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360888) (lf 1062953972912341004) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 11140562982) (lf 13221568645)) (node (lf 102815948431499) (lf 16912769148) (lf 1062963868517138492) (lf 102815948431499)) (node (lf 13490512007) (lf 7822284270745919422504) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 122607358050316) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593105863866925062) (lf 3391821) (lf 17181474884) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 13825605710) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191291231262545068174) (lf 1135009369000722478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 8560027915313891016712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759285257) (lf 3506557) (lf 9003074047650059616292) (lf 31337759285257)) (node (lf 105015642742935) (lf 8265006119719660945432) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 123157516910646) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 16375513100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611185285) (lf 900819991971561526) (lf 855780690384879664) (lf 11611185285)) (node (lf 1423172670715281452) (lf 837756397210255390) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778319) (lf 1008916274136842312) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 140753461166092) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 130853293113386) (lf 13355835527)) (node (lf 59926403964965) (lf 1116979578671136798) (lf 8781695118660283990078) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 116559507521576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 15839518828) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114910844559497) (lf 3391835) (lf 6789149506826970382372) (lf 114910844559497)) (node (lf 864788446778294416) (lf 7822131139562495524888) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132505178595529) (lf 1080980466318344238) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666798638) (lf 7231916385199915925512) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1269787) (lf 1179683) (lf 936839987327369254) (lf 1269787)) (node (lf 66524816023593) (lf 8855364980474223640600) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 954865381221695546) (lf 16711885013) (lf 16711885013)) (node (lf 139104664461525) (lf 882796790993436684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1384489) (lf 954868685058244672) (lf 9002947953457562779696) (lf 1384489)) (node (lf 106115691372703) (lf 9150485867354883948574) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564909264) (lf 136352864600136) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304224751841) (lf 747675607495917582) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110510650499205) (lf 3227955) (lf 104465550524466) (lf 110510650499205)) (node (lf 130304007577771) (lf 138548129792046) (lf 1153051260938453072) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 100067101294636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579047833768) (lf 140752455188542) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1243039678052057092) (lf 3309929) (lf 7010555471708161441828) (lf 1243039678052057092)) (node (lf 12416606357) (lf 7822194189957278826520) (lf 12416606357) (lf 12416606357)) (node (lf 1990867) (lf 9297996782744185028662) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 8781505937789120135176) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1802394) (lf 878301993499017246) (lf 1153018273038991402) (lf 1802394)) (node (lf 16711688377) (lf 138548666662936) (lf 16711688377) (lf 16711688377)) (node (lf 614427) (lf 131953878499386) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 1071953475719790604) (lf 2039929) (lf 2039929))) (node (node (lf 57727112224777) (lf 116561319460940) (lf 1153049059901898802) (lf 57727112224777)) (node (lf 1441187619047669808) (lf 9298167906335885885470) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 16643981388) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1153025967741452302) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 8781713106670514438158) (lf 90119)) (node (lf 89464347826477860678582280) (lf 1335372) (lf 1062950674377441336) (lf 89464347826477860678582280)) (node (lf 141300197695665) (lf 9298275992726942973982) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 9298167932724164952142) (lf 1876069) (lf 1876069))) (node (node (lf 110512261177481) (lf 3424567) (lf 12348522552) (lf 110512261177481)) (node (lf 129754184655018) (lf 1116992772810670134) (lf 1153051262549065832) (lf 129754184655018)) (node (lf 7181279307) (lf 8265042159511796252716) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 855758700151930888) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 3162479) (lf 8781442902787499622436) (lf 10268876933)) (node (lf 12416491669) (lf 83567984361496) (lf 12416491669) (lf 12416491669)) (node (lf 102762089264516544363790356) (lf 7822284278442500816950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 8560226073697495678984) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10551960982613777399822) (lf 1135014319085289502) (lf 1153022671085568042) (lf 10551960982613777399822)) (node (lf 136902151184537) (lf 7600815249972386922526) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 113643491687329514818043960) (lf 1098979471933243404) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 11006345252) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 1135030259721961539) (lf 882809985133166652) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 7084387486198430908456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 9298276029010826690656) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820593553129611) (lf 3547567) (lf 107764890763326) (lf 909820593553129611)) (node (lf 61027123585067) (lf 1117002668415320136) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114897932) (lf 136350985551916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 114358336749576) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671562903) (lf 3449251) (lf 7674728330355460833316) (lf 10671562903)) (node (lf 93696104703966975552176150) (lf 7084387477402337886232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974871) (lf 12214435894) (lf 974871) (lf 974871)) (node (lf 141303419314353) (lf 11006148620) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1466531) (lf 13087637548) (lf 8707908131370195288106) (lf 1466531)) (node (lf 138001528610987) (lf 10603577374) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389402717) (lf 8855446067257749012544) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 1098986069003108364) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 130853024677926) (lf 1006706695)) (node (lf 1053944578930204834) (lf 83572548010008) (lf 1071984262045827132) (lf 1053944578930204834)) (node (lf 40136939708425) (lf 9298059825442386935848) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 17181597708) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3490127) (lf 17181573200) (lf 113810124972175)) (node (lf 11216124835161333661736) (lf 1117015862554853472) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 44535523156041) (lf 1135012667535654958) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399416036) (lf 6789149491433807593480) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 84628054252196339615170568) (lf 89620802043934) (lf 6789194543922755797030) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 8265042148516679974936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 138550679928886) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300565) (lf 828752495148040204) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88859811084653856798556166) (lf 1135014320695902262) (lf 140749300006960) (lf 88859811084653856798556166)) (node (lf 35738356244527) (lf 102265185058846) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 8855365006862502707272) (lf 1843297) (lf 1843297)) (node (lf 141304224768237) (lf 96766553096206) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 11811651632) (lf 40134926082057)) (node (lf 26941055082509) (lf 927833891879370792) (lf 1153035866970128452) (lf 26941055082509)) (node (lf 119311039013061) (lf 9150666016837537234984) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803301) (lf 116009483075620) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 936845489248256136) (lf 3440993) (lf 8707610890496253411364) (lf 936845489248256136)) (node (lf 11289668611578869858322) (lf 756688303369289752) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353737) (lf 15033172014) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436235982) (lf 828737102253850632) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1269907) (lf 819744752580083736) (lf 1153025969352065062) (lf 1269907)) (node (lf 12416639145) (lf 9150539907251877609496) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 9298086856935755857978) (lf 16711885001) (lf 16711885001)) (node (lf 8121147507) (lf 828755793682972684) (lf 8121147507) (lf 8121147507))) (node (node (lf 31339370061863) (lf 13087801408) (lf 8781713125362212110384) (lf 31339370061863)) (node (lf 105565935583390) (lf 10603823134) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892581) (lf 13825065036) (lf 1892581) (lf 1892581)) (node (lf 141303956250849) (lf 801718803024461838) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 9932603412) (lf 1138821)) (node (lf 97318121824393) (lf 1008922871206674467) (lf 8560145035292481929272) (lf 97318121824393)) (node (lf 140750441922736) (lf 94569274638376) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047258149) (lf 136353267253326) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3522875) (lf 127555697705016) (lf 7379454317793297612932)) (node (lf 34637904994347) (lf 1008908580776837178) (lf 1153055660864077932) (lf 34637904994347)) (node (lf 44535388921925) (lf 109962706092076) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 140746615259144) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295441557) (lf 3408241) (lf 8560118002699601379364) (lf 14295441557)) (node (lf 101167016476820) (lf 1134990677302951960) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406084) (lf 105565330604086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 1153049057083326472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014031999119) (lf 819747494782369827) (lf 1071950177185005610) (lf 105014031999119)) (node (lf 34638710399027) (lf 9150341752166807830558) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056415) (lf 954868679756578880) (lf 2056415) (lf 2056415)) (node (lf 141303956299961) (lf 114354578489356) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 127554355527716) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 15033983072) (lf 140750239547452) (lf 8560118009301034123400)) (node (lf 954873085387358340) (lf 8264979106917989695528) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 136355548954736) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3293509) (lf 130854635290686) (lf 9887797121270128132100)) (node (lf 35737416622125) (lf 123154966773836) (lf 35737416622125) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 954863182198259758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 134149546344456) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282159251) (lf 3187075) (lf 8560226089090658467876) (lf 12282159251)) (node (lf 105015777091751) (lf 8264979098121896673304) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 8265096208204882935862) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 12348489740) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 131954482479150) (lf 7674647272159237783600) (lf 88255274378863047984037892)) (node (lf 1126004372998078618) (lf 819741998700740638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 9150666030031676768320) (lf 15101305045) (lf 15101305045)) (node (lf 16980599019) (lf 1098992666072973324) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 101166478721066) (lf 4764852231)) (node (lf 1417261) (lf 1116976280136253464) (lf 140753326932028) (lf 1417261)) (node (lf 44535120437257) (lf 1008898681950797864) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 14161477688) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927820697673220230) (lf 3473749) (lf 130857722298476) (lf 927820697673220230)) (node (lf 106114751766673) (lf 1135039057157390448) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 13422362670) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413930598572) (lf 8707610875103090622472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715094446217) (lf 107215269789760) (lf 828753594928267302) (lf 101715094446217)) (node (lf 35737953558569) (lf 954846689524023320) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 8265006138411358617658) (lf 8120967257) (lf 8120967257)) (node (lf 16712114419) (lf 1044925280483049484) (lf 16712114419) (lf 16712114419))) (node (node (lf 127005875314855) (lf 954870335869190202) (lf 7674728336952530599984) (lf 127005875314855)) (node (lf 35738356146207) (lf 7822284265248361283614) (lf 35738356146207) (lf 35738356146207)) (node (lf 1585320401457348688) (lf 8855446071655795523656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527069) (lf 129751902421006) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 92918464454791) (lf 3326251) (lf 127555160834096) (lf 92918464454791)) (node (lf 59926672416781) (lf 11275468840) (lf 1153051260133146692) (lf 59926672416781)) (node (lf 128106595131529) (lf 136350717116456) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 116010288382000) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10134659219) (lf 3539297) (lf 765702100633337892) (lf 10134659219)) (node (lf 12550856883) (lf 756688305382555672) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898670280) (lf 16643981358) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946257) (lf 882780298319200264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579275) (lf 1008889885857701912) (lf 8707908129171172032550) (lf 10671579275)) (node (lf 106115288719513) (lf 9298167903037351002136) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 9298113878533520130106) (lf 778333) (lf 778333)) (node (lf 7986798647) (lf 1062942977795899404) (lf 7986798647) (lf 7986798647))) (node (node (lf 57728185999399) (lf 1080973874818842696) (lf 1153055656837546032) (lf 57728185999399)) (node (lf 35738356260921) (lf 9298086841542593069086) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876131) (lf 1080987063388209228) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 882783596854083598) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 7674638249566820237332) (lf 1138823)) (node (lf 101716705222821) (lf 1080980471888609364) (lf 8560172056890246201400) (lf 101716705222821)) (node (lf 581699) (lf 1008898681950552104) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 123159530176596) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3309885) (lf 12751192124) (lf 1006739467)) (node (lf 26941189316623) (lf 105562780565568) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710733) (lf 8265096202707324796972) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 1153002877594271752) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408773) (lf 3195253) (lf 936838887815741476) (lf 14295408773)) (node (lf 134152767963284) (lf 7379517368183718068248) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002017000365523092) (lf 9150485880549023481910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 1153052355618258952) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999903581552427150) (lf 1116999921246863400) (lf 8707718980185845383210) (lf 999903581552427150)) (node (lf 33539064487979) (lf 94568603549726) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 1135012667535753280) (lf 1728667) (lf 1728667)) (node (lf 141303956185273) (lf 17180360716) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 93469628776486) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 16107724912) (lf 1098986069003108412) (lf 90067113590792198824411146)) (node (lf 6912860231) (lf 7379562412976084877352) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 122606552645644) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3457353) (lf 127556503011396) (lf 25840603750407)) (node (lf 62126769446959) (lf 1179724) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405666967695) (lf 864793387331960878) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623227781164) (lf 6789140484234552836104) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 8707908128071660404772) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 102264782405656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 8855446061760190873654) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 15570108428) (lf 16577896691) (lf 16577896691))) (node (node (lf 95119098552453) (lf 1597486) (lf 8560118009296671146032) (lf 95119098552453)) (node (lf 68723839311931) (lf 9297978755151535980574) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810645) (lf 136352327729216) (lf 1810645) (lf 1810645)) (node (lf 1135045111048913082) (lf 1071986461069115404) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 114360618450986) (lf 13355786375)) (node (lf 59926672416811) (lf 819742003264143390) (lf 8560172060188781084734) (lf 59926672416811)) (node (lf 99135164195684672269221896) (lf 11274911784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 1826876) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 97316511015049) (lf 3424599) (lf 17181818990) (lf 97316511015049)) (node (lf 132504104607913) (lf 6715326495137909162008) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192781) (lf 1135020364117164078) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856700463) (lf 1153014972222357512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7969822186296669536392) (lf 131954482741360) (lf 1153022670817132582) (lf 7969822186296669536392)) (node (lf 66524279136297) (lf 1134990677303197720) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 8855337977568157040698) (lf 8120901657) (lf 8120901657)) (node (lf 16980582645) (lf 792724797103849484) (lf 16980582645) (lf 16980582645))) (node (node (lf 1035920284480454790) (lf 13087752250) (lf 8560226095687728234544) (lf 1035920284480454790)) (node (lf 34638307647519) (lf 105563719991326) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764496) (lf 9298239987019668127816) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703836) (lf 738668408241160206) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 110512261111943) (lf 3244337) (lf 17181311024) (lf 110512261111943)) (node (lf 59927477723149) (lf 11543904300) (lf 1153049061915164752) (lf 59927477723149)) (node (lf 8560262142083443769540) (lf 11543101484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 1044936275599712312) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46730922074131) (lf 3342691) (lf 1153014974101405732) (lf 46730922074131)) (node (lf 16308986035) (lf 9297915701458217795608) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 7822257256844736544822) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 140746615652360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261716) (lf 13087473688) (lf 792726996932493354) (lf 1261716)) (node (lf 136901614297241) (lf 131951596797976) (lf 136901614297241) (lf 136901614297241)) (node (lf 761883) (lf 123157785346106) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 936845484885409804) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727649128485) (lf 13423370312) (lf 8707718984583891894322) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 9298113863140357341214) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 1117024657037197388) (lf 1892515) (lf 1892515)) (node (lf 1157561459784024256) (lf 1098956382189092878) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 91270471270436) (lf 1597579)) (node (lf 128104447385737) (lf 14228676692) (lf 1153049060304551992) (lf 128104447385737)) (node (lf 1613893) (lf 7822239234749645635624) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9298276022413756923988) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3440961) (lf 15838576700) (lf 11476787339)) (node (lf 34637770743847) (lf 927851484065415240) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 9298167914032467279916) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613))) (node (node (lf 2080563219) (lf 3252619) (lf 8560145024297365651492) (lf 2080563219)) (node (lf 34638307680295) (lf 8264961083723387158552) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 954863182198439990) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 792711602964119564) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 417827) (lf 1080971124496269356) (lf 1153029268155433002) (lf 417827)) (node (lf 94905178124558541550665754) (lf 86866519244830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956932425629850) (lf 8265096213702441074752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812229816) (lf 1071961172301299724) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 104464745218086) (lf 11074183301)) (node (lf 129205167038635) (lf 16913031292) (lf 1071971067906097212) (lf 129205167038635)) (node (lf 13893165191) (lf 8265006128515753967656) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 14160461836) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 3457357) (lf 127557308317776) (lf 87420906365067)) (node (lf 62126769446953) (lf 1008922874427998292) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297806) (lf 12482723886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 8707601867903835865096) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48932092846089) (lf 3539325) (lf 1153051257985663012) (lf 48932092846089)) (node (lf 135802505322663) (lf 9150449835259330035736) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 9298239977124063477814) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 2097164) (lf 2007157) (lf 2007157))) (node (node (lf 15369347237) (lf 954863187500105782) (lf 882802288551755824) (lf 15369347237)) (node (lf 1423205656064114732) (lf 7822257243650597011486) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 778271) (lf 1080973869248512072) (lf 778271) (lf 778271)) (node (lf 14020088513050675347516) (lf 140753863868428) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 134151828045866) (lf 11208417415)) (node (lf 33538124898317) (lf 1134993977180651550) (lf 1153049060707205182) (lf 33538124898317)) (node (lf 114912455614661) (lf 8855446054063609479208) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 2097235) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96766755192968) (lf 3440987) (lf 747687702123823140) (lf 96766755192968)) (node (lf 1080969475564863656) (lf 8264852997332330070040) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912858284177) (lf 1135023662652096558) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 7674638242969750470664) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080595987) (lf 1335440) (lf 1044926379994873894) (lf 2080595987)) (node (lf 66524816023577) (lf 9150512885654113337368) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 1008908577555447866) (lf 14564368537) (lf 14564368537)) (node (lf 16980549861) (lf 936839987327189004) (lf 16980549861) (lf 16980549861))) (node (node (lf 26940786663461) (lf 954870336271843392) (lf 1153035865627951152) (lf 26940786663461)) (node (lf 105015911309471) (lf 9298059819944828796958) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 138551887888456) (lf 876647) (lf 876647)) (node (lf 141304224751809) (lf 765690006005432334) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92919001325701) (lf 3277107) (lf 114361155321906) (lf 92919001325701)) (node (lf 130303739125925) (lf 1179694) (lf 1153052360450097232) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 8264979109117012951084) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 140752455336016) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268876947) (lf 3342697) (lf 7231916400593078714404) (lf 10268876947)) (node (lf 16443187379) (lf 8855211858086892765208) (lf 16443187379) (lf 16443187379)) (node (lf 1728659) (lf 102266795671606) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 1153025967338799112) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14765211796) (lf 954870333990141982) (lf 8707664936990316838954) (lf 14765211796)) (node (lf 12416524441) (lf 756691601904173086) (lf 12416524441) (lf 12416524441)) (node (lf 1007643) (lf 9298276008120105762874) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 140749299908620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31339370061833) (lf 123158389325900) (lf 1153051258925187122) (lf 31339370061833)) (node (lf 1441187618913452080) (lf 123155906297886) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990851) (lf 16912449612) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 8707745986390446866446) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 1153051256509267982) (lf 155659)) (node (lf 97318121824421) (lf 1597516) (lf 1071957873766400056) (lf 97318121824421)) (node (lf 106115624272048) (lf 136350046027806) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315726437) (lf 123159127523406) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261243017) (lf 3506487) (lf 104465953177656) (lf 110512261243017)) (node (lf 129753983303844) (lf 1135007171320184886) (lf 1153052362060709992) (lf 129753983303844)) (node (lf 5167996939) (lf 8855337969871575646252) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 882780298318807048) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253525) (lf 3211631) (lf 1153018272636338212) (lf 1253525)) (node (lf 16443187365) (lf 954846689523777560) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632852) (lf 8265006136212335362102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1153035862943596552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777367054) (lf 10940039198) (lf 855777391849996330) (lf 10551960982613777367054)) (node (lf 136901614182553) (lf 7822176178857304195102) (lf 136901614182553) (lf 136901614182553)) (node (lf 2056413) (lf 9150485886046581620800) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 140749836845068) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 104464611000356) (lf 2483101701)) (node (lf 8560118009301034123428) (lf 1135030264486920288) (lf 1044939574134423612) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 7379535391378320605224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 136354475212896) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217674763) (lf 3195205) (lf 114361960628286) (lf 42334217674763)) (node (lf 61026049810447) (lf 1135017066924834888) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 138550008840236) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 127552476479496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893319) (lf 3473785) (lf 8560172045895129923620) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 7379535382582227583000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 7822347328837284118582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132506789224625) (lf 11140382732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351717) (lf 107214597963822) (lf 9003074050948594499626) (lf 1351717)) (node (lf 102816351084699) (lf 6863008537417445982238) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 9150593972437638709312) (lf 6241820749) (lf 6241820749)) (node (lf 8389615731) (lf 140750642249740) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 17181229094) (lf 2617319431)) (node (lf 1053936882281627786) (lf 927825095786348568) (lf 1099005860212703292) (lf 1053936882281627786)) (node (lf 57729796874311) (lf 109962437656616) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 17181696012) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124955787) (lf 3375445) (lf 129757942218856) (lf 113810124955787)) (node (lf 106114751766697) (lf 1135030261064368224) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412365) (lf 12885426222) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 747672308961034248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028832560988168) (lf 107213659177000) (lf 7231916401692590342182) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 8855337958876459368472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 7379562422871689527354) (lf 8120901717) (lf 8120901717)) (node (lf 13724918087124272316500) (lf 90163980304396) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88859811120682653817520134) (lf 13087719478) (lf 8560145030894435418160) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 7379562407478526738462) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 113263120072776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245805) (lf 9529950222) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9740205152082650513412) (lf 3195179) (lf 104465416306736) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 954855489643642920) (lf 8707908145663846449220) (lf 59926672416805)) (node (lf 128107132035269) (lf 9298239969427482083368) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 122606552842276) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114361021636744) (lf 3473761) (lf 1153012775078117412) (lf 114361021636744)) (node (lf 11289920815357227327522) (lf 6715371531134182948888) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085524113) (lf 1135039055815114798) (lf 123709085524113) (lf 123709085524113)) (node (lf 131407344877774) (lf 8560117987306438590472) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1269899) (lf 900827138058944536) (lf 8707745999584586399782) (lf 1269899)) (node (lf 12416639129) (lf 9298113859841822457880) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 113262180548666) (lf 14564270233) (lf 14564270233)) (node (lf 8121147495) (lf 93462515236876) (lf 8121147495) (lf 8121147495))) (node (node (lf 26940786663433) (lf 109964249628744) (lf 9003074054247129382960) (lf 26940786663433)) (node (lf 105565935550622) (lf 7822347315643144585246) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925349) (lf 1008922871206674508) (lf 1925349) (lf 1925349)) (node (lf 141303956250817) (lf 828740400788733966) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 127553281785876) (lf 1204357)) (node (lf 128104984289447) (lf 1008922875703066708) (lf 8707718987882426777656) (lf 128104984289447)) (node (lf 140750441873584) (lf 837761893560336424) (lf 140750441873584) (lf 140750441873584)) (node (lf 7315693637) (lf 138552290541646) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399558) (lf 3178813) (lf 129754720993336) (lf 7379454317793767399558)) (node (lf 26941189349391) (lf 1116994971833925690) (lf 1153055660998295662) (lf 26941189349391)) (node (lf 59928820162635) (lf 954857684640301100) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726059) (lf 6493893499862860808200) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220741) (lf 3457393) (lf 8707691955289546227748) (lf 1220741)) (node (lf 134152768077988) (lf 10200924184) (lf 134152768077988) (lf 134152768077988)) (node (lf 8117540287063797563540) (lf 7600959378354602573878) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 8781713103371979554824) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999886538786652302) (lf 864783498371137576) (lf 140748897353770) (lf 999886538786652302)) (node (lf 34638710399019) (lf 9297915704756752678942) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826971) (lf 1008911876090331200) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 127550328635404) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 129753378816036) (lf 4630618117)) (node (lf 8560118009301034107016) (lf 1117024662070427760) (lf 936856480001851452) (lf 8560118009301034107016)) (node (lf 1026930679425286276) (lf 9150422822457658785832) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 138554572243056) (lf 7449944167) (lf 7449944167))) (node (node (lf 1207006484530044938) (lf 3342661) (lf 134153170223166) (lf 1207006484530044938)) (node (lf 62125695688749) (lf 131951059927116) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 1008906378532012078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 17180983304) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671546503) (lf 3219847) (lf 8707800041680603316260) (lf 10671546503)) (node (lf 135802505339063) (lf 8855274908481676066840) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 9150539923744552026166) (lf 2023641) (lf 2023641)) (node (lf 9445818464106941382832) (lf 491532) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10773348921001831055364) (lf 138549404860462) (lf 828759092486406192) (lf 10773348921001831055364)) (node (lf 1126004372998013082) (lf 7822239229252087496734) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980386013) (lf 9298239982621621616704) (lf 16980386013) (lf 16980386013)) (node (lf 16980598971) (lf 140751447654412) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 11408998442) (lf 9597689991)) (node (lf 26941055131685) (lf 1134990678645768216) (lf 140753461166140) (lf 26941055131685)) (node (lf 57729259970569) (lf 1080956277062467624) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 14966784056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927828394321764490) (lf 3490133) (lf 134156257230956) (lf 927828394321764490)) (node (lf 132504104607917) (lf 16107307120) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 113254932774958) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399366828) (lf 1153012773199069192) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 828746454143238280) (lf 109964250185800) (lf 7010591501604692099110) (lf 828746454143238280)) (node (lf 35737953558553) (lf 1008889885857775640) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 9150449853951027707962) (lf 6510288921) (lf 6510288921)) (node (lf 16980549875) (lf 1062939679260966924) (lf 16980549875) (lf 16980549875))) (node (node (lf 127005875298439) (lf 1008913531397734458) (lf 8560172052492199690288) (lf 127005875298439)) (node (lf 34638576148527) (lf 8265006123018195828766) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315920) (lf 9150593976835685220424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153060609606975724) (lf 130851414065166) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 110510650499207) (lf 3391789) (lf 129754184122416) (lf 110510650499207)) (node (lf 33538124849165) (lf 94567664042028) (lf 1153055658179723332) (lf 33538124849165)) (node (lf 128107668971721) (lf 138549740404776) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 122607358148656) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013707411) (lf 3162467) (lf 7010528450110397169700) (lf 12013707411)) (node (lf 12282388627) (lf 7822176175558769311768) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322158224) (lf 16912449582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129856946225) (lf 936823494652952584) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550660251) (lf 1080971123154092056) (lf 1153049059096592422) (lf 12550660251)) (node (lf 136902151184567) (lf 123155503644696) (lf 136902151184567) (lf 136902151184567)) (node (lf 761939) (lf 116560715481146) (lf 761939) (lf 761939)) (node (lf 16712130803) (lf 140748897206284) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727112241161) (lf 1117002671837872200) (lf 1153022671622438962) (lf 57727112241161)) (node (lf 35738356260913) (lf 113260301500446) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 1117015860944044108) (lf 1925351) (lf 1925351)) (node (lf 1157563659344281792) (lf 1044913185855340558) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1153035863748902932) (lf 1335431)) (node (lf 97318121808009) (lf 1117009268907638868) (lf 1153029269094957112) (lf 97318121808009)) (node (lf 1614019) (lf 1134999473395974184) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 9150666041026793046100) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3350935) (lf 13153894460) (lf 2885787659)) (node (lf 61026184060967) (lf 1116998270368809024) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 8855392013067104190508) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 91268592222216) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3228021) (lf 1044925280483246116) (lf 1237015)) (node (lf 1499191) (lf 819738700165857304) (lf 1499191) (lf 1499191)) (node (lf 778329) (lf 9298059833138968330294) (lf 778329) (lf 778329)) (node (lf 141303419347177) (lf 1153055654153191432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 303139) (lf 13087604776) (lf 8781505956480817807402) (lf 303139)) (node (lf 33539064487963) (lf 819741997224280094) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056395) (lf 12885524544) (lf 2056395) (lf 2056395)) (node (lf 136904835801273) (lf 882809985133166604) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 96768163708966) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 1135043458626453624) (lf 140750642249788) (lf 90068884532267570048622626)) (node (lf 13893181639) (lf 864783492532666408) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 116009617113100) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 3539273) (lf 129755526299716) (lf 43433863667727)) (node (lf 35737416605737) (lf 1008919575893114958) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 954865381221548078) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 738665109706276872) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1253401) (lf 3441021) (lf 1153049058962374692) (lf 1253401)) (node (lf 135802505322675) (lf 864774696439644184) (lf 135802505322675) (lf 135802505322675)) (node (lf 1826967) (lf 9150593966940080570422) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 15838576652) (lf 16443662515) (lf 16443662515))) (node (node (lf 11342749829) (lf 837769597188259894) (lf 8707691961886615994416) (lf 11342749829)) (node (lf 68723570860077) (lf 100066161770526) (lf 68723570860077) (lf 68723570860077)) (node (lf 2072797) (lf 138551351017536) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 1099008059235991564) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 127554758180906) (lf 10134610055)) (node (lf 33538124898341) (lf 864777999537930270) (lf 1153029269497610302) (lf 33538124898341)) (node (lf 99135754527523827993837576) (lf 9150512894450206359592) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 14161674320) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114908697059465) (lf 3490135) (lf 17181868148) (lf 114908697059465)) (node (lf 132503030800529) (lf 7084261376612771282968) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192777) (lf 13825065006) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 6789194527430081380360) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972878684850667656) (lf 136352529252472) (lf 855775192826740774) (lf 972878684850667656)) (node (lf 66524279136281) (lf 10201169944) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272277) (lf 9150485882748046737466) (lf 15101272277) (lf 15101272277)) (node (lf 16712114405) (lf 91263491948556) (lf 16712114405) (lf 16712114405))) (node (node (lf 8486322021408760414342) (lf 900827140743299136) (lf 8707800048277673082928) (lf 8486322021408760414342)) (node (lf 106115691405495) (lf 7822320294045380313118) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564942040) (lf 131954818023496) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1153060609204256988) (lf 8707601871202370748430) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 84122371432581) (lf 3162419) (lf 101167015591986) (lf 84122371432581)) (node (lf 90673421238059478307602444) (lf 100065222246446) (lf 8781713142954398154832) (lf 90673421238059478307602444)) (node (lf 7969930299079227113608) (lf 819749695282135084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 116012436029500) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46730922074117) (lf 3211625) (lf 6789194542823244169252) (lf 46730922074117)) (node (lf 102816619585683) (lf 92369177608216) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745107) (lf 8264979114614571089974) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 7231979435594699227144) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14765211796) (lf 756694358199435294) (lf 7674638261661448142890) (lf 14765211796)) (node (lf 12953526441) (lf 9298275989428408090648) (lf 12953526441) (lf 12953526441)) (node (lf 679963) (lf 9150666026733141884986) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 1044931877552914444) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338833158153) (lf 113262784528460) (lf 8781505960878864318514) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 116558836432926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1135039055815114828) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 140747018305550) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 93469494558756) (lf 1597587)) (node (lf 101716705222793) (lf 1080987068958376032) (lf 9003074058645175894072) (lf 101716705222793)) (node (lf 46734412161093) (lf 9150404808059149271080) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 136353669906516) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3473729) (lf 15972810812) (lf 13624270987)) (node (lf 25841409253391) (lf 954873081829687368) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 123156845821996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 9127297032) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080563207) (lf 3375481) (lf 8707718976887310499876) (lf 2080563207)) (node (lf 93694038668630720082395158) (lf 9150404799263056248856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679959) (lf 1008906378532192310) (lf 679959) (lf 679959)) (node (lf 141303419347121) (lf 78069352218636) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1351843) (lf 1116999921515298860) (lf 8560226092389193351210) (lf 1351843)) (node (lf 94905178124558541550600218) (lf 954849988058660894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 8855392024062220468288) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 140750239547404) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 114360350015526) (lf 13221666949)) (node (lf 129204227498123) (lf 711652313672171544) (lf 1098992666072973372) (lf 129204227498123)) (node (lf 8486430125394151096454) (lf 9150449844055423057960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 14965768204) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 3359055) (lf 129756331606096) (lf 113809185431691)) (node (lf 11215908654132681343016) (lf 1135023663994601556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092566125265038) (lf 954868679756480558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 8781388844198808289288) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428896601853558792) (lf 3383707) (lf 1153052357497307172) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 9298023787849274884120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 131953610063926) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867123) (lf 747687700647411724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8412490009117514285188) (lf 954870335600754742) (lf 936845484885508144) (lf 8412490009117514285188)) (node (lf 1423205656265465900) (lf 8264979101420431556638) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1843423) (lf 1135017065582264392) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675216444) (lf 666610814203101198) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 17181261866) (lf 13356032135)) (node (lf 59927477723179) (lf 10604380190) (lf 1153051259730493502) (lf 59927477723179)) (node (lf 110514274869385) (lf 9150593959243499175976) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 2097375) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114358941237384) (lf 3318163) (lf 7010510435711887654948) (lf 114358941237384)) (node (lf 1080969475564863632) (lf 9150296712871999160344) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353743) (lf 14227767342) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957436268774) (lf 8560081958509419560968) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2080595979) (lf 1179715) (lf 1071947978161750054) (lf 2080595979)) (node (lf 66524279021593) (lf 113259898847256) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 1080966172667117626) (lf 15101272265) (lf 15101272265)) (node (lf 16980549845) (lf 1062940778772611084) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338833174565) (lf 1080971125838446656) (lf 8707908134668730171440) (lf 31338833174565)) (node (lf 864796144299327646) (lf 109961766567966) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 1008919572671742028) (lf 942183) (lf 942183)) (node (lf 141304224686305) (lf 7231916388498450808846) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 110511187370117) (lf 3309875) (lf 127555295051826) (lf 110511187370117)) (node (lf 130304007577765) (lf 837769595913191478) (lf 1153055658985029712) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 102266124582956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 9126903816) (lf 1925227) (lf 1925227))) (node (node (lf 10268876947) (lf 3178861) (lf 7674638258362913259556) (lf 10268876947)) (node (lf 12013838485) (lf 94568200896536) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 7379562420672666271798) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 8560172030501967134728) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1802388) (lf 1008913529518686238) (lf 828755793951522858) (lf 1802388)) (node (lf 16711622825) (lf 6862945487022662680606) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608356753915930) (lf 136351925076026) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 101159096745996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728186064937) (lf 131954482479180) (lf 855785088431390776) (lf 57728186064937)) (node (lf 106115691389105) (lf 9150666011339979096094) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 116562057658446) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 1153029266276384782) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p31852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ac010529d87b24a729d8c5b30a214e1644c88a1127e23ac41f88e92762060a424d385023223b40c188a510914f962cd87d0910b249444253e382864f864728837924a20da9efc6a525194f763b8876f0c054f6e2d893c68207040c01053d98b6e4f529add35b03054e569ca83f6a7af24d449987c0a7ab1ebc3e853d39132228449f88eb107e23a40c185750b954dfe2b0937e922f247448b53d182360f449e753a18b7205842e488e1127e04641e993a0a7474e8c41f53cf8a9e16e40b093b503054f3625a86e0a797186433b4847908e4e541fc53c9818a12ea9e3c4f70a214f168389049054240da9e1c12126ed4f0630c86c6a77f421c1f990668a1b13dc28653bd91d623a29ddc1090a214ee61b4879ca76f15240a153b5a546050a048c11926ed023e047800b01214ece1a783f6a76314742e553af8e9a1d5c30153ad856a0fea9d5c2ed07514ea63d483b50f7d4e9e17683aca74b15a40a953a3927e23829d0c83f03054e7e2e183db026206429b1c56926c54b4609792d08fd316fc3f4539d82da02f40c7539b8b6205e29b5c54909ea4daa9ccd29907ee4e5e474939591d622829c9c5650cd61e829bac5bf0ac24dd29c8c77302624e3e176836906854e360798178a717041c0bc5389821205e29c3c3dd02624a729c2c54f0b951fa62ad85ad0fd14e0e49f889907ed03f608280fd00414d7e2df935ea70316fc9bfc5b10bad4df621b847ca6f74ac43df5379926a24ca9bbc5bd078e05840c153758b621fa63f485d6a6e7116c464c8c926e324d445848cb924a232a9b7c4f50a86141c9b6d2b725314dae283814326d3232449a8834a6bf15849af5367824a054a9b2c7bf0b964ac69588932a6c704a40a9475185da0d0a3a5c74b0ea2180a9b0c8eb108d4d7e2d787db0bad4d7647488eb12514d6e1fb9359907e24fc44c46cf8b7e1b3a9abc16d032106b601a81aca6ab0d742aa814690af019c42b892d102518fe320863f0a7d4d4e34a86de90170684320880aa6a324a441dc8eb10754d3e30c8674a69b186c33a534b8c321b2298cd31910994d2631e86de922b02842ce484f922a213a9a3c5650a7d4d163478244a6871a1c153809904714d0631d820f2639224e4848892a67f18dc36f533d81320a7c11c533b8ee64ce62b286710f3d4cde04e8246a66b16dc3e848ad91be22b2999d313109506c60cb81b0a66318cc32c532f88760082996c1970c2a06aa995c0950151246e37486c49017017c0eb450b807e142a3d1c80b12351e6e3cd852f0f4523e648e88f8a65305cc0b88020903f24bc40f5327927e247a434c8690ffe4baa3fcc7f900110a6614c82be8ff71fec00453258c4a1b1a48ac91d112123de48a892f11ed24664168877925a21da41ec1471023204441e487b8e9203ec40389188faf21ec48e88688f9f1f3c2c387d6805700ac0544431882e10c2991c05f0a7d4c8631b8676a63f4c64480531d80b2075298dc81f263324bc439531787e60eea98ac81d01514c4e496885690b718dc3c786748fff1ffc42d48f58bc6202c47a53118d8a1a2c346859c90e3215c4968870a61f180c01081cf0c0600843bb930d82660d1a985c871058108d604b82530469219e4978866a603081c0cf9309037e17942f39300a613002c00681d50bde091a983c68f048d21f607582e49007200c43e530582d20eb2418c417008218ac2174807900e20c2432c92d10c921e634786c890b321644978878a6071dcc1a285310f3d4c060ea8015048d4bfe2988346a5fb4aec0be482391be208a97dc55925f316d428852f7904222a648e88a8a5eb067c020862b037d4bce48192f1923a213a977c69901460922976c695048d1b3e2d685570ba91b2e36585e70d9d4bae0cd804b053e0712068c93f107d033e067801501a14b9697592e509a6131455c52eba5ca2a8c2648a9ca5d30d6c1a8835d15cd4b9e1aa835f16254a3e9479288a5cb2aac55784cd1535322602386330389302e605865119114a3e94686eb251d4b8e295852925c3059c96fc0a30b394b7639b861b0ec54b6e1bb840ea5b30274347824a97b71a243734b8387f622d649189251139203e16880e28cfb19f45c18bdb0c9e2f62406c9271252203440788b5107611642918144a5af249c96ac91111694b4e2df855f09ce1752968c0c1259519f633e8b8d0c9a2e2a33ec6510ca62ffa33dc67d0bca19ea967c1e903ba3aea966c5bf0ac21f942eb52cb82c6063a25fc5c1097d4b2634a86e0a58f0e8417c85f704954b1634b8246a36f46dc37e86fb243546de8da86f7236d4b0e1d892c18f661ec430152bf82da008223fc4390876076223cc47f0a5a11e2285c4170a16189c21846918d261a442ce52bd8ace055295dc16502ce008295cc56702ad4ade47192b5926a2322959c16d01494ac649a88e2a55f34d43528d38a55b067c0d0822a918b203c46244bf886e12fa955c7af0fa94aa67618ed703da3b7a372c69504951b8e37285ef0dc54a9e2db817ea54b16f42aa811906ba061c0a392a3907e24fc41943ab86ea15a40ab41598486091c0b486970d3216720a7c1590a62053a1d4c3ab0b360ea2950c61b0ce54a7e35d86c30c054a760b78190a53715541ab87828adb0f2c94a451789ea145c2b68506a53316e42a185a10b954a5e0b18190a52b04840c152938a9e171a948c1970359) (ReplayFast.packedGroup 6 0x322601b803b0a1d24fe02a853e926b04b4010492f89921a94496c49f095622fc45c492582624d5a491c5b927a524762dc9384901b154c406415983460562488c54f2741242e2d0936e9213069496341ad8c2e06b2482c1a3268924060cc933c91fb0d6c97348f383ce4b3a43ec19d10f908d60f78c888337066c11a48eb83464c22452c3d9174906162de81848b9f16e42e742e9833a0ba2173c19d05cd0bae0ce82ea85cb067417241c5833207120e4c199039108e60cd8238846f066c11b442588261092213c413084d10a620984288a1313d428441ab832e06aa256c5bb0959141e27a85068a0713d428145cd8b7217320c4c5bd0311061e2de8186896316ec25844ab8b7612aa257c5bb095d06be0cb81ae8353065c0d4488d914a2232404c8eb10111ff648e87fc902f247440b47fb925e1fea453c92f114d2136497884c91e324bc48048bd922222f2431c91110c5149e492852691df249449148d5926a235245dc935117521be49a886e91af24fc46b488b927e222a44bc8971215237e44b88fc915f225c457482991be20a240cc8df103122264848888905f242441748db925a236a3fcc92d0ff123764968904904b24b441245e391e2178a46dc8ef0bc5236647985e28aff23742bf48d791b215fa46ac8db0afd149e46a85269013235c293400990120022400c80100111ff63fe8008838f06640e345c78b72171aa4cc121030716f40c154978a9e17262dc85c8a92b058c0928190a5371da494d456d8b7a15b2a31c56928c5519e3ef9466a6c70dd49b153f98b7e4fe29a1c19b26854cde0d19336a6770dcc99d531d83424c72968c5c325a14b2e2e192caa5b3068c96c447f834211fa962c1a325891b960d186e48857105c215473b89f61cea078c4fd01e106fe0cf81be83af06840eb41d983420762121c1a3048517662df85d88baf16fc2eb45d58b7e17520eac1a103a9074e0d081d283a306840e8451589ee1452287c4f70a1d144e27b85128917106c245442d882e10b2217c417085d12ee2e084ba8bb716fc2ed443f883210fa125c1a3049509160d182448493068c12442478346091a25ec5c1097912e62e084b88983170426042f9834a0be21d5c129075506562e18194831f170c0c741918b8606420c9c5c303254d060d09340a5df068c977530184f24c029fdc5b127f5524e2b2866b0f3d4a5e2e192968a23156c288549182c20f04a3a45118b6a13dc0898510a91f10e429f548d89aa1a9493d47598906127a288c7590a214a4e08d854f0b72051c9f09292a917153c94c9489907a23b29e7c119279d521e9ce8020a90b186c3b185f10ce9520e08d8326a90316d40bd542d8b6a13dc089942ca73b170c9ce547f919e24ea9b8d371117551f630f8676a8f7232422940c1817a030401045cb8b72172aa3cc55506be0194329814726a21e1aa3bc367286551d62de8119030551ce07993c6a8e303cc0a9483f8a3a20faa37c7ad0f56180aa36c58928d7166c3ea48b3924a22ca09fd3e1027d1ade35e86b6a8d3154c0a354458b5e5112a33c5af27f51ade35b8602a8cb4d743c353b98ee61d549dc54638ee60dd43d053fb8b7e4fea9e4c5c3086e13749e4546186aa517e3b48786a77715749dd450589ea1412a10c5bd284120fe2de83fb1132227449f8925107e248c0c1945d8a4a1e1aa2dc64f0ca6321aa2cc41f24d1515e2198458a8ab20fc49f891f0f0d4ec62ad93b0a8a70d3415e83faa8a3067c187544f883e114a9f6c30f27da0c42a26c87f100b002446f8804909316f442453bb8ebe4eea976c1a325d9512e08c8142a893080c760544789ea03cc28352958b7a0f5494a48cf91d6233a45fc93f117d4c1e3d787550fa105260d19306827f052428e813ea88b1f7c2e953b189ee4ec2487c911121d510e3b8865b0f31510685883ef21454ec63a993b0a77713dc2d993baa553452410192a8a87f228c1fd535b83860c9a499c5bd26b50d061a08932a6b30f1c08c83f726b24ddaa1ed379113550de2aa9436a877506c3c14103822a040aa1cc53b0a720d0a9d3c7af274d501627b85b5280950de0a193510f050d0649a8920867f0cfc29e8340a86b04649b55433821204a42ae8152a863161c2c483aca85f13d43a18506a85b1d7c28853878b864e1aa15c3b507ed50a61f290a4a84f158c9f5542581e6508e0b48178a7d704a41b393eaa843060c9ac83faa83f0bb41b38310a83b16fc3f593faa8374ad449054198fc20b6420754178b86058c0c792d1017a035c07e8150a6cb16e42a685a526c94bee27b92faa82b159c0a9541389ea107c2814883927e220aa08c9210f05503e2d8940d82c605ea9c4c5b527114f562db816927aa0c240bc5327a64e220aa05c107281305a49ff48d3927e234c293538387964e0c9e15407a72e0fea97cc4f725f15016084855d0a21174e2df84e50abe174aa01c16907c54e0e41f83b527054e560b4938a9147229445148e991d20ed49ca540182c6041c9ffc5b702f1230e48888c2a7fb1d7c2d987d0a7f713ac2ec53f98fc616bc2eb53f78aa24fd63268786a7e70f5c203539f82c64e7a2e3c54b09ae171a9f8c63b0ced4fbe01b806b257605ea9bfc5bf26fd4fb608781bea7d7041c0a953e98ee61e729f3c8890bc62424478529d8b864a729abc5c307b64d5c0278194a6af170c1ed939f26ae)) (q (ReplayFast.packedGroup 6 0x10543fc469191de20dc34854a18a9a135ca5093f4abe706640ce8324ab33566447155f18b6a508aaf7c5a50b9157b641780faabd715540a155e982d205ea348c55525361a440a155e78b0e16241d755e589d219bc23e55e38a7604bc25d84890041571e14a9044822316d4088817e8183571c06054c38c8a530aaf0c61904514afe95d9480818303040cad5c7032a064c09792beabbf01e4036802082eb05d42c4817eabbb1ea43df55db8a9e172aaecc08501c9575e46f8854abab418483283952091574e0b78192aba314c429d847aaa9f553ca4c55cf887a030c25d54c380c6530aae6c6452985569e04295a6a98f1684a6355cb91ca172aae4c4e901cd571e0959296ab8b058c0bc55c38cae5706033881911f556fe26395bd890612baaddc6c10fa552fe09794beab7313842ec55b78a8e15445a155b5858e1b2a6ffcdff0daa337a404c8090f0d50ee3a1943aab671a943d487c08bb7157c27285daab63107c85d543ba876140aaadd55b031156be3b4957cab5b090c8ba55ab8d5a1f02ad4c28125b20a22ad3c66f09d211e2ad0c6c1051145d6ad095a92b4e45d41378f62ab53093c13282631ecd569e12b82591ee55686ad090f91e86097487455a1ab423d0413490ecab4b095c12d91c2ab43094c1288f46a86b03b409a53b58b4250d23c2c54d2b41110e27a8443118e234495a88d3102224840a284490f09145e3b4958b2b1233f49e78bb68a1304649da9474888b00fc218444389ea145c2848445028a20cc40888d31256110a222c445089e234c48f8784ab47048408d8adeab43151c2aa8b6088c311bc230853eab3f1684283559d89a64dcaacdcb650a9e3842accc8bb0945558630d9560909f213c0d555978356213c1df55958b860fa2ac9c11b0285564620f8504ab1f1da4699558d8f064d769ae85c8ab171da459155898ed234eaa80c7432a01561e2aa88ef106e1e1c2928142ab0b0034123558389be1762ac0c2c7051155fe11e8602aafb151cabdc7430b525402abcc55f0bad55de22790ba90cf219c4395575886e136c23e43718796048449183f6810f021c1b881292571555eaab8474aae71d743e7557187ae0bb4a18556f8cb61e6aab6c7430f0555ae2b2866b08e955a69bc8840a7d30034045436f86de4fa2ab3c5452989559604e8020aac701d401055618c321f3aaafc64505561c12992c68f264955761ab936aaab753b42585559aa0e31faaabc03b0861555620d859c8887110c3c25553a9464d7494c53938fce4e4aaa8c5a10b91553e9d19298aa9b1984a37554b8b6e1f74983554981a2541aaa3c6990146091a3a8c5310a5e0f5c3a8554581a24a52aa1c169274d55060b483d7274d54fe31086890c0554f619f830f26020ea246cc8d9115a1092a9dd2f7084954e61af864f0f1154de0df800b03a954d61bb8c0caa6719b43cd55318c4610ba21fc43f0a7d54be36a8700a837506c3bf552d8f52235a404c80912512236446893caa574ef42e5552986fa053aa93c6bd085d549621b84b8aa4724ec9de85ccaa43107c844551f8906235aa8ec76f0e7512ae21984aaa8f716842a184d1083e51eaa8dc0c30041531ea638506a7ff16dc9ff546b80b207629ffd46b27fd002600487670eca23d2a8cc081029d545e092939d25a203f2a8ac6690c05544e33784e905ae11e4117803f2a2318ac218550fa17a40fc0f1902aa5bb0c3496e8314aa1b230c473550b824a055aa84c4c70955541e1e881612931505e0929416aa0b1a243645503a5aa21129b9c41f0b4e4dcc2825501a876141aa7fc73d0a0d53f6a3f87baa9f716c40bd54f989ca16c42af85d4a93f527c28354f791661152a7ac893100153ce089817ca9d705a43d794eaa9e3013c04554ef89fe107ca68926ca9db230c42254eb8fa61f442ce86210d1a1b22a23c73d288d53a62928782a9cf14e43d042f18eea0bc439d542d8aae50b2a72d4d526a2517aa71c037011553862be87baa9bf186c95094dd8be21d8a177c8c90a0504b609682eea8e7027497646a38d461eea348c73d28e512de34884b70915517e1ab945ea9b710dc25d54d98ab250b2a21d44328de1f42a6bc41f2991535608d8357028d534e21984aca9a300ec21654cf8ac21f942ed54cd8b624b4a49ac1331269532e0ad938ca99316843a19299256f4adc28154c7a56a238c2e554c5883e141445ec49f117a2332a61c1c1045151ee28292b511c61722489c5a7083e51ec28248c5918a244aa60c1130ec54dc62299371093d52fe0958020a97b063c0b783e0a977153c2e754b98aca19c49abd35708f50bbe17780f0a96f189c21754b5901a1e1aa08d41b0a054dae2a487430b52141c9b592b50a4a5042a59c561263316c42ea42c5a5224c6416254b1890612b2a57c16327fd52b63069290a95716843a194a98b924adc28354a78c7a0762967d2cf0a290e661cc88d6a94b1124469549fa6d20502986c1cb26194f4ea4f877e905b23bc9e9949d083a1cf428a47f98ff220b2a51c743253552869ae85cea93f1484229549d8c9a1e22a4dc0d111c2173a9e9c8b311de193422985210f0d12ae24184aaa7430bfc1058344a70b19143c4536f85da0cfa9abc5390f3d4d1601f842ea67b18742155309837206dc21852e78ee61e7a967c83106291fee01280f500ce1fec40a52c7886e11d2949c3532525) (ReplayFast.packedGroup 6 0x475c128923aadeb0f044c4897513f6153c2a48a1293f725d4a3a80d111c227ec51656f38b6e57a2b78c7e7081d5bbe16682889343266c4d08a030d5228c24ffc5b702f52676166824b0509266e4cd86a50d5a26724cdc9ff0d4e266a9b1c10726c55bb69bc87baac3716d4b0d56eb8782101ab74c5570b5a1432b6dc41b0bf210642f984e12db55b9e20b84190be617ac2af84e708ea11dc0428674adcb1d0c94456e3a3923d9ab70c4172c355b7e3da859cadbb1d0ca7e5273a4e247543779272adb71b7c25c56d98dbe1302b6bc217037d5b563e8859b02f1110e3b4835708855aee2cd87d292cf25c43268966ad6f28d4b0bc6d5136927ae4f58a1e9d6313a4b5d48f39d625adc47990e303e63b2a878d61721e15b4e166840eada3166c2c38178ad9f16dca0c81752d9b05ec18496cb8b364cd2b64c3772d8f0b5420756c5834e3d9c13891c887470e8c2ce56c3ac3a0a0ab60c7af0fa55afe2db841b09f25af60b489f78f5e16724f4c9f7098e13444f449f793ee132c4f3561b8aba586aaccc5a3098e120cacc9550ad77105c20c80830ace11dab5cc4e901115ade7588edf220207848a4556b882e1064ab556b584324fb2b59c55b0b6a143ab58c56909f210643b981290a7d5abe13d86c8ad5b0abc8bc56ab93b2107c4ee56a9940e27d420f8a1cad4f0d74af556a5867e072c0e6932925820eb2a8ac1b3061d122605f8489097553f62d494fd0a0d4b1e26d92c6a86b16b428747c38ea64f623dec6612a2915ce3de85730f8529c62d8943494df29c405b8a6ea9571534a5556a38ae615f442456a195260f44544569f8e261b8a4d8c9af1362180aa9bc63b040e187ca9b569d87a62e52b4ac2ff0759396e1218245001a5a5272ac1010041392672a8e5b04e23922b4dc1a503460ec211ac199046921ee07580250e6621eab4cc92307f55a5e0d182490bf20082b4ac5e7037d5a4eb4081aead230f1c59a4e6f88e60232733c32d07cd398e31d81d29c7f1ccc1754e3b87ce0eb271ace631c7638fc1318e349cc739bc73182691ccd59ee016967a93f7172c94c85a313f55a3e00a82469cdf09941378e6ead1b18ec19681d2ad170584a3a56898c3e0874b43c039037d5a1617683e6ad07019cb40c81910a559fe2f786c8acfb00b404a967bacca06c2b3cc7d12c921f52b3bca5f2ceb0f1c549565dacba331a44ac823112959ce02c81d0accf18ecb33567180a60752b37c05303a159b631d81d4acd701140334399888213b21cbc397073159a62c7858102f55996b328852accf075400c8602accb208c0545663839e0d12b30c0472c99597e1e88d50acbb0f4c5ea420d841a014cb2dc63d03a90a8e15180990471071e02381c6acb31a1c11c56578c5e195ab2ac04b05525932b29c0530041594616787ecac9f1ffc0e2564d8c6a0712b25c6e92c4d592636087f4ac8f0ddc11756418d2a5902b22c7110dc5590e04e86e4aaa3150caa856418c7a1b9a433c8df10c10afe04c828f10ce0afab1fc10702e958f62e0963b8dd21b8ab1cc63d263906a601681a8ac6f027402c80d2a86b158c2eb4321864207e40fb8ef8864344741018eb8863f0c84292831ea5ef15942b4808c8297052ca1a40ab805e109497b80aaac6b009c948563380be016425d56318c4a09f486687e10d9958be347827b266d4bce308931b25e61ac29e6c6890c7a1c2c9e6531b805a4a42433c867047121c60258870815b0b0498d80ac90e318cc14a82c110e20712b16c097051608e2b15c433099612b2257c6d5099e12ba4fcc9fb13f200826e2cdc51b7a132c6f04db989aa36e2b14c4c9099a36ea6dcc4cf09ae36e26e2c4c709a23712b13c6890d895896028814b2c1d588e2ad85b30ea614329abc56526ad58862a584cb0b9157be2a595eeac3f152c2e751c38a32148c2e493a3030505de2da8176a1f33dcc87c82732385587614482448cd319a43cf446d80761874236842ea19b1a3c312827d0d91432686690710df24322b0dc1090a1d586648788e6ac0316cc218545b85b21032761c4410ce53ace31186270f9d3ac675981f503d208047584eb39d6607ec0f18ec299433284a2d91c49d675804759545ba20e09bc7be4ca19942446c1328f949943098c1348f5298173034a2d8c0b1941583e01b808ca1eb583c87a8f6f04de463ab07d60f04ba095c7a9560fac1e446ab0bd617222a09647c6561784ba095c7a550f1a3123dac13790f0ac2b0c54b09c0ef05f143b679e826f20653d9eb0990ed1ece096c7a350ed84c243b2b09cf91223209648c551c9a392097413790f2a3933db412b8f4ea37746ec8e4919504ba3e6a8e4c25f04ea3da28ddd229230e09847c449eb944219344f550fba1f646ec88f826b222546ee1318267245143ee87d91c904e246eab08c89125e206c2504ca092c2227b426a89e6ac23135c26889fe9413287c4f584cd141152a62a194a8a8cb0d54a32560f9f2a09648c7560d9e52095c792560ba22a3e3413291bea1db09cc87656098736417ab03c23320bd58161579048a6bb4d743c356038d2a0912b00c1ef21b151962a6864f28ca172aa35c63d28d557fe2d685570bad57f625785710b9157ee2d185c8abf3168c26a85c8818f03240638020abef06840cf8228abeb17cc2fc86e08ff3179c3704415804a51d40c3857702be0574022852701f6))) (q (q (ReplayFast.packedGroup 6 0x145c5b74f858fc24f54a0c451782ea344c28b8ac905b2469469d488da86e1cf4a124517ad9e044cbc181130b56155407997811aea22341a583630a2e5404696488d85b2044c2aa80f31f0a0d7c44657938e3a038a446c7a91c2a2234631874329fa06cc34e82889f0b15543d48161022616ac2de80f31c2a223427a8743285e53f4463869d11ae5bbc24a830b1f095e06bc08d74aeaf20eca2552fb8b6a4becbab57918c421d8abc7c7e12f1b0fa4a2d42e386ae1da4477888525360c8c39e82e306215e2e21e84c0af1316d42ce578785b2101a446c16119ca0f4c4465785828e1144845488d8f5216ac64f888d19c95b3eb6783631592506471456cf9a721f84b678a82af0716f454681610f523854bad88412d165e061e98ce4aeff16d428a577d8b46172ab6ac5b72da95dee1f4840695f72cacbba8afa948315342d185cb11c20344a838a40aef30f4cb45488daeea0edc119888caeeb1ea4bba46b98d72180a97fc52f25fd5dc6bb88a92825b059409651a586c64fca8c1d18323492236446839eaeef57b44005775876e56aabb9ca511526168c2a685cb11c20344bb8d68b07a629f2bb7c3d702d20bb4a18817caedb0fa4206576981665c72a12c7e127b1344eb1f94251b625da4711976f1a265db2bb7cd1302c605e42da8e1a9a274e7c0b1817501e651ec5a38d1306ae1da4abe89ff1ba95da6bb48e22aed7044c2da95c4aed35dacbb4976d8226386abb4d76b2ed21cf497d8e1aaed75da43a1816313fe38babb4c54d0b46172c47288ef273e34fc94d8b74a84b50946d857678ace4faabb2c62308895d8e21b8488aeb74de495a85ab0a8e1d0c281975b2e49468635691a0a56f134420f92b70b915096a128e22aec312f4260843709e515ce3568572aebf0edc84e5425a84a15342d585cb11c64ad40ba80f3022650bc70d575d8b5615342e584f529921d0c471937911c216f42d581610f52235cbadc4910f755d6602981d8a84b5094717575790621452a12d63f28495d560cf830caea713445515751a57627faa12cc0316ea5d4c08c85b72ea2388c69f974d06ae239441b94252bd55d4eaa08b751c465d3447080d11af65a2c1e98ce8aea3388cba688e101a235eca838d3eae9f03cca0452cf8b6e044c3af92ceae9b168caed436b86d60b4c9f9574ba8965d269f095da94f70ad453d489f921e227ab6ec7432db95d1e8f8842c94c319343278a60ae8b0f2c1e38cfcae875c345e25741a19a0c3ab9fc3b526b15c3e36a95bd118a1c02adec6d52b794e16a1e83f884570d742aa93550286018c079830d062a0cd439e938504554df62af84d926f920fe0b083c7107e5cea189c1b302361da447788852e1e4a6c19180f30e7a0b8c189573d87664d62b9dc161078e5082b9cc76902320d7448f8921125203444419379107651d419196a70afa0b8c07987bb0e7a0c4ab9bc3c702325a2c9519354adff16c42ab96feab4b15541ae8786a3eb0d043dd5179a20656948bc51f1821e05d28c5c365036608928bed17d232a47d41ca9228a2fb47c48c5838d22f947c61cd838f23e1460e8c1877d234d5cd620c84f90a7d5cce0b3817aa8234c2411742f38a8e5042091d34f0c3259fa078c2f3024603c2b98c41f0ca649a277ecefd24ba07ec891572f834a06841a2572d8b6e5cae2cd817aae1b0f1cb86572988fa11dcb93c61d086105fe08385b502fd47e68d191f9072a490255bc4d509922adab92c4f50b4e2352177c2ef08a51e0608689848bc7200c2f1451b8f02146c3c4572389a619349b956dd8b4e151c326841f282350443c4552d82c254b2a8cc5472db926161be951892f725e44bd80209307260c4c28020ae4352acb8fc0f302e953ce2da816929e55c7626e94daa7cb16dc9f289feae374e34abe57198b56107ca1d57178b561d0c20f93a928fe140ab8ad3c7286a1cf420e878925ae114ab89c5b10e7a1d0c560855702264f1aaecc4e92bb15c4627085d50a5a14c425d8599031d04be2d3959081db04bc0768020ae1f046c3b4855511de20dc442945f028a0c9c3228063038206cc114570d87862edab33c1a12ccd4bce13992f290e307a443854658ed25192ad9c5ab2b6556762a2959ca9af152ca6b55398aaa54e29fac54b27e953962aa94e4813f161404f53738a8a4dca489c545122552762a5949cad5f1a3cb57562d84a658b26e2cdb91b8958a6267962890b7186c42d54a98b4252a2b18c68f2c61569612795a4ab371e14acd54c98a865322a2fc55528bd53562aa94d4ab7316c4adc414b80a2052aadbc5552b6d5c2e04e82428ea30d8c3a841ad832e06b2b84c27b12095c1e092929ca86b155ca1a57058ac64fe22e3c5c709ae239cb52c90f0e09147e17681b9036e5a9225bc0d10b7a1ea49bb81610a3e235a04fc09f096d24b6241892c925f120c2d5892e8e6f0c5418687370ec55c0e0b7818eae03105c2da96ff8226143ab15c4832c555bf61668284adeb0ed4ad953bfa77e0fb41f7906293f758fc2fc85fd09f2007c20c85f30bd600642db94192de64a9c0bd940d02b6163c2cd81132dfe5bf43ee96f5080e0b3416986c903aa1f54181833f0ef204d429f8541131227ec4ea83d107a6269ab7ec5b702f6166ca0c85f90bd65bf2b7fd4190bf217ac3f196fdada61b243e956fb8fc657fab7cc7dd2def1d543e751a1a342) (ReplayFast.packedGroup 6 0x3852993d327064d433e3f6840e953f193c3c39757125106be0ba88ad153e56040d7834b00ea1a9407985ab219e5334adb94c506c65464ac791f4a19f0d2c560951926d61ea459a41af80ea06bc86785b101e657a4ada56118c2e5842adac6a5212252d4a8c87a92ee60d7c59a54b598b60d7c5b441afa19e16c403a86e90f6e1dec2859437290a0c2caf486a501e642dc81790c70c9a193c0d797732a31433e03a86a5296a433c03a86e906ee52d42d887b70d960b1c20395e90b621ba43db86cb2e6637243bd95638202043c0d9830f034a584c19a8225044e186436285ef0bf2558c339542f8a8e50baa5ac0750dd203cc3db877b286e5e3c181830b296a56062d895e8a96b1a94a5a97830b625604b9997a2ab031a94ac094cd213a40bc837826314e9560635295b7298a5464a9ecd6f2ebe3262a62c6a50b5615e43d48d6f1ab2134ca6254b586ee101c163824522fa5b8c63f5007836656027c2c7a92a312a7e54f817500ea1ba43db877b0fda435a54fca9f115a05d403a86a50dd21edc3bd9437290a1ba43db877b0fda4a143278c62953f05d403a86a50dd22a7c7c2877b0f6e1ba43f64f8586ee1edc20795b525192a7e456817500ea1a9437487b71f0929be3d495191a59299e311868d0d8922b60898174884f5ccc12541af806a185c21388ad10a606ba524c68f0d8912262f786c480eb01d40898489069603cc1b1978c92130a043a8c68f04951226089807506ee0d2c3a883eb030212242d880f30fd653e4a0e85d92b6e130c86b874306c62924ac78a9f14ce194c03294b480eb044c1f58181091229bc90b87512f3201d41f58181091229bc90b87511fd25ea203ac11307d606042448a6f242e5e541f58181091229bc90b81130ea203cc080810f21225e5c1f581810912485c803869d0b625ccc3bd8c69058e06cc20397a305060c3c2f385ef0bf617e448483350042089411380750ce5485e3f5900b859e103a537c0f3022629bc5ba87512c3a3fa4bd3978c9fd30f5c9f982ed2a7929be3a883eb030212242d887eb283a560c2ec840f0e421c9c7f48a6f0efa49243dc928494df0604067928d14de402a8f7d4cd085e20c431196eea30b482490b91ef230a48747748395089e3552bcfcaef06aa2c6a3a8c77b0f6e044c18580f30ea250dcbcf96ef159d5ea65ba97a786ae34fabd2c52f0a620d0abd1c24b05055e7e1f58181091216c4af4961caf1b5e34abe8e1aac3b5874803d2a32a32386a3a8c77b0f6e044c184830b2f1e142c1f58181091216c43f594f9283a560c2ec85d7081e0b3c16a87210e4e401c3a88fe92f3e5e865b48af72e622d2abcfc35706be308a7f4c181019e48847f48a6f8d5a29ba803c181019e142c122979f14de401c791849d1ffd5e7e35696e2a1f71d0c6998d6f19320f4487d579d809e0222808d0112d12431abcdcb69083e2d2abccd79521215e5e1af8b74af2b1d0c70d57918ed2308abc7c5e70bee1d8abc6c7691a7d5e0e20190d0aee71ea4619575986be424a808d01102763aa2b67cb7506be31a2b0ec6ad194554b613f86caaa035404141551b844e5d6411755018bce58727c2c77b286e3e1486854379b925e42951c7a91af5488e8dc92230de648728d2c52b0b393e163db877b0fd937262f485f70d8929062de952c911b151c2a88dc88913344c0ba851717fa12244468ae114823e1451f4a41947e2b843f0945b14820c5c1f4488d891203cc8d2876906ae046c9519437111a2972a1bcf8518114a8e52f83172f1e30228d2ca5f14833024a0c8363176d12262448a4102264a8c51f4a418ed203cc1ab957d02262fda2bfd221120a4612244c48914be0b648d28bb68913297c0878101022603cc4c48987178a2fdc3d4947b295654645ef84c3098e1ab45f78b95086e203c244951a8a2f05d40798d130a2e15fc5259437148229440798a4b1f0a2dea520cd1302ea145c2bf94372a0203cc5258a40aa0303cc52583172a01544e26395faaa035e3c5bd543781e6292c528811301e6292c951c76901e62da4a3d957d16960d2c1aa8af7010a544a525c1212e9a0d5c9f095ea8aff145c0ba8d130afe4a8c5b694371f0a292aa1bca4b0fc20c5cbc652a39a2605d428b857f02421da407983572546223471452a38a2e05d40798357024235d4a8392a32bd515fe2bf8b6ea7ab1e14a178b608aff1da407983572afa044c70a451782ea344c28b93d51646344c0ba851727aa50dc2bf40e5818603928fad1f50f0550de6898363286d53fe26180e6a86f0f5cbc38a508aff4f542bf836316f65064528457fa7aa03cc089857ea84b02fca8d457f8a9a168c2de8b3516d205843d484f5295650bca8c848f119615fa9eac54d0b4603ccba688e3256a4f54a1b95010226351469994ff284954062a680f32e9a239441b944b06be0d2c47192b50b460f5c089954105da0ea40d18c6f1c4228f428f85070e7a0c3aa1bd3d50a9a03ccba688e3256a168ca179437022634caa1bd74d11c64ad42a685a301e650bc0b4811911ca20dc0a0806328960d7c1a583d702260bb41d683d705da0ea40d1833f143a316c28f82d5039a0c3c117861b25814f56ba688e101a2153407988e5106e512c1af81130696238c95a85a327aa51ec282841d286e101c1e0968b18663564ad38a92a86f0b64bb953d59ade5a2c1e98cde8a2f)) (q (ReplayFast.packedGroup 6 0x4f5ab03c3cd079632baaa0c2d1050954461e68ce48eb71d6c36187d4a9db137425f54c5899202dcade5459926a072c03680c3087a0182993c4c9016e0624a7695bca5b70b2414051859b3a0f1c6b44b3b96760f1c596500781ce12d406e4d4d9a9a0f341e38cb89a9b35341e98cc099b70d74b9f4cc98bd617cc33a44898bca122264bc5f30bfa1de4b9a4c8b8bfa17e420d96de98d317ac2f98672921317cc20c85f908365b622bfc47b0e3211da210c5ed0bea06840cf8673044d01d6b1f8074846716f40b087a92eb501d603a88ad0afe08cc210890914a21f8c9fc855f296e1ba43bd8b6d0cf65e825b6c37705a6483a57ec377058e103a484c075115a15fc5bd84218466108457e93f90fc6157c4848377011e1dec374867b14da531455449098dd24fe42af85b10fc614a42df877b241e2db433d890896db52dc37482c729d62db45548a7514fa2b04b568a92965f193c8654afd88422b4a252c0412a21108611986e90ef6533421082d30cf612943f18909a19619343278c46894b1ba416686cb121212946534909a99a0b4c16697470dd21b2c3bd867b080a388457e8c451916193c1af86a924351086a6682330dd20fac3bd89090fc6483cba383770cf631a45978c470c9e478c92492690572108c21083bf11224bc40d89137190f0c140ba4c698ef61ba433d8dcb0c9a478c62d82b319bd2cbe326945892135334ba3877b0dd2242433d8e211bba2bf63268af1883e42d2484d4cd1bba53341bb8af10b623884af485b115fa06ccb998909200d2bf620f86e90d96329c35490b695e310b421588310076187411742338b6216fc3bd8c6904662bc452793f90fc614a42af94b7190e2d8c5a3841f25b60b1c57e94eb16122db4b0e8b2e990f1f8c9fc855f296e16c42ec82d50e4e5e82578c77b05b253341698b6316e62d1c578867b0fc652dcb98423398d216c42df932727f21f8c294855f0466321c04794b72a81321e2df85b10fc64fe4294855f046652dc2ec877b05b20b3406d94eb0cf605d40bd859b02ce1f44121830306125b3c8c24233a96e0b5416394eb16da08cc6aa8c872c0e3322119d0bb20be107c6b58cdb0466325ab56c41f2c3b08cc8ce532798d258749938acd0b621faca7c85d9011e1c9c53594c5154d587663482d505a62b32634cc692c3a2942b52c41f165558762d8877b283a53345b18b73168e1f8c90794b706ee4b6e578867b2e6131a696d837718d258749fc87e30abe023ca5b83772a8329b45609541155158766348ad2aa83107c0328f02a98b194c0328f0c98d34b6c1bb85b1283a533499387e3296e1dec33d8c691bae5cc470d54b79d6610aa993c5b1283a38ba96dd20f25b638bc63787eb2eb14b6e9078e2f0fd64b6a907c7e3081d15fe564857f241e0ffc202837707d6060428b86e900ea0b3471496f32f02327c6ba8c6319ca1aa4119864f24be466492e86192d5d483e03a920f2de638a290fc16713fd483e6ba94c52f0216dc2bf837707d6060428b920f08024c9c4ff9733243e166c12586bb0fa54c9e2bf83eb0302145c1bb94c52f02483c20086e90ef6318c6728c9f0c9e0acc35491e3024647a2907c5b70dd21dec6318ce50c9e0acc8e3920f2e66487c12585e70bde19d290fc175060a0a02907cce50dd2327c09195b5241d460631096ae8aff2dbc2bf8ac89ce705a47388e73296d2db6b9981588aff487c16981190afe0d7c631457fa43e0b4c5b688ad07d6060428b87850afe318c672864f2a82562469d878707aa070c993457fa43e2db41f581810a2e0b3464f8ce51aea5e0435482332302100c2bf5181ab6a460290fd21f1591584e239867aa43f2db4b798b6d0302101c90f961d2c260fa2b0ec9ff0b3605d42db96ef2c2b0c2c3ea56138d76103c3e489ff0b3605d408085b72e6647c44fd82f104960a040cf82ff0eea008449a9663253d487e5b683eb0302487c28b560582ca0be290fd6052b6a487c6ba56059aea241464f8ce504665812adac5b72e66090a90fcce5193e483e11986a92d592db603a83eb0302145c5b6921f0e7a483c563558f83660c52ab1d615061d483e3749563059a0b4c3658c9d18c2338c354835f2442100c90783d307aa35cc7f48d38a90b0acc8a2521f80ea2b1c456807516da0fac0c085170dd21decab182cd05a61b2c64e8c610d52193c1af921f290a486aab1c6e90ef6433a3bac7770eea4a7aa9ec5ed0bf61b22a62c0751c5152de0ac83aea96b07440e9805d0c7d4a86a668111242b044c2ab93db296e50d28f7c469191210ba87dc0a3049539d634782489aa701b40e582248ae3067c0d18280894b1aa486844a1894215c42524c838a5e14c41a241af845e089431d92a080eb05d40d788ad00ea531260ed79f06be0d5c60e4075ab025c4c8f78d530e8601d435286e901e61deca66867b1cea0c141b196ef1906100420290fa9907493464192849ceb5334ba38e749907193464151efae26043c03a86e90f6e1b2c2d897331aa603cc16691ef1cea0c144844e75a99a1d0ca5a8e749f030acc3824e75ab6e35bc5b481190ef61ba433d85ab18b6372c32780651cea3e0490a8145092629044194d5380ea558c6a94939ad4a24e26a9d0070e861a94a9e4c839aa60edc641556386ee16c439e80750dd21edc3bd86cb1b920b1cb999563080d531645681af0e86) (q (ReplayFast.packedGroup 6 0x22e45284b098ffe208245cd4cd05e62d2c1798c9d1172533432684d3182a2c240c08b352f360f1cba39428961350240798b6916be10cc48948b9a8ce53345a38b5b0906131421988b9117e12b405b8b089173519ca668b47098a120c2a888b9118e50b45b185a7083e564424f850301e61a7439e93fe982b50b464e4b2789a6513a24acd352b020bcc64e91ed09c23054a668181092a0f1c8fa83e5214d12565938b2b0c9a134c24a51f589a62d2a8f6d46716e9326e03a8c9b0011233628188cd256a4b5449093d2993b32741798b7a9ce7193c28d4b8397061e0a738c3b5078e4ea4a1e83f69aa71a642454d3585e6294264ecc9d05e653345284ce185da545265cc3cd161d125620f8494993b326c64e958105e62cd4adb8b4b2e2e2da264ec2f30ef62a0c5284c9b85e62d0264ac55727b513662af843709b211da642cd450e8634ca63ec419265d31ce1768c7298f30f3415683fa8ae70ee42b94c7386ca0c4253dc5a70c9a564448992b50a4224849fb42f3ab020bcc53d8c7318f253345494c7998f20d74a1697470dd206043bd8d591ade193420f90b5211219ec1b283e32e8a429263cca9328ce35ea639ca7914f52b3626c84370abe555c9be4abd8c46186423a4a7b85e62a64a1694cd28ce5d1c6d88da31b12107c32684d3216613846cd84332e3e244a1dfd611077d207e40f8814888729ec56642f385e6110c6c08a7986ba04649bb8843106e2896b8f95ea85e70bcc22148d1913a0fea179ca7906ba5cfc6b782f31af65b7455e42f391a20d74b9f8d5905e613ac5124abd9ab22346a668a248f131e249a8935485e71d0c1ae973f0b5604642aa841f2e32140c179876911a2194c67e881118660d94bc24a798ef62a0c512c35d2e7e2a4a221c4431b6d1256859933d2179110e2218a98891f2af4b454443892a53340ba80f30b5604642aa85bd1b4636243a1949f0886019424749db91aa210224ad2a1153112461e98cc6891f53342d585b10b7a1dec5128c73190205d48f897332e8e04040bd815b13b613d4a8c942f118e235c2488495091e3e8453c8fa693b727744ed8c3b1a0a15dc0104c73944a1ab4a8c8da298bb1384ae74c1589c21b3a55ec3d3197d2a0eaff86cf14f313ac3f74a258f523542511d2df02b10136026815d02be2006400882f01f128463b483510f05215e58e835127062cb241fc6190ce51fee15e864f107d15de1b281b30592354a004c00916dd11262419724846b08d40238856801315dc00485b72db20d7403a81810ef6581c22487fb02d250243d783e7075a0bec18192132c924aaa224c0092db215dc22496692c0e0d7403a818107ce1ebc0b485b7075a0ebc0be82fb1ce24b7c7394577801216dcb6c96690aee05a43d7954305da5afc1e083b10346284411d8ac906ba04640be80f3021e0404af58833106e034444e818719ca0fec05b82b11c0e51646314a11aa860f041ae811914220fec44e88372e9e5a9a508cce5055a327a2bbc0092db21fec2bb4a0d941a338415e8c14941b0ac415a8c5c8ff70d7408c8d752e760aac67282b1056a318c71181b32b4115deb6c844986ba327cb9e8d7480930adc1fe4009adb20024b038c7d009253cc5638a7906ba04645418abd0ed21d0c94d891f1256034444188a32d59012663e96d92e2631f41c596d90012581c1ae811900920934a7982c9089228945118d3919c6384c3b483132d9e210c44e96a7252a061c1fb80f501ee057c05a94f50779112602481b318fa0b24144869d29e65b64004960706ba15542d58449195e33643b497392ad911262d58049036631f416482890d3a01d4a7996d90012581c1ae811908921da418991f52d9e210c3a196a726aa4a540c38a0d142200940ae815f016a5dda224c5ab0d3a15543bd8d2d0e8615dc28184490fee34d4a1b82b523d915de46388cb01a224dca7094748893107420f95a71a2101260ed8c7d2db20024b03835d023215542de8c73144a288c69c8ce3193a1da415696cf28420fecb5393550aee057c44c889d01a2234c47784150092517c22487fa98e75b64b03835d023232e463c8c73190a53cc64a4c858ed216ac2aa87432e3250ec8fa8c85083a569c3528c9a997316ac1dc93d698fb5b64004960706ba01d40c0877b07be31f465c908721620e243fb82cb2c3a2a3265cc18107be581c1ae877b2d0a0e24b718c2d242632e415887f705a246c2b42c35d2c0e5b7c0d982c905020a240d1868f0d3a092c00a800d003a4bf42cf85b52c3a35cc65c8cf71ad21d0c8fa561d86ba0464b9f93771a720c4c4214c7d82325cc49ac83f7126635cc63e889b0aea5872004d6d906ba01d43bd968529e61fc4849836500115cc6b988d732e7a3272b98d73f077231f2b89d4f3001338a42d5951106ba04642aa8ce5145628a47148c631c2a0ac43a1936b01ea03dca1083fb0afa057c44c889b113a034495a937911de061c28187bb0f06146c05a860b0d4200229ebc6ad07ee24cc44d857d27ad5a16b4296d8adc70464b9f973b19c60ac463056df823203cc08995eb10660344b458d7326d635a2b42d6851aea0ed4714568586ba4d646ba5459a8b20082aa2c3b12d0a0eba8fac7690aaa4a6c8fa891f0afa55128c2c0f302264dac8c256d980ea36aab67c3cb106620dc0688883113a5ab60c38327052a0feab0ec57d0d5a) (ReplayFast.packedGroup 6 0x1a8608c8121164105c655f8aa7083e2aca078c17101e110561f990a280fb01f4085814e873b0e7415a82bd182d0e7667382b118cd021e6bc82b51975013604385c5009a00246fe4087809a38a402683eb0ef6060404387f11a8a0f2c1f390b0823f1d2447b8656810f153402683eb0ef6060408f83670fe2424c1ad8c6f010e0e2c1e3831387ca42c2043c0871bba3604a3b8e210b42326c39e92b71bf90a3e477945d26ed047e2a6804d023e2dec1ae94f31c4208ae1ce929882a30adc8fa411f809a0fac3bd87f116f636041ae81192e6e5cf41e390932e76047c858832d18de079c823411f86ca0f1c843854d009a0464b4597372e76210c0688063055623bc41b88e10456173c0d984c301ce29ca08ec5a90e864ea2026d63f0099026e04d854d26a223b445188e511de238444180d10ed20d441e5812126fa4e542b683270f0e0fec0c3873f02ba012c31981e9052a03e617588590389026ea10811c809b026c0a880f9023e0a3c58e804d29e62d82147c11906ba53cc0048d1f0ed205d4079936b2bd65b3c66c411f823e15349a888e3256a169407c809b29e60a3c2a6935111da228c470888301a201343eb428fa9e61aac58d411f8a9a4d44472883711c2220c06880f9013605441f5877b03020d74a2580f3023e1fc484994f32846321486b82fd07ce50c208fc54d023220dc1ae8147289616f43b483cb2aa6105207cc09b02a203e408f885681f303e4147811d16210a3e2a6935111c20344026856d29c2056ca4040f98a9a4d44472883706ba0a3a04dc31301360d742aa80f9096f4d441cec8e5106e0a3eb8f944a81f303e408fc35d02a20fac0ba91852dbd03e61ae973f0aaa046418b86e905da03e49a888e511de20dca258147004a2464849908301d621f443f8881100e237c07d87432992435c28d87830c160c1c2278767206607ec32b40f982a200246f9409b81f20c5c0a8809b0a9a16949a888e3256a047435586a0823b15349a888ed1146238c9bc88e1111603442d28161078e0ed4147409b87d62cb44b6896b16760584456878516c216a43a193a9126224ec06884b7119e4ddc0c293d50a06047408f809b0066200207cc31702a20e2c176891921062dbc2a685a526a2238c95a839d299250bc01980f8923305441f5877b0fe11056af984148d575c7ca1746a1915a2caa2f1c0f32b0d0e76a798b6886271dec1f581510fee0c4c27f874321ae50dc86885e30d422464541839c8bc70c4c2f186ab144a2a0e1ae971f26d528960268b168d571dec1f581510fee0c4c27f874321ae50dc86886a18012532424e8f3c8bc70e2c18987430a8e1dec1f581510fee0c5c17690830bc637e46f98b5726a20d74472909311de0d94a9c8c548bc706743bd83eb02a21fdc18984ff0e86435ca1b90d10b52002435286a10d565164a648a3306ba4dac24b932f10fa1d9c3b285e2873b2ca45a78161078e0ed42d2839c92332d4466d8d5e86270c4c3bd83eb02a21fdc45690a3076a35ba1cfc3b521450c4e3bd83eb02a21fdc1cf891929e6428c3c28b4d1bce37a468e83b906ba04642d293510796519464788e512460fec1898c4a92331dec1f581510fee0e7c00494f30a9a4d4447088e511da0344441883711461f5c1ae811914491f5e58d876906a20f2c0908327030e0fec14a8b0686270aac189439f873e1f5c86886a529e637aa3ebc39f0ef61224a798b6906ba424c1b28c5b269e2cba1cfd4f31c350e7648e941f160905465418563026e24640a8804d073a509c67e439d8e8616a49d48e71126224ec1a580d1119e4ddc9ff942e82a32a0c2b193191506509c2e2839d02c20f1c1da942102a2002468e41518ac616b40869435278e189c8f78151029e045c6aa439d923217141ce817f15050e760048d5a851f1ea49d484b726ee0e7c0c283f9073a1f0439f8683023a026414782e904aa1f5a48ccd35150501363a185a90a8e13d42de876906a20f2c0908a11287655f448f84130066034444188d30ada061caf9804c81f303ac172891901f153de11d83b0a9d30024522478986ba01943298788a9c32c6ca108b2aa963185c0d84a83a5422d5c1ae973f1ac62a0c6f5936b01e651c62d8942295070fac3bd8a83156951663bd8b7516d21a943a190d1286e435aa1ec0f32af9211e42381828957131425549278a9a4d42464c5a9285d054e3a185a908661544493851b0696054c0ab80f300c650bc4648458924f16a42a88921124e4ad496a942f28ae03cc0318150a85316a49d44c43988636f43298c4e9887193c3268c42a8430d449c1541f856a0fe29ffc11728e14f6e9cb9350a7af139c36753d3a9ee23929bec76902420c8c44393bd26c24df29caca11123e24a406893bd26fb15b42ba85caa6a316942e5533d8b4a4cbe2a6958c99630f341e58cb0918b1c0c46284b0a5bf1474a7447d78fae08e2438c76906a20f2c09083270f0e0fec4388186a543171400452958b561f042bc849e87fb0af41fe48cd89a623328fac3c107f547b626394b086e315341a883709aab0d2c4994c9d883e3272466c5a7083e19344664d358b624e52613cc270c9e355264ec5470b4e140a64dc107283d3056311842a919b15444664b5ba87a0fd25a3c43709ba5ca2004d63f001122e62d583b92b5512562d593a880eb1cf428d400980ea002464d82f3092a))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac1a5818107da2d84b7983e4851f105483a422b82a65bcc0e4822b05ae06041be87a28457054cb7987fb02a6519c1f885512e8a08ac48c8b6e84571fec0c083e303920fc40a9974505ae419c84390b10dd2154484a822b055a0a3c32586b5214e587c38888e111ca23b485680d1110623bc451829b10e2200c591428fae8a519c48c828e84570b5c833908721621ba43db822b0c96192435a90a70e221c7485690ab0d021b5c13586ae8457519c2a887b7051e42a4173973d04551fee0a996f30ff5200e08c8187254a034422888e12c3d1426284944b0aea5d223fdc1c905ae1fea35ac2d720ce1ba40ed84410f6e112c22884d1214a3a8403c821b2a4e409c85582670d6a240c978931b1e611fee0c083650f47418c5a183ef21091e2644b88608e9310ccb0f88e1117e542236dc00918991ace1e380091ac5115ea9588a085cf1ba485887230e1e1c5c85390ad2156132c26886b2839358fc0e442058866133446241c983922bdc1f881530db60724ac0835b08821deca33867b285a47c43fd41c98392054c1f8898506ba154459441c986ba04641f884410ef6054c36d94670cf61544329806528f21e248469737028e539429087670eca0e2441c883710c64b5444e84570c263a9c22087b711e20bb484d907f05ce220443b88030f46223c42e8749077a140415b8c79201e0814b078043039123c6a338b2f1af51b6e36d835b06ba2bda36dc3f102a623c448346b38d021acc47f88dd0db52d0e1f29086920f2bdc2a886532de60a3e4568b6f16d22cd494c8c4b051e2392478c3f11686054a357c6af11e2241a5a1c55116a22ca45a18c6296532ca46194b518aa20194b9b96f3045708ac6ba4b29878e24623fdc653088210b485a8b290ff62d8c20f8b5096535a9459440ff9d5e40cc0f0904681e303fc0784cdb82420f2c0c34c9ba72e4a62647c2b107f532161f1974521610fc6b1f815307e216bc96985c5001237021f8c1532de60fc46428009169d32161f88d4d02a60d742aa891982ea27fc079815b0a110fc64c2891887db0fb41f89064930b5bcc0a94919923226143bd81812d220f9485887f509d25a444569095166a05841d98c4b030a02cc4078afe98970344470929916d130a616b95d8983b47c4ba84b61a77e42525a6c1a503460ea24c2c98506ba15345a18152968b3acc2184b43a9e65024079944b106e2394ba68b3ba53237aa597cb25197926161ae854d130a08ae456822b1add2c961e693ac930b0f1cb8f93ce9233261448c8b25001236ea596d71f0a112c960a98b4b2532239441b88e101a204641ae944b26ee03cca048d58930b15342aa8b44923322b46e5415382a6013448c963f167d1e0608389848eff4b5c9fb423385a20a220a9c919009a16f41198781164a2cdc6c6856309ea1d0c2a394cd1b062cb46c8864d02a6340409087690efe247c46984331b16138498c41539b2219342b181292632158c26184e102a6362a596c56309d64c6222ac433098a11523c0c233123201345928b370d9e139c6c184e11b1610cc2a884eb1b22193426185ad0aae1e04a3b810d186e34041aa9714964b4a841194b0580b2075a57dc12107aa4d6a55fc6230c421432541c7f1212525ae21980b70daa231248cc96b123112de2668433016e12da53dc1b305920a22539c6a7213928960048d90901315541ab8769101125b624088d692d708cc026893185e6365a48cc04d1b6d222e1e8884890fb21f44944233ac7e08ca43ed3bd124d145e2cc817a896f0f4c36a955a891f0edc3e0423384662d5c24794f3096e0d2c026877b0302002448c82330a2d2166042866f2b4e0b5ca084517809a2d02247c23316ae08cc25b834b009a1dec0c085ab0012153424785170dd2135435285c92e42238447188e701a24de448788ad16562bec0b087a9059a1eec43e84070efa2c6c1e087050dfe04840c4829b160d123e0048b252eba22b459c4233896e1dec1ab82331116123c42c8d24891f01346c785a5091e576a445c23329e612dc1a5804d0ef60604004888b1233145c42c86e909aa433cb9082d31839222e004974d091f238c95a94f3009a05d407988c91b4508ce25b8233091e37cc1af834b0b4a576c47080d111165a2c6b148498b4a2122445c3c1080e0b4c60983d31851123e0268d8f0b4a576c47192b511c20344456804d091e5c7c46448578e4a1fda119c4b706be0d5c1a5804d0ef60604004974d11c2238c06893790466145c37484d52e4222b442b887d080e524467a48578b560b341698c0d2eea30aa119c0092e9a2384068804d115a123cba688e3256a0d7c026877b04665324a6b88c9184a10746a3813b2b4e02143fb8eae896f12dc5ab888b29e61e1425b804d0ef606042d580091682145c42c84d52e42215a47bc769119b50f40ba488b896e2d5c25b804d0ef606042d580090a9a2d0428b86e909aa1724b9088e111c62394068937911de22b45958afb02c20b3443e8b1b0ed204841e8878727ea06243278b4301662bbc04280dc90fb0d8c867485987ae0d8c400d7870fda102a25bc801096e37ca247c48f1a9512de2aa84b6900315544004857801201343bd818116722c6c28b87690dd213542e488e511de1e1c3278aef06ee0b4c8674807859a101a400c4b700111f5e2d2974a8f07134c53d473f8a8e55b2355c7431199) (ReplayFast.packedGroup 6 0xa8a9a7c497089a10928e4c24d0d9141c62f786769f871c6c9a74f67a97a0f9a214c42920e2571c7e7442988520a6c154903688533f1414b8fc2832f0054006808881f73d9c8e4827504be3d02053c501032e184c209935d03625ddc053842901f54d762808797abda2142237c79708de19ea414c02926ba019a04cc099268602ec414886a85d30c641744239838a001411c53ff869e43ea9fec34f2b254fd605b93f18242061a9f1c7eb2b054f5635282b52e1d4df695a937c82d705ac0c753d389fe107cba38ea2a25b1384896482fa16258248414429905e10a29e7c1e103e6452a9e3cef5089e48da9d6c43908f54e862b2856109e54e56244934e9857193c615535dad0206b22efc54d26b9039626e80e485d34c4c43b81c70bbe0ba29c6d38d23c61bc48ee538d8dea1bcc93a537da71a04ba0c4c16102420f440c45361808a43e6011806699e302741254537a1f233c228ec51d0a4611621b8c0f3029f16c4ae24105829e055c08285350a6e049c1b8535b9cae39642ce48718b86058c438532f8a9a173a1b6c36d286519963b8876f0c061d2c33253098ad21e7296bc1f526354b56025829503894afe02982090119446687b910d03d2436a881c163032543e688190f904c609947c850f9a2063de413790f8a20709c413982671ee533c68818cf11e8609d487c4cf184d633c2881d1031e9e09a488c443f8c7e10fa95ec69704894a962db96c0a527058c4ff5185ada21f4a8b4c5bb0b46547a195c3eb02a50bde1e493ac836b0bdc1958021036a08a2896c0c52e2216142c484bb0a76063a1c1c3832d8d43ee1e1942aa0ff16c4a0e502789d6533a807c68f266d3d1e1c583e8900704a43b983752e5d1e8e0c381850a3a200a258c8450f46230c28c84b09e0b16942e64ea78b4a123a750d49b2d1539c626495bc9c3b5d14ba1409f8b32027a446c5432b3d22062a1888090b71534446412f8a8a04ba416c70f10b51a6634c90fa8d230d5c34845518aa220b228fc19f0a3d37a622094ee9bcf16dca75411182224afa6ddc12b2bc536362a4949e9b1716acb7a436f8ab61f743a9836e9b0714b4a734d6f8c7a4d4a6afc1092761356e2888e189aab0f2c6a6c3cd196534f69f185ce9a3b19b43d04cf184da3d1a642c7bd045d1f0e3ee87c298f34f840a04c4d8cda08ba625c34d07f52cbe1b48b2e923302dc48c4c29a77a4d422bac833106e03444728574895b54342564b518b4a168470e4b43a77a4d842bad5db0aea51d2597c773061e1e6c3ce861f0a6215941a293a127e12ca633584788faf153c3eb4af980ca4a4a332c6650f352a7e08c8186944b153c9a849858fce0dec204496b821e05f2498c4dd2ec524661e68186920f0d94481c1b3061923fe1b2822e91e30f4c67848c586b6323a448c91d07f5149e1d9852690e313e4aaa463184ba45ea2b7c11906ba5cea293c2ad07f1111e1b3830c86e34aec2ce411f834a5d5207cc0732579026e07c83510a9a04841e5892307f60dc404d8769164a0af415d811f0b96173c2ba86fd28aa15b208fc7690242238447280d1110623bca838187064e1e1c1de804b0c66593c44840f98a9a4e541a883cb26fa1ccc090892307f6026c3b485bd01f2172c94c85cf0aea15bc2b6884311de22142938787064e111c304863103d2047a07cc35107960fec3b4812111c22394068888311de541c2b6818710e20c9c3c3815d00960a5415b863301f121ee94c887a91571ea42d2935125621f02447c3cd14ed20be41788aa9103168428144fd89fa13ec17c448f8f521a9c24748638ab211d2430c66f08e9178e2a6864d05ce135c47285e3105920e629c8060825b040409648038aea17223fdc8e1292d1e8e42280d111862384afe478182264ff42cd81768cbb197423c46b58a9a0d7c54f46b39842193c69e46af89964f4cb10464b9e0a44b40f0916889231334357437d8c9a171a189d41b0a0d01f61be807c851f0d9c083814e8307193ca304153ac7e060c24881c91682072449881c9051e365c26a877b0dd21fd42aa8153115a1acc1898da3010a3abc09d94a90e7a4f92248c183092207243258152892347c445681c909220b5c35980852b4e30a4337885909d24c243248365045251ac39646b3839222b4359828f1b2e368cb8f947a8d6707246c446af855e25aa324c62308610c4e45681c92e3e0c4a248cd131b210f8e0b4969a83070f8c0e481830b8a10560048d9683071ba40e4877b03060e2420a87f52125060e45687850392060a1f1c1c9092210543bd838903920f8c0e48153115a502407986490c971714a338a248c931e141478b410627512c41b88e506264a646c643e383020f8c843965f1a1912460e48db102a622b40e494670f0a060e5a081c90c920724147815303065024aa180f3078214220c1c11903920a3c0a985b71b2e5d3447088e501a220dca2580f302f2056c0c1849103923542324c35f1881105647e8aeb06ae306a147c0091b1d08ae1479092839307243c0822a86275d34004422b930a08ac189841487e30ecc15d83f886270d74b48834b03920fc40a9877b03022dd432683130fea171400483e516c2425485482c9043256d4813905104ae2be220ac22b03920fc40a9877b082a1fd42e2800916ae17142a886b3123110560c0909306ca3212173c4d70b9d08ae0a981c905ae)) (q (ReplayFast.packedGroup 6 0x4da4a33912d1946324c15a864d26ce0812a52c3eb039229d2a38d3b919491eae0ef91b48e9f1d3c3d54d1d8ee60dcc68e451382361da4a2f94a529a904360868512a8d3158c3f59380a88703149654d1d8ac21f9468e53f588e61e7a9b4cc8d299a29d27f4c3631fd14d9e36a8ca2887f4c8c21f42ef8a8a107c262843305dd4d2e3b9853ea08341040fc901ca5f71dc432d87a08e631dc43b787312a7e1cba75aced71d8a077475a52f3ad6a0c3a96fc353228943ee8a881f5228942861ea93f4a0f3041c08f505d80ca51a2759c03f08591d4eb1187530b663acca215057a81252bc1f4505383a659cc0e885f300160652826c4db2a493bfe20f8efea0974da40a248a789364bca44bd3e127f920ae3768635094e02ec36c889710550ba607582e8902b1a7469a465780d2205440d88a711be109435486569a6b34d47978f2904be3cda80fc71b2695048e0e38d350246233c1268625201a3a6412e8e9ea01b00e4b6b48b5807654c2091c123038d1e6629c8798838f071c80f826f209d071e12e82592049048e467824d25f61294091877b116a097469a90970c4a05d401e830b037e428417f830503b6081c10c861320f243ec81d81c7253522d664392fb094a414c433905d0c2634d431281230ef6233c12690fb02ea00f40df82ff03b6081c10c904b206a415c0e3c6330632113c0e34123916a048c82e8867861605d2091c8b50246321c8264123849a233c97d8d35116a1294829812320ae182c227862504061df40ba803d037e0bfc103904b10ce40d245acd3525f6129412e900d116a425a806c8cf28e21f2485148b584ba09344678d350246189497d88b5007a4b7c0df90a121360bfc18281db040e184c227907921f640ec433c3190c66071e0e388670cb122d612e88b52019048e38d8219024522d612e88b4a5f7233c97d8d3528e21f249b35471849a1b2c38f9367a0be09748515355842a1e6a97dc11325f54b7e126803d1a6a18940df8305043243ec94d877d20ba0974850529ba0ae097484d50fba09a09748424d359a6a416412e909c9a6b09d4130904e940b435c865877d2125233e4678a0504d2094c8274a059e5e094479448cf919e412249ec5f70d99233e795825d20c922d645a90a090fb140c43e905904a2427245ac501158121f61358255209d140e824906f04be41920abc08102ad0e06b8f814286e32ad41b8832b17c90dc655a8a05140e0dc460e8dfc86e322d41b88dea809b1edc026437187022d5c3db85470e860dc46f9929911c623949bc88ef285228446b18d25260e01345f2437187022d5c3db804d17ca158c0838d3506e24d9a1c0c7b70ef60fac1ae8555116a37ac3a185a9009a2f9443e8d6306e250a41c0893b126e37cc41d88cf11de556c28192df0a3637042279354916b1edc0268be5140e281455a8111a5a2044243ecd9710fa2d5c2aa835d29e64e1c6f58d250e861da494d957b125203cc9de9471124e37ca43ec16f260e34d49c48d251be637ac3b4835110fa1cfa1c0c5c51bf6365c1ae8a83140e281460e8ab486e3358c6fe834b070237cc1b88be52e7e4e0c5ab83671a490e061a583b50b521ea494c939911c60f0c9bc8d250f7e0da43a18dfa86e30d2c1c08b5706e234941b48dfb0e8624f4a1443718a9243ec44e883706e24ff21c0c34b07020d9c6fd8d250a8e1d0c87d88b5142124f649e88a3284e334aaadc55f29f21fbc9c0555782361a42aaad0372042078474d44ab895604baaa6c7e12b750e1ea5f853e82af15a41c38156821316d408495c4a7b70ed49ed83f8aa730d4487d54c78ee60d123d5c7ab05e1231e3a194c68957231c45f84aaaa671f8c2ec552b8ad20e040aa55298eaa1f3c99a935d2a9a1e6a97cc11325f1549e2b087ee89171a4c24548d1906e2342a84c161109153be8f880c0a9d7159423e54e798660f4c5c851858b6e4612975d5e72bd1466e0d281a1067d08e631a8687054208e2480d31310ca4bac2ee8900a1c3088433b464ba33643840f7864aa337069c0fd864a9da7466c2278ed2a9cb1b043ec96c0a9c318643624527878a149a09fc13f0b954bbe977868f122a0922a5ec75529530dfca99549f8fba5be43cd840f0d3a557aa4dd2b51191114e24f86eb08a5525e09292ca930326040268a2e9b5b31940268b8a952b00246d64a5794ae002454a5391820e54a2874d6ab13ad32d63288aa4995305fc216439b84c243a218eccb517360f44655429d87360a7418e8ca887bb0f749c852cd8b624b32a4ac7e514e14d1e33b86750ee64d1aa48c0f3295d003e00782f8a8ef0f641ed82f8a8d749443be9248a8c31af4ab9545d829a00dc10f80d52f3951663088273263530769688c1c81db05bc0c89103021e03b40bd809d2bcd515611d8020a87b0f64205543589aa1732614cc291275176e3f585daa85f4ac4afd4e799cf252d48b2542b8d821f64b7b445788ae0fe2a13c3b5078a0fda9c7c773271d508602f81d4a7ff16942a7845727fd507e15a83c507f1506e2b19318a74b0494083838127494c1e1ee9494a5731f6498340fda57203f2a08c131252d4ee62b087db277118e63e8879b0f3a18e4a3752b9824e01cc95c53bf82360d5c0a146af8a9610cc357535d8eae18643cd5169898e57ec8b488e091b3104c46c4b6196c24efc1f6908490d321a448042a38d0a) (ReplayFast.packedGroup 6 0x2794019887108a6123c4b084171d62569c2a6897506e2265ca8988e111da03444518091131204c494b83c1118a26d2247c033091e132c01944538066114c24784cba9f23ac44a9448f945a0bf6a6682fc88a721c401989e51416114c4e3896106a21da42a684170026007c20c801d003213a4247889d114223bc9de87872532544c322886313f1123e274854d0026007c00e80192a72123c94c951313f25364501448f86a21da420b88e511de20dc3c3864508f2018ca6a897488a700cc758896085fb105c00984190032157c43084e52abd07261e1941e806700cc17e81c8882325fc00489fc85fb044c2d984170ebe14520e4c69103921abc50484ed082e1fd4b549264821b1a4451640eb899e554447288b311c622ec2d0854b0866120c20f84530e9100ce34886af039231a44f28a0b08221fdc019810d05fa28844a089ef16a228dc50b84cf2bde1ea41da88e326f24ea43e0848f0e8a1d0434f899f01d6194432386eb132a236c0d9884b035657d489f42fd8bfa17ac34886af13ca07243fb80330ec631a417e89eb144e5b9450942fd8bfa17ac3488a0b0d5e27940e487f7006604343b18c69082e133c17e89f114321934aa89269251223942809019020e25cc1ae958685fb282c35789e503921a443fb8033021a133c42d83b50b4a172447188ed26f2228c9d48743135504364f68a2f143e28c450a84cb2aa21d0ca1488e280671abc5058417006627b45178a1f1462132c2d295ef11c623b49bc88a327521cf4086896f06ba509c4d640338d5e282c0198a2113de28dc26795ef11c64de46c58a00806716d401986af18d25b844b3897301d70ed4924403389fe1abc634841706ba16d407587a9076a044c28a873d05fa00cc90e42fda6ca27aa075c35d144e178c4f840338f7e105c93485fd0bd6530417e8307203247ec9249137006603ac1d9879703611efe20b92690c26185c9448307226d1a462df838b09f216c434881630f7e322a438c6af14711efe2d8972d10e11a463578a391312054c4b045138bf217ac36241c993ca1abc28989610b7e0e2c27c85b128ce322c0b181c91471144e4fa8a2d2ada282c4f286af12c228e42a5951311c222fcb1580b311ca20dc47788e326f2168c2dd85fd0bd6072496594970a62045c09886912e021d8c28987a9076a1efc3a189bf27fe25a2289c54b12e6271428984f514311a460b185b726fa28744e3869112e907260e48988937f105cab589beaadb27943578371140155ae089977eaabf022423b55358e86277225bc161096d53be2ab970090c3105c20c855f09ca218295bc543256d1abe3578960933b2384068977912951abe357837b13f652bcb6987e7071617e400e85eb0d8a2672a57c9fb147a17e42f589a50d9a0edc50386ad21391abe35789e4a93f16ac2d394ae9a3b428c82f839521051ed6aa78ac08d5f1abcb1f89748d5f53bc3578989078e02440b0973f109221041a78359145a4de44e389971a3a28d46c58a068d5f17f41c585f929de1edc3da83b5141621c42cf85b10b6a28b450e8a0727fe271ca4f85652a6a27d4b54939928f604ec357555b89d255aaa9fd577219553bea778989252628f2a9ac3c5136953be04880d111c21444a778a2d25322872a77d35f147952be20b8a272c46284aa0fc1612a9d26aea0f89aa87fb0d641fe54a5883e3c0aa14d3792851231eb3496b08abb1534463410d8aba043207dd6c501f5527e3b985c302625cd22c6c5930b1a14faa42c5892d7551de6cd86d5198d4f8e1e38d7a8d731afc35c529b8ee61fd2415c681105524be219841f125d47ce01e81bea0970dec3aa88e7121e527a66bd29b1e6931de2a2904b025d26ce2d893e2901316c42ec47538ea629f22adc55b082e588a3a9c9b319ca1d4c40487eb19d120269fd8ce88ea70f6c659912d26ea533467687530236335c66685bb0866193440484f52ed6337a3a9d63f161d156e2ad8752936758fc5878c770b4a26cc2a694770ed20f641ab8cbd0f525dac66f8cd329461d0ca1d8921267a125cb764c77a52633ba4d9d29319de58fc0b191f328ee26cc16982cd18ed26cea4283d9081e32f48f8976b25a216943d489b3136a33b466f8cd30fce33a4afc86a511c64de43dd873d02ea03cc080947b004233349ce80bd0aca14f407193f501b952161bd8ced25261534a3b8769069633bcbb58cdf02ea03ccabd53eda8a24fb2a3bc3db196523d60cc863511e947ce2a7854329022c1a63bc9b5136631dc60e8cee98ef47c41ec8c7723e60edc65e51f3a5a247cc05e8021020205d28f9c31725a207440b183d918ee4b2c09594bf02f6161495982451cb624142fb853728ee100c1ff916123e60c649044c7798ee31d2a3cc64f28f131de63b89a3134a53ba63bcc0d2c7e31dc1a98afe98ef0f0460681c32c7e4d9c57f811b290a31dc65283271106247c39f976b1931521660681c3062e52941bd91550fce100ca428ca2a94b4b440e85479899e177a0abc12502ad4d9e9b38ca6a8e30d3c17b53679346269460e4205994e08142d7940c98ef1da4652489f913e1c02468c8d1028d08161028ca714ea2e5463b935f194931de9b485c502a61f8cb828c7702422bfc3b4835728f254d48494c77801231da102cca728e217141028c81273e2e540048c90840b51c463a94a5172a04c496580b314ea))) (q (q (ReplayFast.packedGroup 6 0x533a18ec74319390a9e4a68955056a252a04cc2a70131029e70e831c806300c405347bf8b521efa4a3c555277d156e3ec855a85df169c17749438c1e4d3a072c06f01c9250613292d69233536496749098b464ada46dc27d2649231e2d1949e90e300e495f421384265a32431c90900651646b6d8032813f164404f40a38146354a430d31d0bde4cda171c11b05c515468cd930e8a8f135c2a843138a8e0c4a3c1c5470f052096264970e8a3f0d9428f47bf8a8e50ea284c54f0a111eae2d3956685cf152c17347a58a9e512a3cbc0852bc91c0e38196192aa11de6aca81d900ba4c8a3afc5b508611d26aaa875f0e9240723afc1e703ca3ad23a4c1f120711abe3578749255207fc0fe8eca8e931abc762914504024542357c6af0e92079c0f48ee68e931abc76b81ef23691abe0f281ed03d63b7a34fc6af0d3e44640f281ed22011abe35790fb03e207e48a446afa1b643640ff90e28d3f07740f187aa8d233ba40f091108ceb131c55c46018346003400e809d032905b6b85816c8bc742fc24e90b28a371844b1a4193a192064c37786f3218d064e83786eb20d905b60c9816d048514567aa8f7b05523c72287d0d9220a0aa47e944ff81c639bc06e40b9809602a405c8825103913e627c9045052240d227cc2970516416a230c78b08c112be81d9065052e427a247d0ab2102416414e9042870b435486286ed21a10e0e5e98bcd0e862f4217cc3d9018a574a0c2c0b7079a06120b7c1b325b9043693a927b0dd649f2019c10d0065055e3a1851a821b0be4a7981572c7e05bc17c810d0ef6282c2fe85eb0ec63fa424741918e862b020b7d58105f100ce0b7803302ae0434026815312b105be0ab803302a62532086c08b05f103362af9380806700cc4ea819113124e1c4c4816f070603340ab810d0a6216c4b80942301e628f44e389750ed20d5cabe8a1c821b2624086929d13c904360ab877b1312170c64b855702de0e0c51e89c702de1da41a88a1d0b625c6a066c9890b86055c3bd8125019a06442b1810c83230e1451640cd93120e1401989cf0b6217cc0ab877b024a170c2b197350bfa1de42ea8163024a170c2b19735003a00640c8818f065e033406b950a870b26241c2963f006612bc4ea44e58a1a0c2c28744cb8a6e3032257c4af09964e1c0ab85c5091e282a265c5c32d7d12be94e85312e010e16019898913aa53cc4f28a071416055c2a6951311ca23bc2e196bf09ca28449c389c682af00cc4ea958102ad0e0e2df841b09f216bc4fb4157945a28e450585f90be625841c18a0705f2055c37393870be600640ec85a3098e556c4fa854b136a17e400e87490b92238445f962b01660a9c1548429206a0b441234157940e0e1417c8a0b0bf217cc51a86dd2c2e26d42f985c300324e1c4e381d9095e25d42b4812502ae5cd44cb834d0386454c3c69172895f153ca3893972bf10e1617c816f1416120c1c28a3513ca5c1c1ec819312ea26d4059854f095e5434afc438593ca0f6416c89848707281c1c18a351416131c2d189890b9a238445f94c513690e0e4c48a0b006628e44b0955b13d20e0c1c289e514722584aad89e91416281c4fa89c70b46152c09084cb0b910e161c2854f02322794503951309972384068891913690e1646389748707556c4fa89d50a961f9c16c8a070b46544c47088bf2c5602dc1c1840f070a258a1c1c7e728b60e0c1eb898b15f2269a229d55b13e90bf62b2847a85f300cc4ea41d78ca2515a086d387192d022eb3496be80671abc51c80330d5e0e2cb1f8453021a1fac2f582fd27f617cc00c82f9081e05d41bb83050cf20d8c0eb808a85f316c43f585d927f6004c2fc801d0bd60b3c16a8721049206fc07d89488117004c00c808b11e6251a086ca2d08a604340198a0b09961f842db854d02c2397417c954d0f4a45a450342f9871617e42fe801f003a092468e82f906c652bc4b044cb821a58fc26588e1124e28f2265c0d112ea5de44da4453946a04345058453099e132c99788e101a2541c4e344cb8996282c22984cf021a58fc99788e111c603449bc897500665a2cbbc83c109fe17e42fe85f30bd60d8c20389b1059a3a9c4cc44ff86c627ea265ca0b08a60434b1f8943099e26749974453945a1abca7785fd0bd6132c3b1845309cb28743a18a3c899700cc3f186af0b6255e463490cb146a19344fa4453941617e42f986dd2d6e434a086c989021a00cc505963f281e114c9cf81630b860e2c27c8c8b0b6a123e51e89c7145a25d45038a1d0ed20d5c26387432679114e01987e1003a4e7c2fc838b0496007c2fe82f91a39043608685b1281a2622086c989252600cc357801d00321fb40869103081a03342f585f90d8a0e2c00f85fd273e0be400e82cd049626848be410d8bf2170c019939f08a61abc24785f30032075c0868c970dba1d4c0c683ff0851123e2f984530d5e17ac33a810d0bfa123c3f697010ec62812247c48f0065114ebb5803306ee0434229848f93f62582229c03306ee4e7c35785f90716007c2fe82f9082e180420c801d0bd61fb43b1840f15fa0b4c979824909e211d497291f8821b00cc357838b003a006429892cb019a0434169837713f6433a086d2930bf2007412580130bd61b14b7e81bf01f62692019c10d0b8a00cc3578a35141617e42f986dd0fea585c86a40339416) (ReplayFast.packedGroup 6 0x106c21450e3878e211a0e5c13303960d1286dc54b0b95434e26294d2a19301941ac8e9ca18f2edc1e48ba4a1571e3c956508da84a5c72840c7d9297941ee1e28a7c8b9b131c2e695be80930d640244d679af632f436a8d66a0db1dcc1b4879e8b9b54342e65067808211e282dc4bb006522de35288b699c30d9467045bb8b76547a82cc5890b3659e2605cc0b061d1dde11e823b0c0600843bb9662855b0f341568456861b042c0dd830ca0a31344a275043856232ca7f4c7710ede1ae27a6c7d90eaa50ac176946127d9140e15685029dcf09cc7974e6ba8f637726ffc2ad14f9325669d8c6303863392644c66b0aca4b1a625ce6b296a451231fc63f068930ae0d995151817511c186463f8a7e18fca104b09856a29f250eca1d180519060d0819f044903c6994812905da03c41a280212ce208ec320858d076129de0998935265253da50ecbe5172228745ef4a35839a089a50ec6512b39286e1e482b11895244e21984c512252856311847893e3510483a49e9a6f64d424e3c2b5057a2df2492c2b514ed075e26681d6916f1354380489f856a1a944f443f589921b5444f83f4907b075c032883d116d218615991e28fd31be485e477f9bfe386a3b0cc2b1ad513c6bb084f08dbb0b3436e4731816639c236ec3db06c6101a286ca1d14360082265c61f0c521e7a214c4c100650e9e398879a867b023c774433b8a7a14c41bf866d0f3d0ce68e9844f1dc507c62d79532835f13341af877f03ad002e9eb85570b5a13949eb87e90b5a50740d795ff2df607c420282cd0016485208acb0918d5028e0518115222e09d47a6411584e209cc7c740a39f6244d4137924280171b2c36784e10b5a4f5c27b85bf001a002c19c80fb0146090c962859d074e045219cc67b03da3032005c00b0aae13dc2df94b503aa18fc19c8115822a0c320f8d3d70fd216b4a0e81af2df6155c27b85bf0676322406e833d084207c41b194b488430a24210828083e319ec3658861049e30346058a351dbe3b9c0f88eba867b16b42ab833b19124f5c3f4941d035e19ecb7d88f320860cf41448421957e292219ec6cb09950cee9eb9214835f16b4a0e85910d9e13843f4855727ae0b4c1bb842109ca5bfc0d78c95142a00fc2f285e70a1a1b74b2380d7067a3fa455f96c3124a5bec3658245049e0cec63a89c7215a27c4833433d85a6546a0d7c4e50ec247bc0d7433b8aae13dc2df86e318ea10a419d833d087d139641884e4a08b17c4a8d4b8b80122e2a0ebc55300ca075a707ce0f0daa33ba821d17505023032820c4d12c3d40d601b80de827f153c09f50238b120ec280cc7690bbd3f26b39966f01b93db602386332b8518c60ba87e10b6e5b34a0c4293852647143188f7c9d8b106c7624eb18b0a162405242939d62463c1348f6e851b0a4c8b2828d22850a4e1458293233112e620c841b097200ca7b1c419083600cc2718f1c9e831ebc95e4f1d9e3a12e23ccc52d0f313c76a39954709753c16ac281be9daf091c05089fe92cf169c4b34ecb920a4af43e94ec588321d2c01944498b76112275ac7552add3ac612982511f293a9e07985089cdf037400a800d1c3b13a4046474b89c612ea332c56925f61d2c332930889432054847439b89a6107c250424f849e0e6a6a9c2432e1602840c748f18a9a1722383c6890e0e4cfa1cdc8f11aa609cc1cd4d539e86096c7b14c9d8ee60d1a64bc4830f55322e2f294dc98d30c6483d4c679836101a622c169075d07b60f69041207107b60f6908d03be40b20f6c1e303da408a60fd3e706c1306e16682c714d92c26633864d18892be6a738c18824f0bec0ba40f9824e03e255cc7692b490bd617a873a946b28d40fb81fd220128d68da81f3221928c62ea95270bb128be2d28d8b09aa548a513c37f010a52e2478c24f22f10b8e41b82e301e6251a0b9c2472a8e09140b9859c814f387405388f1079e0f545dc48f191e22ea250fca1125d20d361ac834d163d28660b083c7123a0fda50bc5b725552856b7493451929284e41b889d05ee29f2212c60f005e1092508ca1115d64ba45794a119422306c1ab8c3e94230d3c9748c1e941733341e68bde941318340fd929093fb1794b3f4235804608d24fcc61f043219da2f1c5e31e6527de105963888b722c422d4785ab361e142a1854916d527c6148829b20a233c47e449ef89aa50bcad949cf939e3b1a4f6c6a51b490a7614e904693d70194a45488b82c2222a30dd2b10f75143630e861b0a1927a69c287c0939f273c8ae49d58c4a57824e7c1fb21b924e635289391b15271eb4e8c7e8cd30dfc33449c587164b624cec46929a11ac63778681093a1ac20f4c1e9133926fe0f48b09133921761b0888910b926c600a86e4935b13dc29985290c92305401d847c935712d4b2246158c2a06c22eec5dd2c59269e1489658933f16542c1817a933b18cc96a4999807619224cbc6190e3219da4cac5950b0605f23c4c70d0d121b8236cc7130fdd18d629491a484ab18d4b2a87890db1093e127826504da094c879424f84aa3d3c1278f6c84ab09541338f4093170c2c07d49859296365a4bfc5e50bce1b7a4b9c1bd050d25be27b97888197006400e80ca92cf1514a094963a80e3c124a6c94d1f4e499424d926c929b253493d84991f71253624b849d1f5d252e1b88dfa87470e941d1494989be)) (q (ReplayFast.packedGroup 6 0x3ef26e2d46b241124b62f885f72a361c5cb61452b8a5624b232ac1e30ca92c9e2a28b269b77416c6dd410b898a042a6dcc357282523f61ac88fc8b5b36e46e244e58b5a1392a38c02326554cbe303932e8163015c0584f4d86d23d323bbc1a30eed227e2d5889e907b154c41e4f6d83de3db2332c7d90cc917362d185cc9e9b42047a6423583de08d2a33c4c301c551865448ad128ca29b2a2dc407081a0dec3f654579c1e38ba03fc56700fd21eeaf5887b29a9513e0ea833e98e31cf463853e782524e3a638c7e7295130a696593e7220527a61e68c708f2f16944f4447f8b4a11fa3a6c35313d51c0e26786d50e0519be3a682f088ff30a4aee42cb8ab202143cb866f08fe0b2a9f0c14527c21722a26c4f50b522352971c81521a124b62948159257a4b8a0aac00914b9042e20f85a7125901fe1b38129021601fc0aa544783c63b3a496c433125951063b9812906ea0d121a0c7430b521cfc1a095dca66716a4999543b89c2498aa17c65126e550aeb979653015d50a60898ac095c32b845bb542780a602322bcc5ab025e1eac4658579126e1f02a10cae300122d5a47ec13711fa0d4c684541f987e054c5c04ad795ae054c59e4415882a36d2a0cd67311e52a5e0328c7694af295c54b48b9825e1eac4658579126e22e2a09c7692905500e3a18deaa7f70f145d2529591764de494a53e9992602dc73c53e782620f829f1cc01001237da570cb5500122b826c8c1191b214f5e38484b8a69302cc54f53338b5637aa95fc8fd1421105620a8bd4949b2a940328a4c947f4afc51f4ff1804e07ec22896831285370e7f88dc29c031a249a44ded8bca37b233ac675158537b62f786cc9b3f1a3c13e86251e092afe55f8d9e9b9b02549b24dc59b8a37346f684c51c0106560d181951ece4ccc1f04dc3a4723bbc227922e9b7336e46e1416b84a63e32095c12b02d54c7e0b19402a0b7106420d905a82e71a3c0b989049cdb0c14b6a4e65802a4fa271ec5b72d7909161eb824484cb399473682651c7905ce3d781728d63190c9d74259a226461c12c8f888587071c797429b8c1e0a6c377826d0d624c7c161534784e63e52105c20b0c3e398e731863b2cda017c9a353d58bca179cb4781d4a7a7093412348398a7a20e228dc51b008e5a0a49fc051127d4f1e00081c4870f01541c353bf808e43e29a3c05d268d4e5e8f881bea21757a4885532186161e6a98dc61f0f35480ea1895e8a2175ccc37246938c6e1b8c36f897f0d26536c9904ff19fe248c42288eec9fe3112c2268ef09dcb0da43cd4eb79dca445c75b820322153b9677281f703f23bc2772d20303f63b9212dd1872226096c91446558c66183432a95d72635273e9cb89ce9fab3fc478f82731fa94ea61398f88a72f4e5c0f181ef1d6d4e5e88b8ef103c2457291dd23b222a09cc7c644e58aae13929c2c695259224c4125537d8c6e4d4a9bdc015001a0232999c23b297d2a7699981e8870f170c1c340d3a97e4b2a058c09d031a034a057c9350689000e0578003016129965328a4700ca2a72538ca71019a023a12ac68104a9490e3ff88688473219411c426784ce490a434c2972c991a16220842e84c31a141308868829b0534b075365804e59944a1534fad26019a9a2d6192bf14cfe38595048ceb19d4557532f8dd6595a992c023103f4cac40f966aa647189413f900c81570254055530f805e4c2e24c953b01614c26480884b03594ba631b821d28f94b9695682809b4b369426a97528a2f161428b52dd829a05d2055c44b015513ce06d84f28157126430580aa9b4b2abc26b8a9a8337066c40e4d559aaa431a0cdc865033528365068c3d1b4a0acc66052d7a6264c2a4d8c9b1294d39569e392489bbf47c472a4dc3ac52370c2698ddea5ab134c55652cf9c0e1b5467252c79aea34ec1e78ce48db71b6c62f52c59be6002471350e380122ab26c8c16121c52a5654a8d90a57f53a452652b780122ad2958ca59155a002456252ad8d1e1a6448a824aa553362cab480909a9f353c5fb529d97921a945e9528998064f8c6d8517d9b2e0f1c6b149db82c2276a4f6c9ed1b1d2d3e5a78add00122daa6a7d17d180d2ee66a78153177136ce6d9815317a5485640a909ca04b099481252059efe442c12c917e9dcf4274773902485bf093416f51fb9efe442c1399204a3f3079c87351ef87b6101a43cc24d10f124f62f4893c9b0b361435386a91b2936166d786ad1b212afe6c2841f1b2121e629b9175157e21e28f1d42501c546d6b28840a9cf74b0473d51a58d8a5b0a204c2cf0fce10228c7c2cf2de145f66048c0317ca1aac5ef5179a35e09948855173aa222ff2165c1b3059608a233cc6790e5930ae1768c2a85cb51341725153806603147628862a2a302cc8f651498a4e29f28a2d5310511450e58a841f162d2e0e3b48351170543ee87d88449d6b1f7c6014e7baafe0eba73cc4c927a9012e154804a8cd31d5c3344a1f8fb23ad21a6c35b069928261f58a1e9287009c5044425893a109217ac7b105e9250601489428b1718344a0409f8b16027a0dad5f7036936b673d8e78990b1edc6d640ed969a03b2415c44127a519063208c848097012c415511986fe54a2174c1eb05d1414e0d090528c97018c325510d839a0cfa12ac4a70552095287dc8c321a7120c86950f396ee0d3c6a044298832) (q (ReplayFast.packedGroup 6 0x4f820a6c42706ee31b42138e2d02ae0ddc213939f05f2100456882cd02ea4b4420681d1060a1d4cb7781dd2b520a041598489029a3f8c9c2914b055247aa200c15705f21004202910302ea0c14ad4442782ae503c22c842706ee31ba213c45907d6109c0ab845903b60be42aa82cd02ea0c14b7795a9272a440c20088610ea51556327976b273e0d2c5438ac1158e2acc3b485a109aa177a22cc15708b24e7c1a5976b06ee05d407997912afa316a22cc157281e076c0ab939f05f20d2c1f5976b08b20b340ba80f3060a5bbcad4869d272a440c200875310c2344c2aa95af1bd511661f584590a27344c557445982ae0be4bb5933308b21ea4999834b15821d0c739892126f21eec240c6a515691166327939f069629fc5468a8b09aa40620abc36302ad109e6898df683e72fec0048df0831330b43eb8b7e830700246ae4157915a0de417c834b06ee11640ab8183059a05d418296ef050206240f98d36831303cc14095a303e606245fc41f38d1e109a0c4c1f30f0a384462f8d711c4a13d42d481891b9e2a5c6f741899c4a1ea462f8def272a0624419814500c6506406e418982c216f406885bb11ae062470184812ed107ce5798b7116ca2daca66867b16922d4cba3865109a6107c9b991cf03e6449a254cac115622a9465a8efe83072b440abc45906f20ddc0ab817501e6060c2548d3f184234e45908d31299a345c69180652e4512a60c1815702ea03cc22c834b095200249f18bfb17ea53343c18bdc89531da40c1815706f205d418296ef059a15c422c8377095216c4a6685132e6605ec6df8ae127c6314c6ef8599035e31746f144a9830611646f8418382ae05d418296ef059a0a04347869d01e6116417c834b030612a4213c5b1084d15566f58f8519e512a65378d688307055c1bc817501e611641bb834b0b9212a4ad78b870aaa56bc5f88bf3299a193c0c18bd71bd60194269880c89530d2c22c817501e656bc25445c9ab5e2b6c254c0091bd5055e254837902ae05d40798a8706964dac56041579a7e0ddc1a58b211636055c0ba892101e6526a254c379095205d40798a5d0ed20d2cabe8ac0895312a41a5816107a217242aa8b2c8b930d2c0ba80f3158256bc52744a98ed20be41a58ac1119a2a4222cc37906ee0be41a586830d660b340ba91f1060a5bbc140869d0d1e03cc22c8b1f1a821f5c5d9445981e61ad435985c50f0a568c22c8adf0952239441b814500c633c406e44a997fe57e45f14459820203cc2b88b510b8a1e140b093d115e62ddc5b88b650f5213d42e488b30ec214843b2955111c2239c0688a41121e062424080b301ba018c22c865116925c745a9916916b9116605986ff08b21b442548b4929da2d723b2c971099e519ca128b5c8ec303cc9e885c9110a2bec58545c9908623940c485c90166519a35acb311afa1f5c5e046b396a217143c285cb11c203445478a852a0e296a341c37906ee0be41a58683059a05d48f8857101e60c1408096ef05021a742e287850d6a1d843598bb51f0a2eba359c76516421acc69895870b42572a3b2c7a90fae546458d4761962233d467d8ba70e864ed235ac5c50f0a1ad43b2811b27a21d845fa8c05171e30042d089290c9e20ec80c94cf02891d863b485a52b5e2fcc5c3897d0c9e51e480c876117cd1d963b28af516e62d9c32785a12032130c96c80e28ecb1da42d295af16c62bbc4b4864f28f240645ac87618986478a35ac6b5178656bc5de46b58ed21a8c6188d790d6a2cca351c7d72b5e2caa341c5c50f0a1d8469f8a7f14aa2a1c0b087a926a2238c47288ef15824de42d285b90e86055c39f936b29925d6c351944d1ce61eeca4e87650ece03dc341898d11b11d863b4876111ee29740b083d10f6923de47b8ac08ec32a449a888e511de1cfc3b087869ad335cc6b88cf711ee35a2523cd3b258e325419342ef9486291c1778a44860f0c1cb614c2783b6309a1e7c3cf14f93b8e01f914485f35bcc17c41dd83ba3b8c9e791f8a97b2934757542194d200245314f03a8422de217cd58105f128765ef806514393a5678b8f030a023a520eecee31d8207747674ee39dc64f3c88342f9a9d252f4a69803305f2254aa74c37b29d153be2a48506a9d352f4a73d2c517f92e265fd8df10012389236dc6db171152f6a5e94dda9a6536e8a98960a9a70f640768174a97b0d8ca6994bd18120d2c0ba95e901e6167c3d2d7490f49534ea5e837916f552f61bd94bca99f018ca7f54bda97a0d2ca67817501e61f5c5db54cfa97a0d2c0ba94f301e6533c3eb8c06a99f1f5cad78bf6a97b0d2c0ba95e901e616d41bc8b2316d256bc5bc432583860c92540ca5500122a02a57d2b714bd032e0658862a9531c44b2096332cb53ab674f8ead0f723aa2a53c54f02325224aed4c798a9e046463c95daa93f2de44458d42984f194c613548f84da46fa602cc01176a30140c18b8e874f136c1d3415795ce2c843278156a72700e401b8314874f1f9c9c9866b074d06960d2819f1815218632788608d471d1435154838eae0c52a28c1a528a1402e3f0900aa78b424c8418319208d13e627c93c4996b298465a51d98dd64762a3ece8d1f0e080c7d94c8b8be2322cab1546b8ee2523a39cc37f03661d54a8a95630e724ce28a2c8312289504e1bf83148d7f179c0de86bf2d85416e7d98f870efa) (ReplayFast.packedGroup 6 0x107c1599146820b032c166814d02ea101c2b880f3058e041417c800b299a16442d897331bbe0fa42bb867b035e018c02780e309860cf20d7c0dd00b21abc6364105858e032c166857102ea053417c800b299a16442d897331bbe04140d98577070d041606582f9299a002c2d8817b0b320534166859102ea15c4b998ddf18ba166c08285c5058e03cc6a78009035e14946e08d631bf2379425b8cd2835f310c6f58c5505c636fc6f18b55035e4f8a171d33305c504162d8856327de041217cc0cb059a053486742cf8066137425c42c781960b340a69581219d04ce6d28aa125aa2b0a07ed40f1591032e09980cb2526297a065c13301961f740a6840b030203f4560935f20162b3c5648ab50a86135482595f881fb1f0c1b783e881972b4495b854d02665bcc0a6900b159e032c528977101a22384afc8ab4819704cc0a682c714fa5bcc54983d302c2402c56785b72e660604065813702520db407e8ac11552168494c84d70c9a23948e188b3164e2ad207ec0fd28290b1e09985b70302053480582cf0b8a5c143f19579058d0b3e0a6813320162b3c5688ac903022a240a68379059e0fa41898512859f04cc544940901e62ad452585a314a25194289810720ad0b1e51f82cf15022a120c4c6511bb104ce099818926ea17149cf82c6826704cc0c4939f14bd04ce0998ac8830708ec052413395a6060c2d285111582150c0a682f92bb6238c95a81a502662384068977082670624096939f029a0f5c0b48409271e55c49d580cb02650be60c4936314a104ce099896b28a9060e5688ad303124e7c0c18423031205343bd939f05f20f041eb8555286613f22ddcbf717be535c5f2455595821d0c2aa442383124e7c0c18189273e1dec17c83d70782108c27eca5114be21240b08a9288b3344c6fc4423aece062207eca5112ba03f20c4ca8903122b4a1e7c00917ed0e9eb8f812e867b38b46fd8e1f1bb650bc636431386aa421a171c74306250b3e22c835315fa19ec0a6833d243a2a945308aa2831306249ba8175091a03cc568876906ae55f4a1442c7a95e2b42112c08f294903de07b80f50ff906265448ac915a60e9c2a7814d05c60b3c8c785a512c22b3c53e8ab529a61354afc86a51526238c47387a9079e4de448787bb0e7a089415582c718361c141a981c30c8a0624201879a844b2584a698a7d029a0b8c8c78acf274a59a4a2d840f084629b40d98225208a558a211c1db06a60acc0e191b32742312a1d3c2e3059e4e9452842cf94be2b4c24682e303020de453e82cf11162a4a167c51115820e2c55a895d12be256c4b085a1029a09341f595db16865a8c42488e111c624ec2bd815d02be034445d92b5153e428405a8abb08462b3c16783a7155213f44b38c7114d9108e2d084d50d4a1f0424f83bb084653d22aacab512122aa2289c14d18cd13f608d874c867b053422c8afd06a6019419e4459829a306c2074401a2aa3b3c0fb90e685f3053417c42e3915a0b8c56282e32c7e100469d822788b22dbc71492c702360d5cac4814d1c2a56bc39f80f3123e220c6dc8a4703820b1c0d9816f044d11660a683d908b250f2200c18305c72b44544848d064a58fc3c2814d0b96100447283c105c512a635f81b3125a1cdca609562891b58fc5284401829a100422cd651080d10060a6840f21260d5460d438799160e1a1e8c6a50c3657e21cbc5bd13b65a2a1c3d51b0ce620fca8042258ce219843c9878f0f16514418a830f2ac613f42fe8779044a3994a719393070d0de65448a5f07aa29f21b1c56528d50d060ef8ec0860f44dc90e81f71e190be68da84068313414c8a7414d831205344ff859b0b1e16540ba82cd0b6e0be418393e5290a0c2c9724307831205d40a683070f920c2cb774307829a06244ff859b0b1e16540ba82cd0b6e0be4a36830525c906260a69293029a16dc0c4954d0fc21eb416782f90d820c1c3e743258b4616846f5418986f60ddc1bc814d03121714b7d93f903e21f8c2af846f14e252dc53694af15962934254418987d64ac41b18ad10a2622b456085a128c1060e8718a58829b0be40a682cf030606240ba92d106f20ddc8f883052b52203c70e80dc83130ddc1bd8ad314da060c0c4939f1511062617c818306f22a4c0c4976b15a2058c1a58ac12b5e03cc9cd8ac883134e7cbb5834b14a22a24568811b0b724ccc3b48ac109ea1d0ca5183410f7e4cf448f8a7d156a123444183970649060e1bd8377030631bc1a582f9029a0f441bc907f030605d4079818902260c1436d96ef0d3a11642aa43d186f60ddc1e8818314d50f460c182f906ee0de41b183d10b8a16ea1e8cb9118c630cca4f840107a2308a2ddd42114a510060b0892710922384aa48ae683070d8c0a6840106f20dec0c1817501e60be41a58c0920fe36045c48b7b27a235120c1c363080205d407982f902260c14b77869d03062f142aac7a9180e54645fb4183829a10041bc8175060a5bbc34e811320fe03cc17c834b0306116483f92c488b31f5c3d48b792a322da20c1c1830fae2cc43518b1088030dec20044278fd657fa200cad3029a0b3c1b1837908020be42138a5b03b6527c71385db0fd629c4a5e442794be05841b196a12eda0de43f590e310922942206c3050511100617c8a92830735c40c18bbe829b0dec0a6418983122ba20abc5a50a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e521a9cc7b023613f4102854f194a2e54bb58c990b424a6447188e5256a20dc1bd838106a63034b8f85051216050420e873d00c6144a1c0c2052532239441b854f070113f61e98c7b09fe13f464c44ff840a4a6447080d12ab10f4e1e989a529a62e5227ec51119490f4eb8f83d3194e13fc63d82050a9e4d4447288370b4a512c63c834b06a6303465284fd00c608142a7935111c64ad42d285051216107439e8513a9723234a3d8c9089ff081427f80f30aba13f227fc2052be23264aa98c7a87a704640b482050b6e31ecaa58179194a03cc1ab95eb106e044c47283d289fb53cc64c44a98fe6428a24acb6127564c049b744238372520a1e8c35913d50c762a185a107a1081664f831d190216c453a941d193e0c746409375001632646528c9f26d2081464886ab19450e5e1da8e51072d0c7653a8c9f063a32942118aff292a328c63a941b0ac2268c4d28205282e138464893e91729108e64f831d194a16c4102842318fe29d48138c9119464aa4a068b94863b0c74211d581193d0c7664f820506f21d0c3bd9369129631fc18e947f092910268f892d1026204b4a4343db876a36421ecc8e107a74a6464c43878b4a0ed450c4379915a32621b7c5b702d21ebc7a682ed06d21d54aa2974125550b2e15582cb05990db62d9875a86ab068cabf433d9e1a07848b74313a71a47ac94386fd24f90be617191d523be1bb48f042e385c61bdc37891e485c747648eb42cda4e61bd437d928085971bcc37e92768587192c752427383de3cfa11fce8d1ea607ec7d94227844e3c6c13a8fd6844f09c41378f208387070c138826f1e6d070e7928275205d060e13a91e8829b3cac79782631e4904160e3960d058503968a0928d04e63ef2065c14d01960b340728631020a103c0ba97870fce0f040e181f30dba2e240798571022658fc192818283e7070c06580e5029a0b3420787e702ea044cb1f81050c6208fc7128d39044e07ca11fc0cb01ca18c40ba814d059a15c40e18113064a03ccbc383c12c7e060e5bd82c701e6044c51e8c0903064b442748ddf017a203a0e1c0e501960534bc383c12c7e0414166840f0fce05d4089878501e615c408091f103861b741eb94e7266608fc1638c0717ee26245f285bb295613a4263880f284a2fba11fc975166a2b8c5b48b5706261ea40b084f5101e45a4a128b5e8387070c07280cb029a05d41668571081e1f9c089963f020a18c416594e68387032c072817502264ccc0a69787078258fc166840f0fce03cc2b8863103860b1c11f82cba5a253748a98ddf095202f4737880e847f301c5db955d17ed070eb1f8b792c7e562c5918b6916ae51ecabe8b4b06aa2bdc1658858835f0c0c0e5410581ca053490b40e5820a032c0a681af020a070c072929329cd070e065814d0fc65b4a0d7c7dd2da50396072810501960b340a681af081e4a4c3ee8c06835f03940d7810501960b340a6963f05c6070c1e0823f2d1603444709299081e22b43ee8e1e847f032c166814d047e35fa171c0cb059a05345bc823f8fba103a0e1c0cb059a053420340e5ac7e032c08282cd029a070c8f7854d047e27ec2db81752e6622b48f881010ae2145c0798ddf0aee0b8c5d28bf715c62f945c88a1d180657e447088bf01c90b8e19282c705c508fe06582cd029a5baa0e1c1af020a032c166814d25265dea0d7d6f30209039603780e501ba1cc45f741839bfa39ac710410581960b340a68105081e201c0b1817b0b621fb48a9817507b2060ca8b851725a20f6c8f88ddf273a02f495985310a7614f411f81af14f619a436241af81ba454c7e4960f09fe4f243cf86e30d61060e2f6819f0bf64692082c1c3020a4dd40d781831c5106be28881048307060c082814d01960b3420383e9062e58fc0e183c10ae24dd43bd80cb02ea03cc16683eb1be628b45b78d7519ca388c5158a2917fa38543d481610d4a04642a494fd264e1d043a291f10202381ca1280e301ba130c26e80631ba256743d58c770ca2191c2428c1e8307070c08293751c52032c082963f059a05340e18407078215c49ba8b6f019657a42da859f0b0a0b340a693f302ea03cc9ba8df3145a33947118bfd1c2a1a9408c854923e204040c180b3284a4b3c70384c9125e4c9ca628483104a37442be88c1056653f445d8c630e7a127c20e8a268307385407180dd03062674037806d00a606ba0e1c1050a2258fc0e180cb059a053420383c102ea03cc1928b7b058e30220e1c0cb059a0534203817501e615c408281c32c7e47c4288810105f10c4e59a8b6916ae2b8c3d4816109ea150ca3d9169169613745af42f98b4a0f041f482f90a9e0b1c3b98bc517ca300c5d28bf70f521a9426a95f928f653f44738bdf0e7a243c2b2933920da2e443228f8085f316942dc8b3516d22d5c5ba8ae30f52058427a85432bf20b8c4b688e08387169406582cd029a101c1e0817501e615c4af493f30b02160c2c285b52c7e0be4571854f01960b340a68be5180622945db8bf72bf251ec4718bdf256a159444685050e7a107451394b503850be62d280cb02ea03cc16682c723e20404171cb0f16d22d5c5ba89750a8651ecafc8b4b11c222fca62908d16bd0b1e2a785752bb604640a088e100c603449a480dc8307218c01093290305070e5c881c305664b7a0d7cce51ba237cc64a8c631c46) (ReplayFast.packedGroup 6 0x137c9eb401381f60fac1c0808b0fde039400e80fb0bfa022c2f583810ec600cc20b84df09721c3c56682a700260ed40c882cf07b20decac089ca87b356044e4437b883e42e2167c0e52b022732153c03301ca137c25c870f003a0a9c0c88012854f17ac0728033159a17f404583810ec6105c91f9247246a112c4f384972495064601980e509be12e42d8801f2216550200fc08b0322255a00ec0fb01ca17ac1c08033083617e420c80f70d9a006426f8f1d09721c4c28189b480330e0407d83eb01161fba009c0e50b8a0e040458013003e007400c8a3714060024a07898281f703941c082a713c603ec3f5859112b103ee1c082a713c6032c07b80e50066004c20d85f9083217ac16784df1e3a1b3414280fb05aa06fa167c2a70702278c06585f90bd61b1c4d0837a854f0a9c16780e507b2022c2c8895701ca17143a18009281e25f2167c40d01ca1fac167440d854e022ca9a89e0859f039401984df10110a9e15382cf01ca17f404585eb07021d8c2fc801d13b2032c07b87eb048e1b3492891ab04be4a32167c2a708522762153c5eb070217e416786c501ca17f404587630066105c21489df081a1a94b7384d9159a0a9c664822323cd10a62f583810bf21b142fe808b0ec6007406580f71336091c92591a704ba3eda206c08b13c227744eb86ab13bd0b3e07282cf0fd62792167c2cf0066039426f85fd011617ac1c08763082e17e4937927f092e4a3436680cb21d10b3ea7c80e58702022c07282cf13c627844ee89d90e8610343f88428881b0e0407282cf13c6022c4f089dd0e8627642fe85eb0ec617e436287f727be277a1ecc08b28062802167c38101ca0b3c1ec843512b210347624435940e0f6416780e50702022c3f8804d08521d0c4be9153158110a604583810bfa17ac3b18033082e49bc214927f09b65aa2214c41701160e042fe85eb0ec649bc24c8fbc88234d1445b43d98bf217cc36f838107b228f2206c0330026007c00e8019018a054c4c143d9885212e404580e507021fdc2f585f90d8a0b3c2fe8763006617cc1ec80c509ba19cc4c08153251e1d0c4be43d981160e0407282cf0fee17ac2fc86c50bfa1d8c009801f003a00642868743251a281c3528954859f022c51c40e581ca0f648a982ce87b3254c072c0cb0bf217ac1c080e50d8e103404587ed13360dee06580f70bf200747dc924d04ba091c8d440e5881a104406580f70bfa022c2f583810ec600cc009841b0bf200741bd904d09b6091c36683d9050a28046f5871305aa1d0c0df80e486f7253c1bd8ac129ae2542208c0cb1ec60b641c085f90bd61b34142440d870228f21ecc0cb0066105c20d841909723c744a6871305090e064b080130bf217ac1ec80cb0c6227ec364837707010f6604583d902a628e21ecd4db13110f5e8bd91eb054a472a1bdc08b12ad0b3e04584111441022e04583d70bf217cc36f408b8116258425c80d90851022e167837b07ae17e42f586c90d8a4a4c04583d9003a092c14083e502ea0c145b0437b87b22792167d63f12c20dec20682cf07ae00cc00985f30bd6006453d81d50cee023480386af03262642167c3d712c217e42f986df059d10361bd840d02e90dee2fc837a87b30f5c4b085f90bd6032c364801307b20b4c1c0c1bf07010f661eb85f90bd6032c364837b803a0dea1ebc03312920f641eb803312c2138c2fc85eb145a279406580f705b218c47b18a3d140e1b3426891a087b3114c4b043d792c2556c4fa83eb006625844da91532ab6170420b83d712ea2624b58961b079a0f9cb5490a487af25844da8ec50166454c5168989079a2a7c50380d1118e13443fd43d388963be21c0c5f9003a091c143437b848e0a1643e828501ed0dae6a58d47083e3522143c28701f603da1a9ccbd178a0f346a84327878e4fea18fc41d2e3e141207bc0f72c7e2bfa14ad71f121508163ab84cb062903de53a829501ee05a41a98205270e2e54652811919225d3447088e301a24ad42888c99064e0bb49d583b107820f5c2cb8187063e3202193cc99064e0d4c07b9387172a0814648974d11c64ad447080d10b461dcc08c89a502d2153c176836918160dac1d697a50a3e1ecc2658f0486d70bb49c38b9502d20f041d281872cd2551c5118c75016602dc29a853319260d14260874b1add0c9e1a980f7270e2e541028c912e9a238c95a88e101a204642c285b5193255c41768c8128620f040c3831f98ea02cc05b8c932e3a32341e8896728f6303439e80f318e50a5607b8353052a29d40a9938717290a5607b8353052a30341b58a74852b0d7c9cf82050a9e2e54648974d11ca20dca2580f32edd03de1a980f719024e7c1028c7f172a31d4bbc80d111c25d3464840f798fe03dc1a98205052a329ca8489a5134629d42048b94852b1edc63f83eb040a29d49b38b9502324ddc0a980d1194a14441ec419991d24d4207bc0f7078e27a207bc3c106a631fc1e29411172503d60cc819d063d02ee02280f5004a220c27a811b01ee2014413887f01760a541bd83268177217c022888301760f4c4698327086a0e021e9c87f10be1dac3b682eb063e0e060f381c486f70c7c3b582ea86a70d4c6408c7b040a153c64885a30b96239441b971f27f90de62748b2886a70f4c1a98c7b18fe0de410292992aa623844728ca701a220dca8389472922)) (q (ReplayFast.packedGroup 6 0xd561aa80f683e707cc07b47c39dc603da3dfd5a901ed032e06580f68f7b09346f647398e7203da295c24d0a551ed612693d482e709340b94245849a09123d9c24d2d0d06560ca80f68f27093476b4779849a4cfa3bbd05901ed17062e080f6861b0c3407b4775985603da3b6c90301ed16ee2dd80f681e303c407b45b38b6603da3b5cce101ed16662cc80f6829309340a44767849a3c123b2c24d1d951d8e12689fc8ec309346a9475bab1e03da0b6c24d02d91d4e12692ee8e9b09349e0474592e603da3a0c24d1ce905be0b780f68aeb15d407b473f849a403a39bc24d203d1cc612695048e07093480646dd849a4bca366ca7b01ed1b2ea7280f68d93093495e41b5836a03da363c24d2a8d1b0e12689048d830934a9e45258a4a03da35fd18b01ed1aee12695368d730934b4446b7849a5a5a35ac24d1cb51ace12696028d630934a3946a3849a4bb234ac24d2e151a46ad080f68d07093499b4675901e03da339c24d25e919a612688ea848f091c07b46658d7603da13fc27f01ed06ee0dd80f684fb09f407b427984f203da13dc27b01ed08f611e80f6836706cc07b41bf849a06fa16dc24d05b50b7612682dc8487093412142d185a203da325c24d0d95191e12686cc849309341244289851203da320c6c301ed06f60de80f685030a0407b45af849a1b1a0acc24d02b10b2616480f6847708ec07b442190f2108407b43978c82388c2d7963f1b622dd45678561263213849af85b11c5e37e470585ab0906503c60195e925464a241cb8d7a8b5f2b3c3258e230c8238b42d7929302a63ad22d7c1530b5e4b4caff940f0c8e5d1c5ec95b117c1192e3208e230fde2b3c3258153281e300a325d4cd2bfe5d1c6fa8dd32b62385a323d5ff281e2fca320ce2309fb13f4567463da6ba1d5428693348a3f147c31cc5770f3d18c6176830e8c373cac1358f368be7219c2f946039dea3b5412e8e8c8be7032c2f98625272d17f601e81748bf3293453445f3a8da27fa11cd313047117ae0f596608bbf1a540f844098ee614841a3401380261022088c01302210d560098354818f004c06345c9802650aa0cac013032902be00980ae81a7004c06945c1802639ea2ddc0130eed03c600980f08b67004c7f44599802629da2c8c0130cc915de00993dc8aeb004c35c457180261ada2b1c0132bbd157600991188aab004ca12455180263072076c01301d906d600981b48a8b004c320452580261dd2290c0131269147e00987bc8a37004c99440c180260302289c0132a2d1436009946e8a07004c9d741038026040a27fc0130aa1124600992fc88ab004c95d43cf80264b0215cc0132585091e009929e83e3004c301402180260082005d63f019603dc005907f26ea5334ba384fd09fe07c46f58b571bf6193428186cb1bfa1a9c3a183cf1bca1384adc82b905a60ddc12394df24f2492c93591e7089a098c78896892275091e06580f724e24a0c12391b70616404215ccdfb019603dc33d8c5506be0ae490d840523bd0f3e0f893751bf613f406580f7281e2f9427f864d0922334a0f8c4ff09fa503c00594cd2e8e41fc2e280cb01ee1aa426983cf083e0e9c49088b1121a07c4355864d164e1484219800927ee1c141a582ab241e1b2ca1d8bec83e313f427f80cb01ee1aa41e783a71162107c269800b299a5d1c9ba907f2c7e2de422a8e0d03e21384365926288ab107c2a284d3019603dc3548c9708aa075c09d8c6d06ee42220f8c00b299a5d1c9ba907f03e21f8c5b684e10cf6315c3289268874f4ad41d343cfa6ea002c70f940f001617141e744ffa99a3704a0794cd17be171400494cd26ea376a27ed40f299a4dd483f85c509fa2f646e980091b7913f69ba907f1c5a13fc83f850d09fa13146fc450d8b8a41fca07850327c513f606580f70b8a002c83f940f09fa13fc99987431bf2120c4b3841f0d5a22f227ec4fd1bd5140e2d8907f0b7e032c07b93f90fc614a46f3817502f6166cb65948506164bbc08244ffa0fe13fc281940f17d5140e83f937509fe37849508e0889ff41fc9ba85c5225a38b46fc84fd8012300a27acb8b189d06260c48e2b0ca637520c4c64f0311137e26591f28833309c6ab86511aed0c1e91d841904e209d47a54267860e099c0fc81fb1dd1099ea249110848f091c88b82672381091e123826304e2477a123d13504d64402119c2870466091a26dcd030e0632aa26cc27104ea3d12268cd3f1a161a9468044b9888219da24bd1ab202614048ce429da1620a74841447f802652fc94b42a59e723ca41528f3088a718f43c4443594163622200c02703c2146a1a0c4010d2207ac1a0441b8836446c7a982752279106e20d93472499106e138841a8853070cb848104883709bc7dc4419a25e09bc7d541c383863b9a20bd09904ea3cca206c44f04690f6669f86a90d4e348a107c20f1cc50e0633a8ab70702133c5564381956e2aaa1bdc815217d0b3e3b983e0854f1b0407b42838346067c2b8917501ed093e141824f01ed06462f287f881f7553c470815f01a2039605d8cda8117004c0d19564801f558c9f6800f037d00ce00987cf26ba16bc2b08638803f153c08c83cb069e15d40a3401d82360d5c43d4019876a11fa009c8ad003200cc07280132b720e0400f89588033004c2f5808b0bfa0e043b190d68027039401980130032) (ReplayFast.packedGroup 6 0x4a343be928482530ddc132826904de3982078c56906ea1dcc10281292a56200c17684472882082401c87b300a603c225fc75528a2157200ec35d0a9a0f2400e44338fde175a205c21905b90ffe1ca836a85b336546298359020e2d5212bc61f0db905c6219825d02e1091639890ef04de095a121c0cb04860b6400582450c9646049ec86c2848b0b64121868f01960b542f583ff08161e4c3f186470c420912205c2d90016102c1ffc24301961b0c16c83ff080f049c90142d985b2032c169824286ef12fc13242d986ee090c34780cb0fc6191c3128621080e091612282d886ef0ddc065814d0bd7090c34780cb0c4a17cc32342438486032c2f5875904ba094c832475984863cac06585eb04a23cba2f5cf290486032c8248269209d090e00580cb02ea17ac31286ad06160b549f2864a84430884121473184b2097412b46b38bf6191a12bc2591ed2095c7a444bf9c72098c7194405880a45e4137826921ed10167b88f7f04c63d12201d1bf04de43fa16cc30f0742558a0b5d18902d646fa121c7911f85048e037856b127d002e00587dd04860b64065864b097d002e0658123020a090c20284030016032c09181c305a7487c0a4424385a6048c12145eb820a032a121c0cb04860412278c74f09fd10ce4338f7e85a712fc06582d30c961f143e58123019604143b186c7029258bc9a980a1086512fe065812303850c6e88f8f9b04de48a2169c12301960a9638f81c28267097c05181f904063a0475b82751d79048e20181230e3e1acc06582d5097d048e2788207042e086416981db0266100c20287592a5a1f2406581230c4a1cc41f58f2d054a3c9c73f8f391e6a3cc479d85eb06361df442e48098b6e05d4b9696148eb304cc359cd35019513c609980cb0e4e34d2099c403019604cc16984bf8d6a05d417f9202826758c420180cb048605d436382ff24061acc34a84f10266105c12186950d8e1acc09984f1217d090e2d8824329f50e06b348172848757a40b382428267130c1c084bf02651c9e31286ad8bfa06fa2fbc93f0111176e2ed908e801f09242f385f7001d176e84282751e59169e18d8c688a5714b4298806084b71d6412d44d9806e1152219d76109e20e049ad42ef8c4a00f40df425f89b247ea0b8d0eb1eca09bc8bf41558fd605542079381019616c440487270e4257a40ba841b0a560c2c6e2825f04ea09748c141558196109c2ed837720fe26cca3487eb14e22024261940f10fa055434e87210e322aa4adb865302e22b040328a65148a216424184330b4e4dc20b8cef11dbe098c6438eba82ab032c3f585db084e0ddc43d907f281e26cca348ac110fa29c4ba387cf02aa1ab41778a4f02e2019478042ef8ca61d0c412806505dd1ab62ed907f155105563e78155154e1ab454d41558f9e17140aa8a451566019441241558d5a055243ec5c514c60024529487b861205d243cc68f0c4a191a26cc4d91f0609bc887425f9ede097c7dc48679eca095c7a246c98d8e1b2448a82428f0f04143a981c2844f089c7ea47598eb2097c12b911e8eb343bc1389194830747140c18f7c8c131c9c38c82888ae3131c3ac432386ea15c200ec11b07f62e0c44c889d1142220c4778837277a0c8c3c393510c1200722c8c54f112e28922b8c5690b6e1f642c892fb0bce17dc2b8483d8e7a3632400c35920b91f6e1a794068f03120c26383cd016e14640c387a30a4612b236cc5a32869152e2a59050859b51441664639a85a1e02204d19b0811137ea28863880671f6c0194189860a137a08ac1890229198620186d886e719841b9466f805219ba262c4c5192d18f601a94b08bbf068c2ef4245848a032a211c37f084501de8ba828080d701dc035845502f50d9e22a859c83e71d543ec87cf143e514431e40f186ce03c20cac1f303291dd61b287748017002c400477781961dda2e0cb4d0b811336266883c8dbb514436e4863816e217a430c6250c3e1caa119cc15094a10ac2f3823290bf43ec54f48599582291420f8a428ae315c428687d28a6f2e1462b800918910a2629b8288907f161c8114833a57e28244198a109077078c764483391fa2cf2413c1b305111cd639a94c0904b3bd478b87b91e252056027808a901f33b45d2880d8012252a403c94b14be0bcc56846f5821e040401046798dea09f433c414d900e05341349024900f0534832826f20411fe6080810f01151d063a0827c8fcf3eac1358f748deb18943fc45df8c6e177a259c2ed0fcd01261dc8048888f0bb4223448b8966122a377d0991e6609bc815451981a2238442288c32a2614648f641c1838236b232ac6550dea1bec9454655a4f61bbc93e437386e628d21ebd1230caa4972146c28d07ad2016895844f1d7d19568b286551f3d1feeb329290853b0a7482f45cf806e5ae4b07452985a2039a28fc54f1d410b3e29e82cf252d13ee3d78c4485f31c14b0c85ce859b14a427d851e85970be416586f905991fe630f872c8cdf182c2278f6c8b7702f47584599a6da22021a1c77306d20d0c17683a50cde16642dd44cb89961d5c187434385da0d0c9d5823b0a411fb62db875525551e063c085110fe9116622c8e2c8ee317141cb476f8ede1dc428682470fa903de96d80f68fcf241c07b424d849a3d02007c24d001d1f8e126893c89bf093426f436d86da03da3f0c24d2b59))) (q (q (ReplayFast.packedGroup 6 0x58c0698eb102f5096694d834481ef008c054408784b2021cb1f8b0c810f09641f5844319ce0aec02e8ce3073a0aac1308ba302a633ac13380f3010e03dc65d968b01a22384288929919b903de079816903661b341bf876d084603dc2448dc907421702043cce705760e741e38cb10966021a133c2590556110c1ce8ce705760fac02e82611746338c13387a50b463342133c25908860fac67382bb00ba0fcc254426187d6017467189af02ea503408880f30b0a334466e947b199602149e480dd19aa02cca2b85cc84b30ad4717422d845a09b4134924c845b3ee41358f94839f0e0c5e48bc7179a24245e741a1889e18cc1328658822b19548f491eb0dda477202fc3e706064c1202ec5b10b7e57a40bd85950b36017403085fd0b7e16c4af4817b0b2a166c02e8061036616c4af4940f02f6165402e85170506115462e81a100be037402d805900ae08b42df859b00c20454142862502ca5ccc0ba92d3060a19ec35781cf0cca16c4969867b2c7e0f943f78af906424972116c5bf0ac24dfc1f2853f0f161e3411686af16c2310202fc05d050616c40bd8455034216fcaf485950b36018408a851718ba05d496987c3281e5cccb1f85c510e2139417f830500be4d7c1f283970dc610cc5b080a728ee42948cb922b07fe47da02fc05d050616c40bd84550b7e57a42ca859b00c20454142862502ea5ccc0b28563060a0bfc969963f10e2068428b8c5d281e073c33287ef00bd073eb1f85c50d8a0f941cb86e30a6e13c45b0883328ee48420d0c4eb0a52013c33a41158b7e16c4af4817b0b2a166c02e806105060594b9992d30496442c2f78115204e13ac29485630cf104562d897332bd2092c2f785e70b7e05ec2ca859b00ba018413e92d3022a1b3433b41158b6257a42df817b0b2a166c02e8061221609f42e28193072d018614092ad051101762d8940f2bd205d4969963f0b8a0b2416891f100ba005c2f685f50342067c0d185fb2c1e19dc14386c526be0f9429b86dd131e25dc195899280bf4e0464183e50811017602f81270b6205ec22a82c9281e5cccaf4963f07ca018402e935f071214843a785250692073c123405d80c2145c62e82d10dc6503c2d895e907ca05d418282c902f61654969963f0b8a28c424480db01b2265c02e87ef0a6e096477e84f480bb1b8c2e2839707ca0d2c2df805c80c3145c62e82d10dc617141cb940f0b6257a41f2817506120c141a582c902f61654b9992d32c7e16fc143946d049628c42f385ef01b60364870806100bb15841b4805d014e1b7412c8b9115ee51dca2b973f1acd01862d8817b28da1b8c2e28397281e57a41f287ef0a6e4a3c12c925f022a48b202fc5b105a20b240bd97332bd205d402f827f04f20c2c0de82ff28da28c406d80d90b6205ec2cd851708aa3174371869b0b8a0e5ca368a310b2a503c130937f00c109861f285bf0fde17442bb951d00ba02bc0f880a70c5a099c8ff92291f12461c7758feb22ae07ac1304267814e0f94133848f0f7242ba133c6e307ca383c85641158f72515a030c5b125a619ec86585b125a658fc2e28115064220941a382032411017e2d892d30a2e05ec22a8c5d05a20b24a0797332bd2017c2f285e70bd20644125828727961904310956304ce0182190c43f283d099e51887ef0ba241b2030c5b125a658fc2e2937f0bb20f9406d826680bf16c4969851702f6115462e82d1059205942cd940f2e6657a4b1f85c500be4e049bf85d90a5a14c406d80d900c20c841f282670fa619942788409814e20cc90942678cf6099c29b84f521590c866b78453050d017e2d892d30a2e05ec22a8c5d05a20b240b28175281e5cccaf4963f0b8a102402f94272c4a036c98c852f0ac20c821a3c1150cfa10641a383b5152913fe25382a9199d0d1e08a84190ca2193c1da8d8686430f941cb86e30a6e0d1c4199211241a1bc4905405f8b624b4caf49733281e05ec0b282c905a2102428b845518ba171402f935f07ca0e5c3718537215a13fc19090868a6f0d4cb2e83c5101d13fe29b86d51831102633d878f0cee17bc2f883e509fe558a02fc5b125a622b428b817b08aa317416882c90b2a05d4079940f2e6657a42df85c508121fbc2b083e5072e1dfc02e8433014e1b748548c590dd631542628c4680bb017c02e934b296913d629b941f09ea31446358c2f15e631949548b8c89eb054c27a86d516f9102628b85b102f6115462e82d10b2a503cb9995e910ce0a1c885840890cf145c2d8817b08aa31741688595281e5cccaf49627081310243f7443f822a19f40268c8518a230bc9548af288130b4496985bf0ac228c41f280d904b2029c2908773087e102212cd12124b63e7477d8dcd1ff1091612282588efb4644768844f23251b763be86dc88674bfc20484328807100c7ba485d8e9e091a01cc03920cd09262f3824890b30da464e483b8b6e1f4c3e7830b2da120662db87d4900f59dc54c4803987e0ee463547e3a81e1714528880714ad0c1e394871f060d1f7691082751f0d1df63be916303c23be23bec1fb10751d660fd81e31d991cc676681e31e111b7688e90df03de3ae22f5cf571f2609547c8431b863617ac13a82711e9117ae9d4911282e305c4902455d801a06fa223d13721ce07bc7604377a1ca44d40f78ebc84cb113c47d8819277d082612e905e840b) (ReplayFast.packedGroup 6 0x1082007d4cd2c7e003c456800b184633fc58980651a0220ac682400f82ea004400a85b10b7e03cc45694fb2bd2267c2cd805d002e003c0b8875304bd0176005805c801f0c2c177800f0941005e00594cd2c7e0adc611883306b24b34a598b21162e2c6c58a83d9098622e2008d63f299a0044a7d91f108a900460058c23002e00444dc8965137602348644111ac7e0adc08885ed0bfe25944e1811f28a25304288933301e61cf44de94ef256a238c5128133a81e2702088c00b026650342cf8175006e145c968963f2c1e4f24a0780f302220adc61185250a52342c6838d011a0a340c26394ab1a124bdc26d452983a2308c2e68063229a4824294813f195e0ac48d780d52d3e3f9c15492068a532c7458b8b011632131c158920101b646ba292c00b026650342cf851725a258fc0ba960f2792503c01b82b7184614a441992f709b60d6429244db801603cc08892d11a0e34046828d0319562c4c2a795130dea238c9ce92b50a7a141c39e94930f3e34fc32282b309b514a600581330a2e4b44b1f81752c1e4f24a07806301e6058c15b85291a16341c6808d031626153c263951302ae238408b8523117e45440c74529826650342cf817500c603ccb1f82b70a4a04fc28b92d12c7e583c9e4940f006e0adc69c8341077234fc2e786f5017a19d2292d40d25a22c841da83b90dea2c4411d85ba86834b4469c8d1f195e34a41da83b91cf233dc05986f504760982099c00b25a20adc611940f0876037c06e8525026607443f9834089b7002c68384db1a090b7600582dc82670b44304872102651496005843b259614f4298817501ba037cb1f85fd04c2367c13c82dd03121ca441984fc887705d41efd2d101950d363048528868f002c98280a6863f002c69c8bb11a0e013469b42b7ac7e002c1a682b71846487c1ef838926be22b48f892a701e6040494985b712f22b545d88baf12f6153c2d09299027e238c0318065256a2eac18f8565087611ec3ca834687bf0f7c1a6c34d056e308c1ac89650aa22b521efc00b0b6e4a4caf483df014e421a1a6c00b056e26e42a88ba8856f002c15b935f0ac50ade69d85af069a14942db8c232c7e33f415b85cd1646153c08c8d4d2d311746580878116311736611835916450ade15e82b70d9634fa2d7c00b1a190d36005834d0b0b054c684434d8a4a308c2c2800b02a60d3467c8b1f1a42168cba787a48b0b1494195940b19f11496611800b0a4a158e0a98d428a4b158c0058d0d03025c340b085248ac7002c8218d0c8a4b002c68685112c7e34cc59185a106b22242286d5c1265d0dee1bd8729050912fe0058db6884717b4359440f878e0f3465e8169079a0f2c1e08ced196601349d38cee88070dfc25f4347aac21e4432f850d0fa10b5600583de8487161cb9540cb817a1bd2005c3470196002c121841a836f179c83841a188065022005cc87068e103c851800b01963cf413a825d21a20b5482f40698c063a3446d82751e25002e1a38243084617cc0db81b900d2002c10b90a304865b04b0081a089fb1f7490442d58c4a236c34782d509f90c6e41f95e88343002c0d04069848601a2118d1bb0d6a0c6a034c06901960d1c0c140698196002cb3492e3083608c44cf85250372085c10c81b7214601a43644525a5c61ad420d40698ebe01a2229c4530a4a523c7c6452584ea1f9a229d09d23ae09a47d544278f9e262c8c244238306032a1f5d1a304ba3eba00ec76900390ea61e083a9014d0e0e30681e326610ba631992f10ffe4f1ca56410b986a30dc61d810b187101a606580692602114a034cc8701961f74034947d04ea108c789406980d2032a0d0c0cb03b60864103821504861f74034c38307d609d4789926d250a45c40d08029089e011c18580692036204c174830123f90fae7d38fb91f663a347b0860f089e00a402386330cad0e0e065838304ea3cf21c1cf13034204ec185901a87033e9c12e919c844b267c312838107d50556374852507064dd40aa80cd28d2109cb64974715622a9456085f904491496b1f85252c7e2944a0785b10b8a174c54c8aa9156a297c2b18949157629f41e688628ac7129c54c4537ac7e20ca296d0dd22be456c7ab8681114d14963f287e2894f2b444068a5e81330d1c3f74001a68621ac4118095094e02a4000809889fb1d9c13c440f868e103a056c297015a0b04002924310e913d66c981531791098e131960a88070c2c3e48ca084c7100c13182691e9507ce3ec81f30eaa39b2278c1bf060a4c6a259c5890b2a05a436444a98ce6070a247c7250835114e8d482751edd110e30f86ac887f32dc65f8cdd160e32b49ff8cd8838b011c14585dd038903de04b80f683433c4c93692851f7245c410281a088673c4c93692850cde45c2211c2032509106604a840b805a1fea204c40b04fd0916361824482075ccc081817487ff1a3c1ff874d25cd0ffe31083eb8d1e16ba0f8c2f503e1060e116818287af08649aa41c183820f5a1f4d1f101810f4e1ce8ea524a6113c92c439d873a3bdc2289254873b11341e943838fd613f21a4d17704ba3dd21a3c0cb0016090c13643459c62392c1348e5284db09b484e906f04d23cda136c26d04ea186a136d06504da3cba190c16302d20fa20d0c60b03410c2611a8ebc8503153c69e426784ce1bdc378913884cf44bc375913084c3)) (q (ReplayFast.packedGroup 6 0xf646e883c706e237742db89f30656376c0358b4b0a3e13546e043d986e2377410183d915520cac9af8dda87b30dc46ee83ab93e62f7c2a88aa886e31ea410183b5199a0f1444f8dc086a31a9484e4341878e147a038c07108a90be641b854927f903c60788dda85bf002c1f042b78a9216a43ba4203801636220a9c00b018a080c61440338eaa0dfc01940f182a6374428882b707ba0da407882c39bba372c1618b4a81e3041c07842c397be0b7c62383590586370216fc5a50a86172c47192b50eea0ee41568ccc8587002c2d28bdf0a86172c47688a311c64de495a82ed0f4a03cc188873d0ae61dd46238435191e333215bc1531ba258fc5a58ddd1a325c7c2c84153803216dc95c8dda80331dec554800b1bb600640a98203818a138ca21853b23e21d2c6dd859707c500666ed8203030200644f985511bb9080e005815382a62f7a08ec3b51b160ad45ad410980160b7a035c06b075500665ef811d1ba2371c08e801902125dac6e5410993e62d2caa98d1900262aa200cc10910b6080c9838dd11b961d0c00c8d58840737440848d191b961da41a88743267a131c1b8419980161fdc851411d833207b45ef835d029e03cc08e95af1b9504766e5814f01e6232468c88cb270e24dc08e8d5883db58fc5a54199aed62f7a0b8c3b914e50546005818106dd05060058152824304842a7834f2d3104ce15a952e80931c5c38c8048824f3bb424e8e82822305a4b0240ed8a061e6a024d2371dea113492040178016303c60b83b5182100460d99412801f002c61182b72c7e003c1a583890a2200445918119002e342c6988549009234fc15e800b1a165cec67d95810016342c69c8cb12d3101260058c23056e58fc007838900222c8c00b8d0b0a2234c408c8181069605c469c948b07a2018c68b85650cd613a41bc957529d634ac4058d23094a131c16140178016308cb1f800f0712004459185110696005c69d971f0fad005e1a594cd26fe4b34a5997470f2a34fc27080171a4e343c32890b5083e346a00bd4cd1a3204642664011801658fc00b8ad5162e003c4b283e907820e242888b1b16260d2c61180111a7e0af41fd889b11420e9c9de8b152532533458e4011801658fc007801715aa25941f483c10712144458d82b716422c4c1a580ed0a864e640cc83b900222c4200bc00b2c7e003c1c482b71846005c02480ed801658fc0078389204e34ea024c511069634fc0248baf176253349bf8bab2e8e2eb43ca865115e1012600585110092503c6834049826605d41f483c11a7e0af496891f101e61bd49ce940f022e34b468f8caf152e4abc68889311a520d041fa4017801658fc0078389056e308c005854f0a220d2c00b8d3f00920c942e588ed114603b44e18d0b07d20af48fa40ed8016343415e83fd07f605d41da83c107d203b44db4049801634fc1a58bb51752289415e88ed1146431c1fd40178016153c288834b176e0c942e588e511da20dc45180170092270c685815107d101261a5854f0a220c942e588e5106e005c47688a30092044200bd1f125a205d416880f302020a0c0a180170041044600592d1137205d407986f50286005e08b939c802347c4968817505a257a40938101050620fc11d8020801f22b4005800f022258fc15b8c230022342c5d48d07162634142d481530232342400b91f12bb6238c47292b5106e0f6467f85651a02050426a84c71a7e340c3358c89168e59bc25281ec8283002cb1f8b130a9e0adc68585a918465c7c0a0850500c607f4101841d06f234fc26882f887b3002cb1f8b13056e342c2d48c2300ca0c7eb8f8c78802f002c6858d07001634142d480168023003c088963f056e308c0088063063e2ed45d88baf15aa16a42a78a2506b2019484988e311ca39347278bab256a20dc5d681751e5a03cc9b58507028614145d9873d022e107424c935708c2422a18fc3d9063e2c8469c83590b42005a18fc3d9009a16a418f8b1d163e150c9a888ed114605d407991f116020f3415883fb0842115a18fc5a900c60d64032854902ea03cca258835106e4ad444e87a50a0a0c7c688841d06f234fc5928cae87b334b46988b1b0b4a0d6400bd71f0f49004600781112c7e0adc6118011002e34b46988b1b0b4a0d64a53401798460adcb1f8111001e004400b86a1164234e412fc3592915005e61182b72c7e0444007801104be2c7400b817501e6150c2d4935111c64ad428291f1009a2c7c4b284211d3e2c5c8a183d900de1bd2210c1010a8616a49a888e3256a141420e890b11ce243c4b283f30f722c5c8a1856507b21bd463e806f2e5211ec1bc84c30c8a1c1469f43d99262174200bc00b2c7e003c12f8b1d0a864d4447192b50b520adc74e909302ea03cc58b8f2d0a0a126400b914284bf002c2d4800f2c7e0adc61183590232152474e8147106a20dc95a88e502ea3cb451280f30a0a347c8498a970932344400bd08b00de173c3f94011976a2ec456a85a506b25c7c09f400f822258fc15b8c230b625334007806300225d1c00b81711a7e0f6412f8bb5175a2ebc5d586ab1765097e195825e87b3002ca5980db16c24c7ca7d425f801620cc68a8d2f2a4234820b8c00b259a158c5db4017801653345d48cff1626154c6828017259a161200bc00b1a02107c69f865109a60e9c22d40118d9e155c27284eb01b6) (q (ReplayFast.packedGroup 6 0x144456085a926c629441b4877f00d60674031808f128a047ca28811901e620f2047d1f10ac252cc2d8936306d21dcc0a7808f27ea065c09696690bee14842ca85c9060605e20a7d37f06d206bc3c7821d044618c40a741af8ac216c41b48773035d06763bf80fd02aa1dc49bf85610b622b4c1b4877300d6067415681cb035f41b40bd817502ce06bc37a41cb86d20ab43b9878f056e0ee4353817b02ea42740b386f507fe072c17f8104856f04b48f8876b2e660f949868020855b42aca28419d8efe03f40aa836900d65604170814e804b01ac0128a5e829f0f945b0402581fa4d8c528877f0a222b0494c88e101a2053c0128ad30b4a03f42888ac10a861dfc9b1929911c64ad452882b707720ab453e402581fa4d8c528877f15a61444560929911c2034404888e3256a150c1b485a5062e257c17c82ed181612541e09475153e05740af802506b229b2012c11929161f5c83b8025008a067417242f98efe4a6447080d1029f024454940fd95a21dfc569804d14be01ae035877e819b092c143406b891a0334569834f023601ac1dc8a7d079203f4564854f144a238447288ed110623bc41b88a3028e0fec17b8a1b00c60aac5678a6d03660dc42378ad081fb0d3c0b18155029e2b3ca4080f305ee2b0417c889c80d703f40668ad3144a23b4451806b14f903360668a888cdb14a485145d7a0f62a4a066cad3270e1dfc0668a93076a428c2eb864d82aa2b222ebd40f0a5103369c38a930efe2b4c09892cb019a2b44bb58ac10a861714a0883c10f520ed4851852927b61e5c9d2873d05561dfc53e8dff056247c4536933b29e219b40d988fe819b1dfc0b194810199040e2da8102879f14a490943ad875a44341e7446f86fe313221bd40729750e7e08c854f06b25a6214ac4370031033656080cd0e862b4a066cac1052a0e7cb1f8a5106ba16c40aa877b01321a6c1cb80cd0bae424c00c83650c9a11bc865439f8ef62b1c0268a59270e2a342a8839e8f231dfc3c88a6d06b64e64564455f8abe0062282d42329e603cc9db8ac0862b03cc18a407f820e01fc0bc438d871a0d4a0cdc19b01ed07961f981e50a0913d639686b10509002e00584f48217002c085443f801610fa3e1c00b157d0ea600583a88a6f002c29b4409801610220e7c00b039d0966005825885b3002c16c47a38016200a3c8c00b100d1dfe0058a9880bf002c02f476d801620ca31cc00b0c710b3e00582ce8ecf002cb2e435380160d4a1b5c00b06d51d66005941e86df002c1b7475380162a0a3a6c00b18511d2e0058ad68e1f002ca3b441580161052376c00b1ccd1b7600592888d9f002c6d946cd80162ee2365c00b25391b2600589ec8d67002c50646ab801645f2350c00b1b091a6e0058a30814f002c05346818016261233ec00b10ad19e60058f668cef002c71d42f380160bca33ac00b18790b6e00582da85c3002c17046578016365a32ac00b186d18fe0058bc88c67002c6c7462d8016366230fc00b1b35186e0058c388c1f002c5e546038016368a2ffc00b167117e60058d048beb002c6ce45f3801636822f8c00b0fed17760058dae8bb3002c6d445d380162e022e8c00b187517360058c408b5f002c59b459780162cf22c2c00b167d15ce0058b408ac7002c5754557801630922a8c00b0fe114a600587f28a4b002c3fa43e580160f92283c00b198914160058c1089cb002c65f44df8016330226dc00b160513460058bd0899f002c5e744cd80162f32262c00b173512c60058bd2895b002c5ea438980160e221f3c00b07cd12ae0058db48943002c68444618016369a22dc00b198d115e0058db0886b002c6d5442180163542139c00b2a8908261048f3c840b416c13a820484e3028c4e7827304e21d62139c9cf01460ddc13a82731d010fd63b982ed06d2148431f43e38cda0dfc26f43e1a6760062052c0210a3608ec05243dd898a12ac3758912862b06cc1b28314861b002c3f987f10e1e0c34298906c861b002c3848713050a1fc4a5494c6822311e400c40f980161fdc149818311b6328203fc10720f203e422a807f02220c321ecd0cb218a112c85d4185879a02dc26786d50962061c0c287a30a4615ec25643abaa4a00621b8cdb928be530ca6a432baf260a22161c1b3045d080e72a871d1b8507b60058cc282a30a1403b80f18c4a1b12035c3c92765006600580191ba258fc5a58dc101e201ac1798dda80d701ac6eb8019259a374200cc1ed00323564078820301220344470974d1b8103c6005801913e62f7c55492d1185202f437a817480330b0c1018151003203c20a8c2c3259a002c6e0963f1696376c1798150858701ac6eb407d8fb652ea038d38b272201f4038406b95520b0c0358dd12c7e2d2c1019581065635646e08ddb25524d7c6ee42c380d637440a8d40f17bd01ae554806b1a3227cc10182c31bba05445ef817501e6144c2c88b4a82a307b4101806b1a320f2c0a881208587080c0358d190b6e4a4c5ef83cb0656376cb1f8b4b069e142407993b12846372c0e48d5880d7080c0358151856a3332035c00b0756080c0a88ddd1b820dc46e88bdf0db2239c487804d1bb6135435286e90fe601ac6ac87050c8a518ca79836905850eae03593871ab10dc603595811ab105460358d5915524e1c5ef8203065605446ed406b86e237741d58aa90406) (ReplayFast.packedGroup 6 0x423c74e9091210a3cb481c906321121ee40f3849d18a502be05780c7069603c61f280fc815f031c05781750696043c0838101022603f406e820300ba0a0c0e887f900b2015c14484a5004a039c2aa8289061603740788ea91d5a3a8c73f849d05b103c61e080b303fa03c41f990a3213a3cbc84b89ab093a12bc60940f18cea158c32a861b0ba604e428c818680af037439f827d00ad031e0ba80dd018e03c40e840c781ba05d406380f18ff24b4401240c7815e03740ba834b01e207940fe829d0f7e06f4083820300ba0a1434e80c70d66589c27c801715ca303c60b813d115503c606e817501fa080c02c931d02161fe42f7829d050a01dc06380f0815f3a6c1a58175021e267cb3480fd01ba080c02e8283015e042c81b81eb03a202741d090610632308c64183f50aa241d20e8c17500ee0bfc18d410b82ea01640e887f9066a0c6a057c17506960374101829d015e016498e87f9050a031c24440af82ea037414e87bf05fe4184185907306963a6c08780fd040601741418517206e042c18c81eb184602bc27c95d5061a08ac2ab40afa0ca027413e83e5015e41bc16787b904b212fa0f2c0dd1d363a7c74b81e5052e0a2c75596431d310a7634a828505de01da085d065206e07ac00b40c7848605d402b82ff04fa0c6c07e80dd00ba0a0c08582e5021e04041f2818d018e13bc968939d0de9042e0ba8113021e192402b82ff06160a0c085873b0aea19742748024821714bc29c857e80af05d4087899f020e0404089966901fa0374101805d00ee1fe402c805b00ae4b641d0830f0c42039408587350a7e15acae48024821701dc06e92d907420c3c31080e50d1e1a74b3482830686140c2bb83e70cb60d8c32180c70d5e1b44384822b021509662a8822a81fb0b84142807701fa080c46d817505fe480c12c805d01ba12245828529053909660ba80fd01ba080ca0882ad0ff20a1403b848905fe513a07ec0fd16c2080c02e828302ea044c170828500ee4bac177830b05fe1294181853728220cfcbd282590dea5ccc2c382f10aea154431d93ad217620bc1b5430385f20b96073802485c305d40878b6101ba0a0c04e87f908fe016412c82ff0e92173207ec0dd02ea009407382e105ca03f43fc82f881fb0b9401280dd04060174141817507d21fe414280770912075407e83ce85f30a1403b871d0e324c82172c02516c203740ba92d100b2096415682ff0b9a10141a686ae85c3080c02e8752855b09645b082ac856f0a2496c8076855b017406e8059040605d417f852903ba173212cc02501ba016419f92030493003c111c0a70445080e02e828302ea5bcc4ff92930b6e166c0ce82030bfa0c2c17f84550fa2206413e82a7060a092406e805900ae096416a83a9004a088c0074249804a0174b79817504060bfc4ff82830bfa1154029859b0b6e0c2c3e8819d10320a9c182805104b209f4949800f05aa0ea4111d0870b4e40f2101c9ff033a166c2c785950b6e5bcc03040dd81ba00920e5cfbb2012106489f41af8d3e08ac3ac405da9f6067402e8024833b05a40b381750fc217f417781bf04920a120aacca105de060a0a7c5af0d4a1612024c0490405050e7799233089e4912094cec722b2113c8ae40fd85fe0c1419f83a881eb11e46e18018811f13a400c40338a2e4f22012c0332de6009203fc44f003101d603b8e35025205ca038d3a32e9901aea6c8018806701c43bf8033159201ac528854f004a14443aa8ac12532238c47292b5106e01d4536837f00fe1d6c07993fd15124cec00c812f156901fe038877f00662a4c564851115824a6447688a3229101d60198ac900e21444560929911da228c0358a510efe0d6453e85d7191d01c60478ad100d629443bf803315262b2494c88ed11460d74012807114fa175c29383fb03660aac5848691159d01c60198ac9253223b44518a6d0efe29f42eb88c480d701ac52f9401004901ae0198a93159225743bf80250b6e06040358a8901ea294403f8ad127764fac9c580711582159c53692990f2200641ad865311ca0ecc47780750eed01fe0198a9301ea29440358a8902c21dfcb3a8ac912ba00946af832315822b3c2d09299123a238447283f101a222cc9bb8523004a357c56083750ad22b242db874f0eaa41b403f86450032152c55a40f595921dfc04880d111c24a64047c8ad158101ae3bf8ac912ba00949e1809b01a22b4447092991582156c31c40338efe00942e281552c7e0e5c528806b030259d44ae8a930122034444c808f1512514c5368033094d023eb1f8a510efe17140aa8397004a4ee45688b090add01aea078a5e804b0094544877f091a0d3c569806b14be4e0c5498169091a520404740e58512292403b408f804a2a243bf8ac115a6023c1da80e512be02ec56485b115260d3c08c8a130a0903963bf8ad312be039405d814e81cb009454440bb869e0f2c2a485bd2a9e4a640908b430b22007c0af88e1110e034407a80e4811f2b04012877f01fa02ec04781430efe4e640a7c64d072d02ee0a1811915a616a43bf80bb108e0fe42be889b26f212043e040bb8286053c05d4143804a1dfc1e5888e8177152408c85bd004a1dfc4af83f71266226444e815f01a220dc54f8143028e2a244ad80ba829f1dfc012834f124903f6012877f26b2023e1a78a88804b00945648ad301fa))))) (q (q (q (ReplayFast.packedGroup 6 0x8c00c84dd0a1a5a7c91940558032042406c84dd00aa1094457881b01da3fbc7ed81ef277d03b621288af10364d840ed82dc80ab00a478f8f8f1eae01140f7850d2d3e3e4a029c051002e03d402487150e5242740698e9f00aa014c91b92491f2a45849278265265d005e024801701cf033c02440d380924c0490a8049040e014416e86bb0e4203d2067c21905b901460128049019e0b5c33980b9050e106c39280e701a609c402840e7819e012416b867301720a1c3638e490966090c4b740d38cd21ed421840cf819e00fc0ba40cf817222b406784a50862189c40c824d050d033e456842d299a19b205cc8ad0171031e084804881735d940ba40b188f60062024c26d0092233a057c7cb214502b62db836680eb20c4a6c84a480930124851864b219a1f2c03a40578d1e1e4c3254049815a009402b80af09d200646508831009102be07086b10e5d015e05680250e3a015a056c0250e7e038434787190c324722051d6691c79016e74f909b089e425a028c0510e3a427438887290512016c01286e909d220c400c81290286028c76c8e831dda049c01780ac8147011c05191c10cde46f2051c29725ae21a202ecf8b0cde3e3a02dc0510e3a1ca4136405781c21cfc27a405185ca01440124055a4923bd40f7916080a711044188e5480a30b5c16880f50ce61ba4389871f050e0c1c0518e4909660144341817502f6179c01f875e80a34274296860700a2089c22885eb00463db2028cec71de63bbc12a8e90802f1c94851400f85121884072400b802e05d402b80370486017407982832cd20404083800b009e2054bce84550dea023403b81d10aaa05ec05e830b05fe267c2cf80510456014c2b2879b0f3a19ac10586e307ca1dcc1a3828d001d014e68e86cc80a3080c02e855100ae05d401b81010016205403b8113009e1294083979d01ae02342b280510a721e2c23a405180ae05d408380370016013c0468101102a01dc185801704060174a498528801f137c26282c709b5002e012800b00b601741018051001e17c400b805702ea00dc141845500a6038cb0981af05fe041c0b483e5067e02c2007c05100ae05d401b828300161154029801700aa02bc18582ff165e4f1400740af833a05a42ca85892cd2090c03040558406014402e852880a3015c0ba80370506002c22a805302d2038c02d801700aa0144195872306160bfc9818321049101460ba80e300aa044c005816700ae00dc141845500de067411981690b2a1624b34824300a2018202ac00b00ae05d401b828308aa01bc02d81070226005c031820300ba03cc02a822b0d9e4ccc057405580ba080c2a8400b81c6016c0ba81070226005c02b806304060174079817b0b3e002c274805504b202be3a581cf028231e4230405580ae05d407181070016173c02a80530226267400b828305f202bc0aa805105121824385868f0b66190c076405182ea055400b822b05f2015c08385cf00a2014c02d824306160bfc13e81bd0f3654742ef865b06aa0f9479e8859068e49847fd91cb24ae0a6c92f40af82ea005c071800b00ae041c2e7805300b6090c195872306160bfc981800f07ce5a54111400b81c605d4083801700ae00dc101805d0a2e002c05780b90a521e6a05cc473036e023427694e100aa130497482888017038c0ba805700b6040400b803704060174141851701f2584c2f8822b08b2002c05280b8801717c411586cf00161a943ac961300a6015403781af003213b40de86510982589c94240b984561b343ac83e50ece484c92e81ff239502c616a80a70eda484a02dc175020e044c00b8057006e018c101805d01e60a0c28b816301a6063c881817b2566065c9bd8531022e14f409883c10b3e038c23984c309d202c407c85f10eda08ec02d91b881631e7c057c75706160392044c0e30049005e02b8175006e04041828077102a005c00a805105121a3c17d805d0496480c33c95e90b0605d417d9203022659a496e8369065e048c012401780ae05d401b8101060a01dc40a828905f64b74101805d0506145c044808d0dea038c04984e901ca192c30280a5002e0e242f8801307ca3cf4b3d910922460e3488d40178a2e015c0ba803702020c1403b881525ba0234044971d01c613a4144868f0506080c32584890dc2029422a817b0b0611cc23184712cd21dec1b48017259614fc16a80a70f1a49748e592610de6070200bc51700ae05d401b8101060a01dc40a92dd011a0224b8e80e309d20a2434782830dea080c32584890dc2075405280e50c0a11540bd859f08e6130c049811313320d2c031805d01e6045c0a5818122060f0402d80af01623dcc7aa8f431eee078c00b40b1acf643f47e990d9005e02e2057c50f2cf6145202dc6b300b602bc09f8b750ac62bd4576811d15d102be15882b316ea055c2ee405b8d6610fc2a1955111ca20dc0a28b7515ca0af426d405780ae0374141817507be009202bc05701ba0a0c0ba8101021e1554012405780ae03c420380f12bd216d42c1858102d2015c06e8243040601740ba8101020e0c1408782fb03a20a240a6808b2c6e02c4324804300b6033c07380af07120cbc063853f03ba3abc81990bb0ad6110441440f180ae03740ba8305056d031e38e8528815f0da433b4057815e0374101817501fa044c07881d10216015c144830b094a) (ReplayFast.packedGroup 6 0xbfc949805300260b7a029c6250636014c13e404b806600340ba92d100ee012c3fc832a809700cc006828302ea145c9688ca1009604ac3a680dd006e0292025c00d00ee05d496887f8806700cc0b1817b0b6a53ec94981750a52012c06286e300aa045c02d82c901ca0a2407a86192eca021406b85ad06261f0c932405b82c653ec9498529006605d496885cd00ba002c06a929309124c7407f4055809602f40ba92d100cd012e0b194fb252614a401981750486145c96892cb02561d34098969b009600f417f80a504c2192c350818306160c14980909d22e247f491082dd07ae095c10283190941012e0b182430e9a5a6c09594fb252614a40ba851725a2048a019c16302f616d4a7d929302ea145c02a9443018a054c019853b0976130429480191d6625fcb13805b09e6032c0258286819701540a9929302c653ec28b94430a76031425d817b0b6a00cc29484c112fe016c27982430e9a5a6c0ba8eb3003200f4130804ba6fa012a02dd29300160374115821b01c9015602a828302ea03c41ef80e280ab058ca7d929302ea00342948055033e54b428980cb04f2016c18582dd270e0f5c10c8215033213f41dc820521e5032e0ba816302f6067c96885bb0de9015694980cb0346015414340cb819610ec3a640cba526058ca7d800d0a52045c07881750486145c968969b019604ac81a80a481e3058c0bd85b529f64a4c0ba82430a2e4b44078801909d214a407e80db01b21d34965812b2d36042c091c117021e029208bc64b0835042e01e84a5014a033cae840fd81e200640ba92d100160a0c04280cb01b903d606e800b25264b44144807701ca122496c89d5270e0762078c16302f653ec94981750a2e4b4422084ed001a002c1418101021e1bd41f48013017a16ec9ce82df014a14c4120805703720c2c18283e304b102be3aa80af0fb21f3c15380f121020b6a078c7d90f9e0a9c0f98ca0815f1f643e786bd054e00346508293210202bc0d093d881a713444888596818f1cc41bb40af8e82157413e40838a0615dc0f8404baa7e3aba01cc1690761003616880af0e3e34d4057871f0e521c4c16882d701e24c040068017213a03543d985e727a6024c84f84172076012c7e3400d85a202bc394871f001a105c85f400d81e24c0416b82d101a602bc39487250e261c7c0638019007211e40df80d50bce4f4c049800d01063cdc24c90b6810709d407a400d81a602bc394872508f2020c03182d705a203c435a8039034601bc28d94fb0e3e003440495e902ea167c07983050bb60b641dc863f0c6603e663c85ae81eb3c9c78c804b1e71031e078930105a21b1c057871f01a61ca4392871301ea3cd413a928124ce031c8b6849901aa12f427f900081eb110416882d701e202bc38f80d308a2112c07687b30bce4f4cb1f937a81e30b4415280ae81a702bc168871f05ae12a2063cf09089a499a057c00d05a20b5c06383e5011a08c4386871b0e42091443080ae818f034c06392e305a1031e06982d1018e106a076ce8704ea3c02063c0d3018e0b4416b8442818f58fc06382d105ae1ba40768673260203c400b86ad23e205d4314830509e213f4219820504ea51f43d140f185a21b1c16b80d501b61ecc39585e50bce1a8c373971d26f503b620d82d081a70b4406982d71b3e039e87690a281a705a400682d105ae034c17796d104e5034e87a82d0818f003406387af02d209cc06392a505a60b42063c5b7001a0b441f28765011a031c41d825a818f003404682d107ca0b5c38d87210d7a0914057c6730f660f4c088408d80a21d9c1a9405b8ec205b409882de801b4b440ba800d017a016c033c19f0de9016e02d800d02ea4b4402ec7f9050d016e00680bd02ea058c4ff92d100aa1bd2006c2d105ae016c393800c80b70b5c96581310a7a14c40ba82d100b61ca420d8305031214dc27e405b85a20b5c96580df292e4b440ba9035011a070c29d85310ce61ae423a400d8e42037c06a85c30e421c7c38d82d105ae016c29885350a76049487a868f0d8e0524361800d014218049bd83a50b3a11d455e96010c8d016eb81842880af0cac65040558bda17ec141842305a21b12029c7bd0846191c34782b880a30c9c1a9404986d20f048cd85110ee60bb49f3816927564e3c9b79543260a50e4bd29173022e1a5c3d884cb075a599c83687a10e7a14a4024806300a22fdc5718b910b320f4420e82fd0031014603183cd1972337c60c83d10b320064012841d06f1012602483cd1972337c12f8c1880932fdc571825f172100a68e6844f23a9005e02480170052015a00bcf2f002e071a024c017038500a600b804900520144394841a80a3005c014804900a2123c07a402980a2014c024401780a2012400b802900a71c8438d80f48053005c0288049018e00a407a82190e4d00a626180490556069c00b869d00a609dc437890d1d3e034c7ab804700a23e2c01480d91e3e01547c7805d089e07bc033881326265954380405380923a7c069801700a61024028804901ea189408480d91fda3fbc7ed96af0ef210347ee82a11fe5014e74f80170c4a034c028805301ce03d402d8779207602bc154829f231902be11a8cd680b7014402d405588120122029c01711b602bc11240179d3e034c02880170092427407a80532146016c02a8f8b22b248c408481ef008e)) (q (ReplayFast.packedGroup 6 0x5c59a409b9aea026c6bf411b9aea58fc0ba80f30b222cd205dc0e1024901f601b806d004101d604085d480e759a40a981b300c100760098bc4802f005c3db801c802f012400b854f069e046c0398075079604842848923164a03cc04385b702fa056caa78cb680eb004c1a78bbd253223b445182f7173101ce0248013002e0d3c2da807302d62eec2a7811b2bf21354472828101e64ec45e087692942038caab40738b6a012400b854f069e0f2c28480f302fa056c2b680d111c257e46b1401d802e0074039816a803b012400b834f144a23b445182f70026171418b813713522e6405d80750b6a10fa00bc54f078601241a7811b002e007c4688147056a20dc40888e5125652ec37e945f002605cc5d040178092018c1e1801700260074090834105560af415a84c309aa016c3df81b3182500760b9816d00fa13545ce801d17c505b60b9854f05560ad44e38ba1036605b4afc8b9c82e70d3c2888173056a2e920b9c3fb19362fda0b6c8e111ca220c4778db92b9a2ae2039c0870241005e2a7834f023600f415d812100e605ac1e183b311a2018c00b416b80262f0a0b1c0cf052a0062039c06900c601ca024c0130091037e14a84ba804b037c012410f821e009203dc07b0049023e0478024810b0214012406f80de00920acc4e30049055e270802481b30364012415589d6009206bc0d70049036e06d802480f301e4012415385920092036c06d0049030e0618024817f02fc01240d581aa0092009c013004900360068024806700f4019411d878a0472076c0ed1dd9052e129819a829308248514121879604820a2c381246d050e0f381c4828300f442e413f83c60ba207bc25301ed04f62d18570827721e413e4139807a091a09ac03d0c9504c601e8664825b00f4320412b888210aa094c4410859049e220867a803311f400c412588ea0062091c4770031047e2338018822f11a400c410f89ba006203dc07b0031042e22e8018810b021400c41098cc60062082c65f003103f6333801881eb11cc00c40f188ca0062037c06f0031038e2ac801881c310e400c40cf8aca0062066c03d0edd01d61e5859129962122039ca250a9e046c1a7948880d30ee400b40498ee2115c03480491806013471640698092033471580751801012660184570a22388c066963f16ea012469f834f146638bc70d807301750126b1f8b750a22388c06680490dba01a470c95091ad501a6711963f16ea012422b929911c203440488d7a80930da4711963f16ea153c08c84570a22033429482ed064a0124aed892311c64ad40678c0b034a0384188873d12160da417680e106221d5c0969423107e236c0718183045a13f438183f9027601a2071c1bb068503861858b2e819f144470d40cd88ae300c2db963f16ea03340708d3f069e033c67440e1819a58fc5ba85b7180633a4067835d06de38b2067c3cd072e3a9ca1140cd98060e5cb1f8b751af6024406888e10c724a6470d40cb9d1a59f474940c5804e4d3c11f81fb2cfa400a033c0671e0d0306223833d03f6511a05ec6ed06620ccc2c69304814b103c86340a38ce20062040c01909ce009203fc081004901d60a0802480e70e1c0e48d5a80bb17143408f03178a0bcc6bf405b81c2009200dc01b020e006c96e801b007632a403985b7023e124200dc03b007a006c21794d106da044cb68401b8b6e117c235966900ba01d4236803b007a53642188b450bce1d743ea92ab0b2601fc02d80a30e721e3429f893f0bee0a1c144824b01aa006c0ca813481470e2410f828880b700ec236807500ba11aca6c8431168a01fc3ae92ab0bce41b41b2805b032e033203fc75d255617a4ab1906d004a016e02d828880bb2664a6c88b480b70034969852480af05ac1a4826904a23daa029c73f119d00a623c801900a6015c0148edc80af112c2288eda80a711e400c91d51dbe11348e7403d807a09b401e85b72cd2233c1a28172807b016c082805b00ae00f402e82db0212086410b94450fbe006441880530e42109a02ec03d281e016c00694cd05ba5bcc00c88310432085c1f2808d0efa017400b403d80b6015c01e82db021205d410b830b002e01fc38f872107d501fe02d805706f61f3a01ec00d05ba085448c800d05ba081c10a82170432067c02d80570b6e129403f80d913fe090c0ba85fd061611543e8803d0a4901fe23c80530031019e93a844f24c9017612e8f991f2e113c7424053802e0174029825d1da5017691c8fa904ba467a02bc02500ba0b4c082805d001a18948e4868d0ec6015c4fc9323133e20c400c8013014602341f2839c80bb34d402dc5b7243e267cb34815880af0094261805b00ae0034a6c84a5019e11e202dc02500ae16dc02d817d00ce0a1c363802500ae016c2db817d00ce0a1c126805c80cf009400684c300ce1eb4346805c80cf472439b8a1480bb130c2db86352cd25364087859d0a665ca202dc5b70b2a163c2cd81690f0d015e006807b00de487c4ff96f302ca115435b819f0d820a1a02ac2db001a0b72029cfa11d123ea4025c47900fd00f629588390f3d00ce65088790305004e01e8033001a0a0c0b1817502f64b4408786f500260c2c05e85bb00ae065201ec033001a0a0c005816329f64a4c0ba92d1009600f437a81b3273a060c19d8550807b00cc006828302ea012c01e80c102c6) (ReplayFast.packedGroup 6 0xe2c125416d8dd21b7a0b4c719009105661d7801c827f05a400e41278dd214a208fc6e90a49045e1c583e481930324913410bad16540c0eb4109847a0072078c23b0039032e21e80c309750316a79801c8183005401a40bd8a524ec429240b98c4604fa00ac12701020052047c3b506a101169c3801c804f3abc7e894711e790056013812702ea142c009810b01e203fc45684452eca17942f387450512054c0ea81d3002a092c17680bd0c61009e093811f01fe045c0ac80c10172023c0ba850b02920364024810f115a1114302819103964a3c084932d0196214c06280271046001402280a91e45056609381750a16090c04780b9103214a2084c15902123d3c7eb90e505520c220acc0490dd640b20a4c229001504fe27b84451329049e07f8175007e049c14381472e6657a412585e7027d051e2da8128827f05d401f8684824f188c34241099f6244d4b3e9000820b01b417240ff915a1292073ce3d00390326775844f2449026607081090161020eb4d808280d33c3c37b8f0a804b0e2c3df400d836601da000c0010016397c0ba82430a2e0a0c1728089006e013c042845512de05b41ec821d0ff201da000c00d00023abc0348f3d004a008cb17905f0292025c0a9827f015240cc410881d26ca205c86586192682411c07f8239008e43e486a8637097101a601a800d0092434437b90cb00023abc8518f3d02ea09d424d8003104222a44a090bb007e22b4b934001801a0124851803501aa3cf4000838521a21bdc13a90cb02a61a4a000cf3d01aa3f4404a93232066039c016827b0152417c410881d00024bc486a8615041a435c823829f027e240486581df0c6e0884849404b810a0b9201ad0c500a202648789055019201a401a804b10962194082908b024e543c10690c102ea4d0ca2e8fca824f041484580c903b605643ca812702461492082c04b1096219401a80c900d2014404c90f1205641540fc81df217a40fc106934121824d0c7e5404b813240ac0a390b300a243c431e4035819201a40ed8159013240ac0a390b3006a014487890551d4a012c0f0817d03ee40fc7e5908b0c761e547e1934d217e430c30a884b10ca0a8c10990a6819305640289055213203241e0838f003a13ecaf3869b0a5103260b9906b02b2051c8598051013243c481590551cae426472c90a703064304b4f897f030a16dc90f8187207e4c247e5809f1c7a0f9400e82df03160634064810506520cdc0bc972f0de9061e0ac81471cae3964106820f0095061633094b30a51060e04c902b028e42cc02890f1035a212c432905504724d0c81f8fcb26820354025417381320144155807682b3026481581472166014487890550dd20034034906b049e06b442588dd02b242f4862870921820a44343862f0dad056604c8051001a093c38b90c4828f026402880b9050d0266028909902ea0bfc082805386360072025d0bd1d4a012c85940519e660144029902b0dde051c13d806901121efc00581a910a2224c0ac86e9071642641de87b7218a0dfc04c415980a2014c377814704f641ac815806901121efc1c58f33035221444499099262e422a0a3c05100a640ac79990bf0512051c75281591f9605f4a2c885310462144449805100a63ccc3778173000505f60f081fb207e4d0485e417380a2014c377828902a6051c75281591f9642fc81590990bc61a940ba803f077a0e2c67885e70bde1a1498e8401207d05660598024828f01440298289217e3ccc815802d0dde03547e580952cca0144029902b0c223ccc01686ef0361014e374805304f209f483582e5217e002c10e814680a700f420b88db217d01460248051001a41aa028c0510556014c00581b30556012414487092189014615582e500d2014c0058f3321324304028902b051200b40ac90b3035a185c426887305820b1414b83f3207e0844845405184fa0874028416b801a01220acc62300160b9404280790d09051e37d87e8826f09b40a6803d0276233a029c26d00a60222091c5b10abe1752082d055072a41f207dc159009101a60ed800a80a30b2c3968048803f0a540878122803b007c0ed800b055604dc009801d02d6051c2108d7506b201a45de929911da0144a1f406982d6007c1ac817501e6076c00582ab026e0e7c3d283cd0b4232da00fcc33003a59a41bf801f007a16dc3aa840302a606cc03b82890d1e04b43e282cd00c1007e61981731aea05ac00f8553003a144419285cb11c64ad447080d102ea03cc07d87a518f2018c210810502a601a46b683a71ac1041606e80b307da2a7a07dc013177a04bc5dd401f803e01d46ba401f8b8a00740518085002614441bf8421023600f400f806907c22f0c6b6873d0b32107408880fb021e01246b28185197502ee08280ba82e7051c00e41378a22007600e842080bb049400d8018803b05ac00e8d75002604dc02e401d82d635fc00e835d081e5c7c28440758b6201d2032c06505ce135c32888e5116620dc28e880082db00ec09440758abe01d20b5d63f1669056e04280dc828f004c9668121011a0f943718d67215904862d8856102ae175208dc153058503ee0478110815f023c024409ba59a012200fc03d003e01a467d401fac7e046c6ba85b9003a0f2c04d8511015e2ccc4e989d11ada0d3c2a7801f0242142407d9298815f007404d8d75015e))) (q (q (ReplayFast.packedGroup 6 0x1ccc0f982ea8087473406b8fde8077067c02e803b026a09ec3478043003641a2021c03b026a0634347827b033e05c42618645005226b4311821100b601047bd91051dc24d940028ff08083027c0db824f01cd00ee0cf805d02f200ec8e880ff051100ee02e804104f201540bc803b1f4644a4306804301aa08347fe9167012a078c205404382f2130c322807b1e0100ee020815304f201540bc80691e9e00ec7458ff10086011cb2d8f5e8077010413c8055098600ec06a910b0a2e16d43af812901be0642034c04100d201bc306967c80df010413c8179205d01a6020827900aa05e4261864500d244f47eb80d5036e3af422881750382072c0c5803f0ebe15440b1819080d300b4306804102a609e402a8179036259ec4298855000a208c46f8ff10006082c0b68fcd02f2130c32280d52c72031c76683830026048c3bd86da80ab05c40bc84c30c8a3ed4133860d2cfa59ec802800501aa3fc40344041808205e484e805d0986191402a806f1f4609bc894821701da01ee228811080df03fc0e1404180ba067c0bc84c304c2474435882890c560104339805b0d0a021202ec19f02f2130c02e806f00f609843588fe101563de203dc645083a130c225811100de021402a406f80ba191420e84c308960444305817102f2068c987812504f23ee47218fb51c823d3c1068f5f03c606b442a88df00de01ec1c182430a2e048c3bd80ad0aa1049602e8179033e182c225930f1ef10176225860b033e05c409a827b261e3dec09a819f031a09ec305844b04da1074261864500ba0492136cf7d220e00b498541258d1e03860dd821080bb038402e8125019e03ea070c0e1052a2f6a00dc01b045b188c10841cb8b6207020ccc623033208b41d5410b83962f92024c10b009102f605e8048821b0434024408f811e012208ac115009107e60fc80488107020c024406580ca012200bc017009101a6034804882ab0554024400f801e0122072c0e50091053e0a7804882a3054402441f183e20122099c1330091047608e804884d70f7402441ef83de0122133c2670091021e04380488323064402441eb83d60122134c6d9009104d609a804884cb0c74024426388220122130c2e3009107760ee804884bf1c3c02441d783ae01220eac1d500910976967804884b71b2c02441d183a2012212cd2a90091095e1fe804884ab227c024425387360122128ce0f009106fe0df8048837706ec024424fac7a0122126ca2f0091092e49c8048849327bc02441b5836a0122123c4b7009103ae0758048834f069c02441a183420122122c37d009109065928048833b0674024423fa98a012211ec783009106660cc8048832b0654024418f831e012211dd223009108d673880488467171c0244231a91a01220c9c193009108b6b258048831b063402442278a8e01220c3c187009106160c28048844b58ec02442238da60122110c6f30091087e3278048843b0af4024421b855e012210cc6a90091085637c804884271a94024421192360122107c4c90091082e2698048833f1bf402441798dee01220b8c6f1009105b626a804882d71bfc02441698e0201220a6c651009104ee26b8048824f1b54024411f85660122082c2b500910406093804881f7047c02440bf8e0a012204dc049026a05c2045c16d009101c6038850681130aac0054049809205ac04580bf0111022e05f808b013605ac00581b306fe0a240bc822a811705ac07d81010113022c044410181f605d40b5800b0506004c04d81b323e20404082828900ee00840bc80f1022e27c2045c17502d6002c0d991f102020414045807681f700f42a8816b01f63282082c16b0512002c082806d02d2052402c80dc81f705ac09d404982d6012407d403380660a4a09dc03d214641d4128826b20be04ec86840fb8506002c0ba94fb05ca041426c409b8136116a05fc03d02d609b4467813b0299026e32b809b02e902de09f819e8097012c00540af840e133a04dc16b050605ac05782e502d6026c057800b00da022405f86f48137187c057809b086a131c01a40af813610d405780fb0026410447088bf0c3e434c05b84ac8137004c2e2809b082908261ea93f0840f18cc004846080e3161425880712ef10816012805a83ff004c0534057807a015c131813b08a507f608b9094824b157c09240bd8dd202f20fcc6e90971020e3748398803b020c00e401787161ba400b41558dd23b0a039c38b00e501260aa8048807300e400e400f8dd2003a0fbc38b0ea107ce1c582b681cb1ba407241518dd205420f8c6e90cd907be374820e810f1ba4043408d87160232030c38b00c10646374819080bf017c00e41eb8dd24df20f3d203003907963b5801c83c31fb400e41358dd204d20efc355003907763748e0083af1ba46b741d58dd2082a0e9c38b1361074637486c8839f0e2c95641cb87161aaa0e3c5c1003907163ba801c838357a400e41bf8dd21a6a0dec2f5003906ee374897e814f0e2c05341b9942e00720dbc38b2c8506d63749310835f0e8c00e41a98716558a0d3c6e929c106960da801c83431ba49ca419f84e600720cec6e90911066ea04801c83331ba4533419787161a620cac6e91b91063e3749436831b1ba4866418bade600720c4d3d90039061e3749352830b1ba4964418387161b920bec7af003905e638e804882e7) (ReplayFast.packedGroup 6 0x22ec47080d1013616aca4c8209143615ec2be815f02ba02d424f84a30f76104c01786130152208447c89170ffa19642f0802c8063013400dc013174a006c0098c068037004c02187b70aa2011c109816d0b5623c4473890f00b6010c3db8551000e174c00d86d102d605a4322821b0235006e3db855102da001c10985ab11e2239c487805b0ba6010c02c81530036008c08d8057033a00c202dc11f043e02fa02cc135043649ec9458245024e043c307405791c622ec47088bf021e183c2418127046a128c9928f14808f16ac0b688f111ce243c2a6821301360414099824504c602fc3688645043e011c1ae804fac7e2b8a023c23b2432054c0878b84808716ac10987b70696004c0238043020a013c02b816d009a23c447688e71146243c05f821f07f62e441b280a480af004ca73404f8026539c02387b70086004c1a58c07008304141e68040808f011c00980af018a013c0f6805109c9013e0238013015e0314027860300a305b4b90404f808e004c057816d018a13442f9955111c2238c45f823f0c5a0e9c0878034808f1edc43d85ab008e013c00980af02da015c02885f3280a034a028c7b7008e013c0098057015e05b443d85ab00a21334488963f0bfd015e05787a900ae1d0c13240578b5611840b6963f01a5013e3db804710f6013c02b874303d9015e3db887b008e07b427280518b560d2c97c85b50226038c105805100ab004c057405191e2089c472404f8f5216ac10987bb12764ef426f816d2efa5544478854125f217ca023c34b023a010a022c0a71e8e42c2021c0130086004c0808d5507ce42c2021c369174a0134676404182da258a01fc213252900ee01f81288067043c1d540318c320552012c6210421008e0058033104d006e003805b1f5e3c1c02b91dd0046006c018913300ee00143479275034e1edc01d9265004a066c285818880770efc92040319e0e03fc0c691a3012e03dc410881d0ffe21940a189a722d649f44fb80670221006e8ee927b050a045410a81eb24e9001e01a80630026036c06b8283001605d40ed808500fe01e403680f308aa53ec4ff817b0b3e051c2da8007003642ec018841f01f218fa018c5ff18f2133200dc0630bea18cc9b9841f0f5637a400291d31ffe051424282bf2339001e0a7825b18f207442ec4005826a00ec0038221003618340fa8005083200c47d78fbb002a3e9c0d6884b262607a40eb8f608063001400d8007026a00c402180150081010e01d813504f60634003801b000a013c018860d03ea10647d6932d10964c4c0f48044808304d413d818d009e014402380f10036183400381f5000a1064347848b049e075c02a81ad10962134989887303d2010c71b80411eb101560fa8fa51eb62a749964051826a006c306800703ea001420c8f2e808f04d400d860d000e07d40028419044200ec02a80511f263e347ca80151f1606b4425931303d2011a02ac1350036183400381f5000a10640c6827b001e1f1c3e6804f1c8a391c0304051826a006c306800703ea001420c818d0c8a01541a583f32b2e06ac02887b710a2416c0ca888906c20c5c0d4405580aa04d400d860d000e07d40028419265a00c4028884b109a3e1c989887303d2010c7b08f9f065a074a02ac1350036183400381f5000a10647de8051826a0014003801b03ea183401d967d0356212c98981e900620114023c2250306093c0cb815703ba04040508e370f8a1f2c2ce404583ae3d72021c3ef053100c609a860d2cfa088479c4005800e0884021804501ae3f3c022813504f6010c003801b03ea002c03c806d01ae0054306818d0d1e068c02380f1004203a40288f1f1fee3fb42c5840b009e212c0028ff510ee00c47df80ef1c7e3f92028c1f50c1a04d44278135077a1edc0704047808a010c003801b03ea183406b81351e32102c0498182808b04d413d80dd026a09ec322800b138a062c09a818d04f608a44e28059045e02740ce81d9065a06940f340438076014200dc03b00360142020c1bb035e1f2c108401b800e08840c6801b206100b620f8746803700b4347801b031a40a40eb8007026a0634020901d00863c92020c18d005a035c7e0402d800e088409a818d04f619140168041002a201406e93cd029101060168007044204d40c6868f04f600ec752805b1cd244c42278041045a4492016c007044204d40c6868f04f600ec322802d00b639a48988111008208b2016c007026a06343228015021e00a4112802c808700bc4df932a805b08848958ebf1fb23d440178201103d00a609a818d04f6010a003c13504f6001c0c69020800f04d413d8f2b026a0634347827b00761914003802d237e00a476e86231286084442887b7112608141de402d826a00b4049813504f6001c00a8095008a011c8344045831a1a3c09a827b0c8a076c0fd814d11e63a3c08796732c6e05cc0224047812a0014322813504f6001c023844f1d35011e09a818d04f6043c4148e8f0087002c11480132c6d001e09a818d04f6001c02791c5031a04d413d8007001e1edc347801b0076011c0498095008618f4428889303ee0ef2023c135005b1834b3d40078c1a04d4b3e803b026a09ec347801b008618347e2802d026a063413d81a301ae02748ed86152cf6212c002800710ee011a027c7c9001d011e0278031202a00dc01080ef235a)) (q (ReplayFast.packedGroup 6 0xa04fcd55000d02768b980068137095c00340978892000a04ac00f04a1024e075800281230244003408fa7fa001a046c241000d022e1798002811308f400140098012000a041c12f00050206484800280ff5cec003407da8f6000a03dc49d000501e620f800280e7168c001407186b2001a037c35d000d01ae1a7800680d3087400340678766001a030c3c7000d017610c800280b7083c00140598416000a02bc16d0005014e0078e04809b003c709404b801e3882021c00f182d00fe0078c608077003c5864039879a001a019c105000d00c60078a3a805f003c66a402b801e338a012c00f19b900860078ba28033003c60440018056006400087070041000601580010043145c0194001805e01d40008019004a090c0ba80210cfa033c07e81130085008601e881902a620b200cc001005601d414a802f02c60064088855101c616dc90f817b02ea145c8f88165088a032c2f68020805f009406a851701bd00ae0298002804b000c029804a801f003c0e58007000600941da87a9078a0952012c003001e00941058074804b000c0038025011e00aa012c7b7033a0094344808a804b003c2d880250c42188cb7485e72e66000c003800f2c7e004c10987b7039605d403a83b502e603cc0a8857905562c1c1ed8b9e804b1edc0078013042217ec012802f0b12072c04680070136003c0e583b500ea004c3db81bf022e005401680c8805f53ec00740258c8a0094015800700061edc12582ab01c900960128007013606cc3db819d001e07e40404025800e00941da802b8396003a012c0070f6e0844347800f0b7e026c91e8e770056087401780ff03aa0092017c2ab0f6e0392015c007000639dc3db82110d1e4624322867f001e16fc04d85ab042646fc12580bf04fe07bc11b890d222a456c4369379007e1f0420986170f4e23d2012d23d231248bc7c6915b012e00bc11c9314801f1edc00781f0803f030cbc5400f8f6e0404003802b0f6e003c108868b01360ed40ce819503be004c05b400f803e000c00780250057016c00140258c321884772401f8006001c1da80130136084c3db83e71aaa497c0ce8195027e071c7cf86050c32189492e9123000a59ec04b9198800f001c0188013003e58fc0908075095a15cc30f8119048e116a00fc013086a58fc001816d0b46001c22d84ad122215ca00ec2690005001e00384350062144430180310242016430f40078006015c09a869d0b8a05b4018805d005600ecb5986032aa2239c487801d004a040425f804d0bce1a2c0848039000e191407a80a3017e1734155811f003e039430f83012b32125c0a58e94800f040401880cf000d013600185c5020200c4067816d034e001e003804c804b01740cd401d807600c401580cf00ae04fc05d802502fa04b4098801c804b000c2e2816d00ba00c401d96b30c0600ac02b8101202e4994280927f004a1a24346927d0756097a01dc0030056017402b81350d3a17140b6813f083a005401d86032aa2066c4718199117604f430f403b826a005431180b9006216d49d880bd1cfa06d2015c00300ba015c09a816d0b8a04fc015801502ee00ea015c0030b46171486d88e31176017402b81350d3a05b401896b30c0651ec129819b083e040491b849f090e0eec44a802a80bb000c02b80f30d3a17140b680310316070408085b5000e5d94301955128f6239c067804d121e19140518089017d015e02b80030b8a040425f805b8426434202bc1e10063000c02b85c5001e12fc018818a806f01b401b80ac8063015c2e280fb000612ac02e805702da1534afd88e300b6168c01e963f02c216f42b9851f006a428c72e8393002a00c446a405d800612ac02d92a1000658fc02d8181001e01c4103405b802612b202cc00302ea01d4079826a80af004c20a40558006020c029c20b006900ee07f812b0076179430e86230c4e5b441438819030e040408640518e7a0c52026c0b10f3221ec6c1401f8006033c087801f033208c2021c445003d01060ab80348007195c0098be5000658fc5ab4003800601040e580031be501066f98091108620dc08c85b100ea200453c8043007a4d7c62894fb048616540394003800637f45f2804103160d04048813b01a201ac4708b3a808f03cc0cd404180822d5c69293630d010106023804103922d5c0bf8dea808f04fc4ff80439bfa000e02187b70202195c04d8001002a42ec85183b502ea3cf4001882125e218f481982ff00a609e4182822a8087195c0e583b50026042c0fe4041ac7e2b62016c0db29f605d4005816702ca01f200dc1010001003e3db85510086424c020802d0136006c3db801317f258fc5a78259069e0d6469b8c5f02a606cc00781e4808300b400d835d0012004cb1f8adc805b015400dc02d049a00b400d87b70aa216ac020826911c20344a8384a1030205b40f680d3000e0a3a020c02d003605b43db85510b5623c42a688e104920edc2d580011cba00545208031a176124c79e402d80861edc2a8802d0062084c3db813f00a2424c8688041290204d42ff818f06ae0d7c2fc81e50ba1010609a9389031e28140d0810702dd00c6255802d805a00c4676402d8062006c13488e3256a026c2d58041005a350cb1f80c516f21e1470f8359038a31b2016c21302da09a4473890f020a05a411180bf079a23b445188e326f2) (q (ReplayFast.packedGroup 5 0x308c004c00b0006054c14185b72cd21d5420181b30022006403b812d02621f1406682cd25c21bd40368545039e06f2003c0fb0006004c000804503150006009800d0006002c00a8021001e0244422890f000e00046318153003206cc141869d028201dc1b9800504ba00240b5400f801a046400d4001801a00540108091108620dc42092b50232001c03280a700160194000817501e6020c00f84b5001e054c631401f915a283c00f402197fa001e006800b0042015c00a8087004a0194003807d010201445c84025801a008400e88ed1146238c02b8015010e2fbc0128b910136008c1c98391012d0096006802100ae00540438bef0126261c042800b0006054c3a780190d7e073409c4023801a015c0348071015100860068057002a021c4568bf6803f000c90f81750a2e007c37a40098986015c02d800117d20024701401b80d201c403f40198016009a00ac18b000500360068013009d0036b1f800d161d003e00185b702f6163c2ca8517048605d41418203006e0372006c00d001e0004087817501e601f4001800d003a58fc47688a3011a0d2c48c8b68801f0034b1f80a516bd0036b1f8b6f00064d7c2e2963f03023c0a005c03d0007000c00785b10059000e00781cb0026002c02c8041001a005406e80b32c7e0064005803b005e00840308002802b002c02c800f0082072c009963f0032054c01d802f0042010c0308048801f006400580250052001c00780ab02a6010a007c137005201cc0098025003200840078063063d003e080800f0036005401480730016008c19c869d046500a600c802a804b00640158025005100b602e8135213a019c0e0402582fe0064005817501e601f40124029807600660098029026a01748688019020100a600c8029005a040485d807b1e7900b60058059018100a601980190052000400a802d00160164456804d00f2028448680bf029a00fc0a99068805b00cc0058059003201cc86d88e7121e05a436888e30052145c050801f0062040c025402980aa002a013c153104d006600c8039001601640208095044a072c08b90ac801b002c02c8035005a036c141400b80ea02b4005806500a600d406c80db002a040479e8fd12176009c03d881d21a221940ce827b0f12417c9a190d4801702b404c8029001a002a04cc15b001500a60328029031a03fc0058023010a154406780a3013206140c940298512019434781a70016021401440ad80ea02ae09a805d02024342029c05700b6014a032c10f0001001e0328006802f005c00340a9886e001a043c341000d003e003800f010d029e40080068007217c00140a580061e0400340a1874e) (ReplayFast.packedGroup 3 0x260004001800d039605d403a80f326be0014045809110824ad40418003000250b470f4005801a000c000807502ea03cc002806f011250b45fb4005800600049af8c068003000400a8013000e2ff4007800918c50006001800b002a00440098007000205f409f819b00be02741f381b903120564002827b002e00cc6724017a3621e548e34015801a000c00e854f11ca20dc00a8017008e023a00ac003001a015c0088013000200540cd80f3013e14240548033172d0056003800103fe008c611800986fe0022008c00d000e00041a5806b00e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31852 : (runProg 6 (evenMask 217) (s31852,get4 s31852 0) p31852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  intro h8 h16 h63 h64 h70 h78 h80 h87 h90 h94 h102 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,Z7163,(R u1 Z3 1)⟩,⟨Z1008,(R Z4640 u102 102),(R Z7735 u94 94),Z1008⟩,⟨Z1658,Z5308,Z1658,Z1658⟩,⟨(R u113 Z2520 113),Z5843,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z184,Z3561,(R (R Z7349 u16 16) u80 80),Z184⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z4841 u8 8) u102 102),Z7843,(R (R Z1142 u70 70) u94 94)⟩,⟨Z1890,(R (R Z5472 u63 63) u127 127),Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z6716 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3811,Z7429,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1342 90),(R Z4967 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,(R Z5664 u102 102),Z2175,Z2175⟩,⟨(R Z2864 u64 64),Z6865,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z724,Z4240,Z7589,Z724⟩,⟨(R u90 Z1455 90),Z5198,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2313 109),(R (R Z5752 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),(R Z6996 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R (R Z7295 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1033,Z4700,(R Z7765 u64 64),Z1033⟩,⟨Z1748,Z5361,Z1748,Z1748⟩,⟨(R u113 Z2553 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u65 Z237 65)⟩,⟨Z1161,(R Z4871 u8 8),Z1161,Z1161⟩,⟨Z1966,Z5503,Z1966,Z1966⟩,⟨Z2742,(R (R Z6771 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z531 43),Z3859,Z7465,(R u43 Z531 43)⟩,⟨Z1382,Z5000,Z1382,Z1382⟩,⟨(R u43 Z2222 43),(R Z5684 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2882,(R Z6897 u70 70),Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4364,Z7619,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,(R Z5232 u87 87),Z1503,Z1503⟩,⟨(R u45 Z2330 45),Z5776,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3103,(R Z7016 u70 70),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,(R (R Z7315 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1088,(R Z4740 u8 8),(R (R Z7786 u64 64) u94 94),Z1088⟩,⟨Z1837,(R (R Z5381 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6086 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3682,(R (R Z7385 u16 16) u80 80),Z331⟩,⟨(R Z1224 u8 8),(R (R (R Z4893 u8 8) u63 63) u127 127),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2048,(R Z5546 u87 87),Z2048,Z2048⟩,⟨Z2775,(R Z6792 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R Z587 u16 16),Z3962,(R Z7488 u64 64),(R Z587 u16 16)⟩,⟨Z1408,(R (R Z5020 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2242,Z5705,Z2242,Z2242⟩,⟨Z2952,(R Z6933 u70 70),Z2952,Z2952⟩⟩,⟨⟨Z936,Z4494,(R Z7655 u94 94),Z936⟩,⟨Z1572,Z5265,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5795 u63 63) u102 102) u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7053 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R (R Z7332 u16 16) u80 80),Z139⟩,⟨Z1105,(R Z4790 u8 8),(R Z7816 u64 64),Z1105⟩,⟨Z1869,Z5410,Z1869,Z1869⟩,⟨Z2663,Z6302,Z2663,Z2663⟩⟩,⟨⟨(R Z402 u70 70),Z3758,Z7405,(R Z402 u70 70)⟩,⟨(R Z1252 u87 87),Z4935,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2084,(R Z5577 u87 87),Z2084,Z2084⟩,⟨(R Z2836 u87 87),Z6826,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R Z7538 u64 64) u94 94),(R u45 Z634 45)⟩,⟨(R Z1435 u26 26),Z5042,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2274 107),(R Z5730 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2992 90),(R (R Z6958 u64 64) u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z992,Z4580,Z7679,Z992⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5288 u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2503 49),(R Z5819 u102 102),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3305,Z7114,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R Z7171 u64 64),(R u1 Z18 1)⟩,⟨Z1018,Z4656,(R (R Z7740 u64 64) u94 94),Z1018⟩,⟨(R Z1673 u94 94),(R (R Z5312 u63 63) u127 127),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2524 49),Z5847,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z188,Z3585,(R (R Z7355 u16 16) u80 80),Z188⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z7848 u64 64),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u109 Z1931 109),Z5478,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z6725 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3823,(R Z7443 u64 64),(R u78 Z498 78)⟩,⟨(R u90 Z1349 90),(R Z4975 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2179,Z5669,Z2179,Z2179⟩,⟨Z2868,Z6874,Z2868,Z2868⟩⟩,⟨⟨Z750,(R (R Z4252 u63 63) u127 127),(R Z7599 u94 94),Z750⟩,⟨Z1464,Z5203,Z1464,Z1464⟩,⟨(R u109 Z2317 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),(R (R Z7001 u70 70) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R (R Z7300 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z4705 u63 63) u127 127),(R Z7772 u94 94),Z1038⟩,⟨Z1756,(R Z5365 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3635,(R (R Z7372 u16 16) u80 80),(R (R Z268 u8 8) u14 14)⟩,⟨Z1167,(R (R (R Z4875 u8 8) u63 63) u127 127),Z1167,Z1167⟩,⟨Z2012,(R Z5521 u87 87),Z2012,Z2012⟩,⟨Z2750,(R (R Z6775 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z548 107),Z3863,Z7470,(R u107 Z548 107)⟩,⟨Z1387,(R Z5004 u102 102),Z1387,Z1387⟩,⟨(R u107 Z2226 107),Z5688,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,(R (R (R Z6919 u16 16) u70 70) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R Z904 u26 26),(R Z4379 u87 87),(R Z7629 u64 64),(R Z904 u26 26)⟩,⟨(R Z1513 u94 94),Z5248,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2335 45),Z5781,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3115 45),(R Z7022 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R (R Z7320 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1093,(R Z4745 u8 8),(R (R Z7790 u64 64) u94 94),Z1093⟩,⟨Z1847,(R Z5390 u102 102),Z1847,Z1847⟩,⟨Z2636,(R (R Z6236 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨Z344,Z3708,(R (R Z7389 u16 16) u80 80),Z344⟩,⟨Z1239,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1239,Z1239⟩,⟨Z2052,(R Z5555 u87 87),Z2052,Z2052⟩,⟨(R Z2783 u102 102),Z6798,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z591 u16 16),(R Z3992 u8 8),Z7507,(R Z591 u16 16)⟩,⟨Z1412,Z5026,Z1412,Z1412⟩,⟨(R u43 Z2246 43),(R Z5709 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2971 u26 26),(R Z6938 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z962,Z4520,Z7663,Z962⟩,⟨Z1577,(R Z5269 u102 102),Z1577,Z1577⟩,⟨(R Z2457 u16 16),Z5802,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3195,(R (R Z7060 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z165,Z3521,(R (R Z7336 u16 16) u80 80),Z165⟩,⟨Z1109,(R Z4796 u8 8),(R Z7826 u64 64),Z1109⟩,⟨Z1876,(R (R Z5414 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2669,Z6326,Z2669,Z2669⟩⟩,⟨⟨Z406,Z3762,Z7411,Z406⟩,⟨(R Z1278 u26 26),Z4941,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2094,(R (R (R Z5583 u63 63) u87 87) u127 127),Z2094,Z2094⟩,⟨Z2840,(R Z6847 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4100,Z7552,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1443 90),(R (R Z5046 u63 63) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2278 107),Z5738,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3009 43),(R Z6963 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z996,Z4596,(R Z7684 u64 64),Z996⟩,⟨(R (R Z1624 u87 87) u127 127),Z5293,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2508 113),(R Z5824 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3309,(R Z7136 u64 64),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R (R Z7184 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1023,Z4675,Z7745,Z1023⟩,⟨Z1678,(R Z5330 u87 87),Z1678,Z1678⟩,⟨(R u49 Z2529 49),Z5854,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z193,Z3601,(R (R Z7360 u16 16) u80 80),Z193⟩,⟨Z1152,(R Z4857 u8 8),Z1152,Z1152⟩,⟨Z1949,(R (R (R Z5487 u63 63) u102 102) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2718 113),(R Z6739 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3830,(R Z7452 u64 64),(R u78 Z503 78)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4991,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2204,Z5675,Z2204,Z2204⟩,⟨Z2874,Z6879,Z2874,Z2874⟩⟩,⟨⟨(R Z773 u80 80),Z4300,Z7605,(R Z773 u80 80)⟩,⟨Z1469,(R (R Z5207 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u109 Z2322 109),(R Z5764 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,(R (R Z7005 u70 70) u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R (R Z7304 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1042,Z4716,(R Z7777 u94 94),Z1042⟩,⟨(R Z1782 u102 102),Z5371,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2578 49),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3653,(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z273 u8 8) u14 14)⟩,⟨Z1206,(R (R Z4880 u8 8) u102 102),Z1206,Z1206⟩,⟨Z2021,(R Z5530 u87 87),Z2021,Z2021⟩,⟨Z2757,Z6779,Z2757,Z2757⟩⟩,⟨⟨(R u107 Z557 107),Z3873,Z7476,(R u107 Z557 107)⟩,⟨Z1394,Z5009,Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z5696,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2892,(R (R (R Z6924 u16 16) u70 70) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z908 u26 26),(R Z4416 u87 87),Z7644,(R Z908 u26 26)⟩,⟨(R Z1517 u94 94),Z5253,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5785 u63 63) u127 127),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3150 109),(R Z7027 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R (R Z7324 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1097,(R (R (R Z4750 u8 8) u63 63) u127 127),(R (R Z7796 u64 64) u94 94),Z1097⟩,⟨Z1856,(R Z5394 u102 102),Z1856,Z1856⟩,⟨Z2647,(R (R (R Z6257 u16 16) u80 80) u94 94),Z2647,Z2647⟩⟩,⟨⟨(R Z351 u87 87),Z3715,(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z351 u87 87)⟩,⟨Z1243,(R (R (R Z4902 u8 8) u63 63) u127 127),Z1243,Z1243⟩,⟨Z2060,(R (R Z5564 u87 87) u102 102),Z2060,Z2060⟩,⟨Z2787,Z6810,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4020 u8 8) u102 102),Z7526,(R Z613 u80 80)⟩,⟨Z1420,(R Z5032 u102 102),Z1420,Z1420⟩,⟨(R u43 Z2250 43),(R (R Z5716 u63 63) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2983,(R Z6943 u70 70),Z2983,Z2983⟩⟩,⟨⟨(R Z983 u87 87),Z4545,Z7669,(R Z983 u87 87)⟩,⟨Z1584,Z5274,Z1584,Z1584⟩,⟨Z2478,(R (R Z5810 u63 63) u127 127),Z2478,Z2478⟩,⟨(R Z3207 u94 94),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨Z175,Z3545,(R (R Z7340 u16 16) u80 80),Z175⟩,⟨Z1113,(R Z4806 u8 8),Z7833,Z1113⟩,⟨Z1881,(R Z5420 u87 87),Z1881,Z1881⟩,⟨Z2674,Z6538,Z2674,Z2674⟩⟩,⟨⟨Z455,Z3771,Z7417,Z455⟩,⟨(R u90 Z1284 90),Z4948,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2099 u102 102),Z5653,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2846,(R Z6851 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z663 109),Z4112,(R Z7563 u64 64),(R u109 Z663 109)⟩,⟨Z1447,Z5051,Z1447,Z1447⟩,⟨(R u45 Z2299 45),Z5744,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),(R Z6972 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1000,Z4616,(R Z7701 u94 94),Z1000⟩,⟨Z1630,Z5298,Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R Z5830 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3313 u127 127),(R Z7141 u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R Z7286 u64 64),(R u65 Z27 65)⟩,⟨Z1028,Z4688,(R Z7758 u64 64),Z1028⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5339 u63 63) u87 87) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z5858,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u1 Z206 1)⟩,⟨Z1156,(R (R (R Z4867 u8 8) u63 63) u127 127),Z1156,Z1156⟩,⟨Z1956,(R (R Z5498 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3848,(R Z7457 u94 94),(R u43 Z519 43)⟩,⟨Z1362,Z4995,Z1362,Z1362⟩,⟨(R u43 Z2212 43),(R (R Z5679 u63 63) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4316 u87 87),(R Z7611 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1473,(R Z5224 u87 87),Z1473,Z1473⟩,⟨(R u109 Z2326 109),Z5771,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3099,(R Z7011 u70 70),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R (R Z7310 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1065,(R (R Z4728 u63 63) u127 127),(R Z7782 u94 94),Z1065⟩,⟨(R u107 Z1818 107),Z5375,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z6054 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3671,(R (R Z7381 u16 16) u80 80),(R Z321 u8 8)⟩,⟨Z1214,(R Z4885 u8 8),Z1214,Z1214⟩,⟨Z2043,(R Z5537 u87 87),Z2043,Z2043⟩,⟨Z2764,Z6785,Z2764,Z2764⟩⟩,⟨⟨Z573,Z3877,Z7483,Z573⟩,⟨Z1400,Z5015,Z1400,Z1400⟩,⟨(R u107 Z2238 107),Z5700,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 Z924 90),Z4474,(R Z7651 u64 64),(R u90 Z924 90)⟩,⟨Z1534,Z5258,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5789 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3176,(R (R Z7033 u64 64) u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R (R Z7328 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1101,(R Z4779 u8 8),Z7803,Z1101⟩,⟨Z1862,(R (R Z5402 u63 63) u127 127),Z1862,Z1862⟩,⟨Z2652,(R (R Z6272 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z389,Z3733,Z7399,Z389⟩,⟨Z1247,(R Z4929 u102 102),Z1247,Z1247⟩,⟨Z2080,(R Z5572 u87 87),Z2080,Z2080⟩,⟨Z2810,(R Z6820 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R Z617 u80 80),(R Z4044 u8 8),(R Z7532 u94 94),(R Z617 u80 80)⟩,⟨Z1430,Z5036,Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R (R Z5724 u63 63) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2988 90),(R Z6951 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4560 u102 102),Z7675,(R Z988 u87 87)⟩,⟨Z1601,Z5281,Z1601,Z1601⟩,⟨(R Z2485 u80 80),Z5814,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3301,Z7079,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z179,Z3555,(R (R (R Z7344 u16 16) u80 80) u94 94),Z179⟩,⟨Z1122,(R (R Z4821 u8 8) u87 87),Z7838,Z1122⟩,⟨Z1886,Z5449,Z1886,Z1886⟩,⟨Z2678,(R Z6626 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3795,(R Z7425 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1306,(R Z4958 u102 102),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5660,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,Z6858,Z2853,Z2853⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4206,Z7574,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u90 Z1451 90),(R (R Z5055 u63 63) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2309 45),Z5748,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u127 127),(R Z6978 u70 70),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1004,(R Z4626 u102 102),(R Z7722 u64 64),Z1004⟩,⟨(R (R Z1649 u16 16) u64 64),Z5304,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z5834 u63 63) u102 102) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R Z7166 u64 64),(R u1 Z4 1)⟩,⟨Z1009,(R Z4644 u102 102),(R Z7736 u94 94),Z1009⟩,⟨Z1660,(R (R Z5309 u63 63) u127 127),Z1660,Z1660⟩,⟨(R u113 Z2521 113),Z5844,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,Z3572,(R (R (R Z7352 u16 16) u64 64) u80 80),Z185⟩,⟨(R Z1143 u94 94),(R Z4844 u8 8),Z7844,(R Z1143 u94 94)⟩,⟨(R u45 Z1892 45),Z5475,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2687 49),(R (R Z6722 u70 70) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3813,Z7430,(R u78 Z492 78)⟩,⟨(R u90 Z1343 90),(R Z4969 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2176,Z5665,Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R Z6868 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4246,Z7593,(R Z747 u16 16)⟩,⟨Z1457,Z5199,Z1457,Z1457⟩,⟨(R u109 Z2314 109),(R Z5753 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R Z6997 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R (R Z7297 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1034,Z4701,(R Z7767 u64 64),Z1034⟩,⟨Z1749,(R (R Z5362 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R (R Z5865 u63 63) u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u65 Z239 65)⟩,⟨Z1162,(R Z4872 u8 8),Z1162,Z1162⟩,⟨Z1967,(R (R Z5505 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2745,(R (R Z6772 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R u107 Z542 107),Z3860,(R Z7467 u64 64),(R u107 Z542 107)⟩,⟨Z1383,(R (R Z5001 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R Z5685 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2883,(R (R Z6900 u64 64) u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4366 u63 63) u127 127),(R Z7622 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1506,(R Z5233 u87 87),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3104,(R Z7018 u70 70),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z88,Z3463,(R (R Z7316 u16 16) u80 80),Z88⟩,⟨(R Z1089 u87 87),(R Z4742 u8 8),(R Z7787 u94 94),(R Z1089 u87 87)⟩,⟨Z1840,(R Z5382 u102 102),Z1840,Z1840⟩,⟨Z2626,(R Z6088 u70 70),Z2626,Z2626⟩⟩,⟨⟨Z333,Z3684,(R (R Z7386 u16 16) u80 80),Z333⟩,⟨(R Z1225 u8 8),(R Z4894 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2049,(R Z5548 u87 87),Z2049,Z2049⟩,⟨Z2778,Z6794,Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),(R Z3976 u8 8),(R Z7500 u64 64),(R Z588 u16 16)⟩,⟨Z1409,Z5023,Z1409,Z1409⟩,⟨(R u43 Z2243 43),(R (R Z5706 u63 63) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R Z6934 u70 70),Z2958,Z2958⟩⟩,⟨⟨Z941,Z4506,(R Z7656 u94 94),Z941⟩,⟨Z1573,Z5266,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5797,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3184 u64 64),(R (R Z7054 u16 16) u80 80),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3512,(R (R Z7333 u16 16) u80 80),Z141⟩,⟨Z1106,(R (R Z4791 u8 8) u102 102),Z7819,Z1106⟩,⟨Z1870,(R (R Z5411 u63 63) u127 127),Z1870,Z1870⟩,⟨Z2664,Z6304,Z2664,Z2664⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3759,Z7406,(R (R Z403 u70 70) u80 80)⟩,⟨Z1254,(R (R Z4936 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2085,(R Z5579 u87 87),Z2085,Z2085⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6828 u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4068 u87 87),Z7541,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1440 90),Z5043,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2275 107),(R (R (R Z5731 u63 63) u102 102) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2993,(R Z6959 u70 70),Z2993,Z2993⟩⟩,⟨⟨Z993,Z4584,(R Z7681 u64 64),Z993⟩,⟨(R Z1621 u127 127),(R Z5289 u102 102),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2505 49),(R Z5821 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3306,(R Z7117 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z7172 u64 64),(R u65 Z19 65)⟩,⟨Z1019,(R (R Z4672 u63 63) u127 127),Z7742,Z1019⟩,⟨(R (R Z1674 u80 80) u94 94),Z5324,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2525 49),(R (R Z5849 u63 63) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3589,(R (R Z7356 u16 16) u80 80),Z189⟩,⟨Z1149,(R (R Z4851 u8 8) u102 102),(R Z7850 u64 64),Z1149⟩,⟨(R Z1939 u102 102),Z5479,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2712 113),(R Z6727 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3825,(R Z7444 u94 94),(R u90 Z499 90)⟩,⟨(R u90 Z1353 90),(R Z4976 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,Z5670,Z2201,Z2201⟩,⟨Z2869,Z6875,Z2869,Z2869⟩⟩,⟨⟨Z764,(R Z4260 u87 87),(R Z7601 u94 94),Z764⟩,⟨Z1466,Z5204,Z1466,Z1466⟩,⟨(R u109 Z2319 109),(R Z5761 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3083,(R (R Z7002 u70 70) u94 94),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3390,(R (R Z7301 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1039,(R (R Z4707 u63 63) u127 127),(R Z7773 u94 94),Z1039⟩,⟨(R Z1778 u102 102),Z5367,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2558 113),Z5869,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3637,(R (R Z7373 u16 16) u80 80),(R (R Z269 u8 8) u14 14)⟩,⟨Z1201,(R (R Z4876 u8 8) u102 102),Z1201,Z1201⟩,⟨Z2017,(R Z5522 u87 87),Z2017,Z2017⟩,⟨Z2751,(R (R Z6776 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z551 107),Z3864,Z7471,(R u107 Z551 107)⟩,⟨Z1388,Z5006,Z1388,Z1388⟩,⟨(R u107 Z2227 107),Z5691,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2887,(R (R (R Z6920 u16 16) u70 70) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z905 u26 26),(R Z4400 u87 87),(R Z7632 u64 64),(R Z905 u26 26)⟩,⟨(R Z1514 u94 94),Z5249,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2337 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3137 109),(R Z7023 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R (R Z7321 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z1094 u87 87),(R Z4746 u8 8),(R Z7792 u94 94),(R Z1094 u87 87)⟩,⟨Z1849,(R Z5391 u102 102),Z1849,Z1849⟩,⟨Z2642,(R (R Z6246 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R Z347 u87 87),Z3710,(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z347 u87 87)⟩,⟨Z1240,(R Z4898 u8 8),Z1240,Z1240⟩,⟨Z2054,(R Z5557 u87 87),Z2054,Z2054⟩,⟨(R Z2784 u102 102),Z6801,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z593,(R (R Z3996 u8 8) u87 87),(R Z7511 u64 64),Z593⟩,⟨Z1413,(R (R Z5028 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z5711,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,(R Z6940 u70 70),Z2973,Z2973⟩⟩,⟨⟨Z970,(R Z4524 u102 102),(R Z7666 u64 64),Z970⟩,⟨Z1578,Z5270,Z1578,Z1578⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5806 u63 63) u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3198,(R (R Z7062 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z172,Z3524,(R (R Z7337 u16 16) u80 80),Z172⟩,⟨Z1110,(R Z4797 u8 8),Z7828,Z1110⟩,⟨Z1878,Z5415,Z1878,Z1878⟩,⟨Z2671,Z6454,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z7413,(R u1 Z414 1)⟩,⟨(R Z1279 u26 26),Z4942,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2095,(R Z5584 u87 87),Z2095,Z2095⟩,⟨Z2841,(R Z6848 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),Z4101,(R Z7556 u64 64),(R u109 Z657 109)⟩,⟨Z1444,Z5048,Z1444,Z1444⟩,⟨Z2294,Z5739,Z2294,Z2294⟩,⟨(R u43 Z3015 43),(R Z6965 u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z997,Z4604,(R Z7686 u64 64),Z997⟩,⟨Z1625,Z5294,Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R (R (R Z5827 u63 63) u102 102) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3310,(R Z7137 u94 94),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R Z7226 u64 64),(R u65 Z23 65)⟩,⟨Z1024,Z4676,(R Z7747 u64 64),Z1024⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5332 u87 87) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z5855,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3602,(R (R (R Z7361 u16 16) u64 64) u80 80),Z194⟩,⟨Z1153,(R (R (R Z4858 u8 8) u63 63) u127 127),Z1153,Z1153⟩,⟨Z1950,(R (R Z5493 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R Z6747 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3831,(R Z7453 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4992,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,Z5676,Z2205,Z2205⟩,⟨Z2875,(R Z6880 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z774 u80 80),Z4302,Z7607,(R Z774 u80 80)⟩,⟨Z1470,(R Z5208 u87 87),Z1470,Z1470⟩,⟨(R u109 Z2323 109),(R Z5765 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3095,(R (R Z7006 u70 70) u94 94),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z4719 u63 63) u127 127),(R Z7779 u94 94),Z1044⟩,⟨(R u43 Z1789 43),(R (R Z5372 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z6042 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3654,(R (R Z7377 u16 16) u80 80),Z300⟩,⟨Z1208,(R (R Z4881 u8 8) u102 102),Z1208,Z1208⟩,⟨Z2025,(R (R (R Z5531 u63 63) u87 87) u127 127),Z2025,Z2025⟩,⟨Z2758,Z6781,Z2758,Z2758⟩⟩,⟨⟨(R u107 Z558 107),Z3874,(R Z7478 u64 64),(R u107 Z558 107)⟩,⟨Z1395,Z5010,Z1395,Z1395⟩,⟨(R u107 Z2232 107),(R (R Z5697 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 Z920 90),(R (R (R Z4418 u63 63) u87 87) u127 127),Z7646,(R u90 Z920 90)⟩,⟨Z1521,Z5255,Z1521,Z1521⟩,⟨(R u109 Z2361 109),Z5786,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3151 109),(R (R Z7030 u64 64) u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R (R Z7325 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1098,(R Z4768 u8 8),Z7797,Z1098⟩,⟨Z1858,(R Z5395 u102 102),Z1858,Z1858⟩,⟨Z2648,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z352 u87 87),Z3716,(R (R Z7395 u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1244,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1244,Z1244⟩,⟨Z2061,(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),Z2061,Z2061⟩,⟨Z2794,Z6812,Z2794,Z2794⟩⟩,⟨⟨(R Z614 u80 80),(R Z4032 u8 8),Z7528,(R Z614 u80 80)⟩,⟨Z1421,(R Z5033 u102 102),Z1421,Z1421⟩,⟨(R u43 Z2251 43),Z5719,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2984,(R (R Z6945 u64 64) u70 70),Z2984,Z2984⟩⟩,⟨⟨(R Z984 u87 87),Z4547,(R Z7672 u64 64),(R Z984 u87 87)⟩,⟨Z1586,Z5275,Z1586,Z1586⟩,⟨Z2482,Z5811,Z2482,Z2482⟩,⟨(R Z3208 u94 94),Z7070,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z176,Z3546,(R (R Z7341 u16 16) u80 80),Z176⟩,⟨Z1114,(R Z4811 u8 8),Z7834,Z1114⟩,⟨Z1882,(R Z5426 u87 87),Z1882,Z1882⟩,⟨Z2675,Z6540,Z2675,Z2675⟩⟩,⟨⟨Z459,Z3773,Z7419,Z459⟩,⟨(R u90 Z1286 90),Z4949,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2101 u102 102),(R Z5655 u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2847,(R Z6853 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u109 Z664 109),Z4116,(R Z7565 u64 64),(R u109 Z664 109)⟩,⟨Z1448,Z5052,Z1448,Z1448⟩,⟨(R u45 Z2300 45),Z5745,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),(R (R Z6973 u70 70) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1001,(R (R Z4618 u63 63) u127 127),(R (R Z7704 u64 64) u94 94),Z1001⟩,⟨Z1636,Z5299,Z1636,Z1636⟩,⟨(R u113 Z2513 113),(R (R (R Z5831 u63 63) u102 102) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3314 u127 127),(R Z7142 u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,(R Z7289 u64 64),(R u65 Z28 65)⟩,⟨Z1029,(R (R Z4690 u63 63) u127 127),Z7759,Z1029⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5353,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z5859 u63 63) u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3615,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u1 Z207 1)⟩,⟨Z1158,(R (R Z4868 u8 8) u102 102),Z1158,Z1158⟩,⟨Z1959,Z5499,Z1959,Z1959⟩,⟨Z2731,(R (R Z6767 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z522 43),Z3849,(R (R Z7460 u64 64) u94 94),(R u43 Z522 43)⟩,⟨Z1365,Z4996,Z1365,Z1365⟩,⟨(R u43 Z2213 43),(R Z5680 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R Z6886 u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4340 u102 102),Z7612,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1477,(R Z5225 u87 87),Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R (R Z5773 u63 63) u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3100,(R Z7012 u70 70),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R (R (R Z7311 u16 16) u80 80) u94 94),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z4730 u63 63) u127 127),(R Z7783 u94 94),Z1076⟩,⟨(R u107 Z1819 107),Z5376,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z6056 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3672,(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z323 u8 8)⟩,⟨Z1216,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1216,Z1216⟩,⟨Z2044,(R Z5540 u87 87),Z2044,Z2044⟩,⟨Z2769,Z6788,Z2769,Z2769⟩⟩,⟨⟨Z579,Z3878,Z7484,Z579⟩,⟨Z1403,Z5016,Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R (R Z5701 u63 63) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R (R (R Z6930 u16 16) u70 70) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z926 90),Z4478,(R Z7652 u94 94),(R u90 Z926 90)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5260 u102 102),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5791 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3179 u64 64),(R (R Z7035 u64 64) u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R (R Z7329 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1102,(R Z4781 u8 8),Z7809,Z1102⟩,⟨Z1863,(R (R Z5407 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2659,(R (R Z6280 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z398,Z3735,Z7401,Z398⟩,⟨(R Z1248 u87 87),Z4931,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2081,(R Z5573 u87 87),Z2081,Z2081⟩,⟨(R Z2811 u63 63),Z6822,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z618,(R (R (R Z4045 u8 8) u63 63) u127 127),(R Z7533 u94 94),Z618⟩,⟨Z1431,Z5038,Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R Z5726 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2989,(R Z6952 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z989,Z4566,Z7676,Z989⟩,⟨Z1604,Z5282,Z1604,Z1604⟩,⟨(R Z2486 u80 80),(R (R Z5815 u63 63) u127 127),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3302,(R Z7086 u94 94),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z180,Z3557,(R (R Z7345 u16 16) u80 80),Z180⟩,⟨Z1125,(R (R Z4824 u8 8) u87 87),(R Z7839 u64 64),Z1125⟩,⟨Z1887,(R (R Z5453 u63 63) u127 127),Z1887,Z1887⟩,⟨Z2679,(R Z6628 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3799,Z7426,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),Z4960,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5661,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,Z6860,Z2856,Z2856⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4208,(R Z7577 u64 64),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1452 90),(R (R Z5056 u63 63) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2310 45),(R (R Z5749 u63 63) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,(R Z6979 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z1005,(R Z4628 u102 102),(R Z7726 u64 64),Z1005⟩,⟨(R (R Z1650 u16 16) u64 64),Z5305,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z5836 u63 63) u102 102) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z7151 u64 64),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z7167,(R u1 Z8 1)⟩,⟨Z1014,(R (R (R Z4646 u63 63) u102 102) u127 127),(R Z7737 u94 94),Z1014⟩,⟨Z1669,Z5310,Z1669,Z1669⟩,⟨Z2522,Z5845,Z2522,Z2522⟩⟩,⟨⟨Z186,Z3575,(R (R (R Z7353 u16 16) u80 80) u94 94),Z186⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4846 u8 8),(R Z7845 u64 64),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u45 Z1898 45),Z5476,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),(R Z6723 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3818,Z7431,(R u78 Z496 78)⟩,⟨(R u90 Z1347 90),(R (R Z4971 u87 87) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2177,Z5666,Z2177,Z2177⟩,⟨(R Z2866 u64 64),Z6869,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4248,(R Z7596 u64 64),(R Z748 u16 16)⟩,⟨Z1458,Z5201,Z1458,Z1458⟩,⟨(R u109 Z2315 109),Z5757,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3076,(R Z6999 u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,(R (R (R Z7298 u16 16) u80 80) u94 94),(R u1 Z37 1)⟩,⟨Z1036,Z4703,(R Z7769 u94 94),Z1036⟩,⟨Z1754,Z5363,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z5866,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3620,(R (R Z7370 u16 16) u80 80),(R Z244 u70 70)⟩,⟨Z1163,(R Z4873 u8 8),Z1163,Z1163⟩,⟨Z1969,(R (R Z5507 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2748,(R (R Z6773 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u107 Z545 107),Z3861,Z7468,(R u107 Z545 107)⟩,⟨Z1384,Z5002,Z1384,Z1384⟩,⟨(R u43 Z2224 43),(R (R (R Z5686 u63 63) u102 102) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2884,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4368 u63 63) u127 127),Z7623,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1507,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1507,Z1507⟩,⟨(R u45 Z2332 45),Z5779,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z7020 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,(R (R Z7317 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z1090 u87 87),(R (R Z4743 u8 8) u102 102),(R Z7788 u94 94),(R Z1090 u87 87)⟩,⟨Z1841,Z5388,Z1841,Z1841⟩,⟨Z2628,(R (R Z6098 u64 64) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z335,Z3686,(R (R (R Z7387 u16 16) u64 64) u80 80),Z335⟩,⟨(R Z1227 u8 8),(R Z4895 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2050,(R Z5549 u87 87),Z2050,Z2050⟩,⟨(R Z2781 u102 102),Z6796,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z589,(R Z3982 u8 8),Z7502,Z589⟩,⟨Z1410,Z5024,Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R (R Z5707 u63 63) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2963,(R Z6936 u70 70),Z2963,Z2963⟩⟩,⟨⟨Z959,Z4508,(R (R Z7659 u64 64) u94 94),Z959⟩,⟨Z1574,(R (R Z5267 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2435,Z5798,Z2435,Z2435⟩,⟨Z3186,(R (R Z7056 u16 16) u80 80),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z161,Z3517,(R (R (R Z7334 u16 16) u80 80) u94 94),Z161⟩,⟨Z1107,(R Z4792 u8 8),(R Z7822 u64 64),Z1107⟩,⟨Z1874,Z5412,Z1874,Z1874⟩,⟨Z2665,(R Z6314 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R Z404 u80 80),Z3760,Z7407,(R Z404 u80 80)⟩,⟨(R Z1275 u26 26),(R Z4938 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2092,(R (R (R Z5580 u63 63) u87 87) u127 127),Z2092,Z2092⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6839 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4074,(R Z7545 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1441 90),Z5044,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2276 107),Z5736,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3002 43),(R Z6961 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z994,(R (R Z4588 u63 63) u127 127),Z7682,Z994⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (R Z5291 u63 63) u102 102) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2506 113),(R (R (R Z5822 u63 63) u102 102) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3307,(R Z7119 u94 94),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,(R (R (R Z7179 u16 16) u80 80) u94 94),(R u65 Z20 65)⟩,⟨Z1021,Z4673,Z7743,Z1021⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5326 u63 63) u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),(R (R Z5851 u63 63) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3596,(R (R Z7357 u16 16) u80 80),Z191⟩,⟨Z1150,(R Z4854 u8 8),(R Z7851 u64 64),Z1150⟩,⟨Z1944,(R (R Z5480 u63 63) u127 127),Z1944,Z1944⟩,⟨(R u113 Z2713 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3827,Z7448,(R u90 Z501 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4977 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2202,(R (R Z5671 u63 63) u127 127),Z2202,Z2202⟩,⟨Z2870,(R Z6877 u64 64),Z2870,Z2870⟩⟩,⟨⟨Z767,Z4265,(R Z7602 u94 94),Z767⟩,⟨Z1467,Z5205,Z1467,Z1467⟩,⟨(R u109 Z2320 109),(R Z5762 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3085,(R (R Z7003 u70 70) u94 94),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R (R Z7302 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1040,(R (R Z4708 u63 63) u127 127),(R (R Z7775 u64 64) u94 94),Z1040⟩,⟨(R Z1779 u102 102),Z5368,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2575,(R (R Z5870 u63 63) u127 127),Z2575,Z2575⟩⟩,⟨⟨(R Z270 u8 8),Z3639,(R (R Z7374 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1203,(R (R Z4878 u8 8) u102 102),Z1203,Z1203⟩,⟨Z2018,(R Z5526 u87 87),Z2018,Z2018⟩,⟨Z2754,(R (R Z6777 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z554 107),Z3866,Z7474,(R u107 Z554 107)⟩,⟨Z1391,Z5007,Z1391,Z1391⟩,⟨(R u107 Z2228 107),Z5693,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,(R (R (R Z6922 u16 16) u70 70) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z906,(R Z4408 u87 87),Z7637,Z906⟩,⟨(R Z1515 u94 94),(R Z5250 u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2356 109),Z5783,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3139 109),(R Z7025 u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R (R Z7322 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1095,(R Z4748 u8 8),(R (R Z7793 u64 64) u94 94),Z1095⟩,⟨Z1850,(R Z5392 u102 102),Z1850,Z1850⟩,⟨Z2645,(R (R Z6254 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R Z349 u87 87),Z3712,(R (R Z7392 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1241,(R Z4899 u8 8),Z1241,Z1241⟩,⟨Z2055,(R (R (R Z5558 u63 63) u87 87) u127 127),Z2055,Z2055⟩,⟨(R Z2785 u102 102),Z6802,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z605,(R Z4012 u8 8),(R Z7522 u94 94),Z605⟩,⟨Z1418,(R Z5030 u102 102),Z1418,Z1418⟩,⟨(R u43 Z2248 43),Z5712,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2976 90),(R Z6941 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z971,Z4532,Z7667,Z971⟩,⟨Z1580,Z5271,Z1580,Z1580⟩,⟨(R (R Z2459 u16 16) u64 64),Z5807,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3201,(R (R Z7064 u16 16) u80 80),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z173,Z3525,(R (R Z7338 u16 16) u80 80),Z173⟩,⟨Z1111,(R (R (R Z4798 u8 8) u63 63) u127 127),(R Z7829 u64 64),Z1111⟩,⟨Z1879,(R (R Z5416 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2672,(R Z6458 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z7414 u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1281 90),(R Z4944 u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2096 u102 102),(R (R (R Z5585 u63 63) u87 87) u127 127),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2843,(R Z6849 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z659 109),Z4103,Z7557,(R u109 Z659 109)⟩,⟨Z1445,Z5049,Z1445,Z1445⟩,⟨(R u45 Z2297 45),Z5741,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u43 Z3019 43),(R Z6967 u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z998,Z4608,(R Z7687 u64 64),Z998⟩,⟨Z1626,Z5296,Z1626,Z1626⟩,⟨(R u113 Z2510 113),(R Z5828 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3311 u127 127),(R Z7138 u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z7232,(R u65 Z24 65)⟩,⟨Z1026,Z4680,Z7749,Z1026⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5335 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z5856 u63 63) u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3603,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u1 Z195 1)⟩,⟨Z1154,(R (R Z4860 u8 8) u102 102),Z1154,Z1154⟩,⟨Z1953,Z5494,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z6763 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3843,(R Z7455 u94 94),(R u90 Z505 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4993,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2206,Z5677,Z2206,Z2206⟩,⟨Z2876,(R Z6882 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R Z775 u80 80),Z4304,Z7608,(R Z775 u80 80)⟩,⟨Z1471,(R (R Z5221 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u109 Z2324 109),(R Z5766 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3096,(R (R (R Z7008 u64 64) u70 70) u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R (R Z7307 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1063,(R (R Z4720 u63 63) u127 127),(R Z7780 u94 94),Z1063⟩,⟨(R u43 Z1801 43),Z5373,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R Z6044 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3656,(R (R Z7378 u16 16) u80 80),Z317⟩,⟨Z1210,(R (R (R (R Z4882 u8 8) u63 63) u102 102) u127 127),Z1210,Z1210⟩,⟨Z2032,(R Z5532 u87 87),Z2032,Z2032⟩,⟨Z2760,Z6783,Z2760,Z2760⟩⟩,⟨⟨Z559,Z3875,Z7479,Z559⟩,⟨Z1397,(R (R Z5011 u63 63) u127 127),Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z5698,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z921,(R (R (R Z4420 u63 63) u87 87) u127 127),Z7647,Z921⟩,⟨Z1523,Z5256,Z1523,Z1523⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5787 u63 63) u127 127),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3153 u127 127),(R Z7031 u70 70),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R (R Z7326 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1099,(R Z4772 u8 8),Z7798,Z1099⟩,⟨Z1859,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1859,Z1859⟩,⟨Z2650,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2650,Z2650⟩⟩,⟨⟨Z385,Z3719,(R (R (R Z7396 u16 16) u64 64) u80 80),Z385⟩,⟨Z1245,Z4925,Z1245,Z1245⟩,⟨Z2063,(R Z5570 u87 87),Z2063,Z2063⟩,⟨Z2797,(R Z6817 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z615,(R Z4036 u8 8),(R Z7530 u64 64),Z615⟩,⟨Z1422,(R Z5034 u102 102),Z1422,Z1422⟩,⟨(R u43 Z2252 43),Z5721,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2985 90),(R Z6947 u70 70),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4552 u63 63) u127 127),Z7673,(R Z985 u87 87)⟩,⟨Z1589,(R (R Z5276 u63 63) u127 127),Z1589,Z1589⟩,⟨(R Z2483 u80 80),Z5812,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3209 u94 94),(R Z7073 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z177,Z3547,(R (R (R Z7342 u16 16) u64 64) u80 80),Z177⟩,⟨Z1115,(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z7836 u64 64),Z1115⟩,⟨Z1884,(R (R (R Z5430 u63 63) u87 87) u127 127),Z1884,Z1884⟩,⟨Z2676,Z6549,Z2676,Z2676⟩⟩,⟨⟨Z463,Z3774,(R Z7422 u64 64),Z463⟩,⟨(R u90 Z1287 90),Z4950,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5657,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,(R (R Z6855 u64 64) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R Z4120 u63 63) u127 127),(R Z7569 u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1449,(R (R Z5053 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u45 Z2301 45),(R (R Z5746 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),(R Z6976 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1002,(R (R Z4620 u63 63) u127 127),Z7708,Z1002⟩,⟨(R Z1647 u64 64),Z5301,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2514 113),(R Z5832 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3315 u127 127),(R Z7143 u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,(R (R Z7293 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z4692 u63 63) u127 127),(R Z7762 u64 64),Z1031⟩,⟨Z1731,Z5357,Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z5860,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u65 Z232 65)⟩,⟨Z1159,(R Z4869 u8 8),Z1159,Z1159⟩,⟨Z1962,Z5501,Z1962,Z1962⟩,⟨Z2734,(R (R Z6769 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z525 43),Z3854,Z7463,(R u43 Z525 43)⟩,⟨Z1371,Z4997,Z1371,Z1371⟩,⟨(R u43 Z2214 43),(R Z5681 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,(R Z6889 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4356,(R Z7617 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1489,(R (R Z5227 u87 87) u102 102),Z1489,Z1489⟩,⟨(R u109 Z2328 109),Z5774,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3101,(R Z7013 u70 70),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R (R Z7312 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z4732 u63 63) u127 127),(R Z7784 u94 94),Z1077⟩,⟨(R u107 Z1828 107),Z5377,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R Z6066 u70 70) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3675,(R (R Z7383 u16 16) u80 80),Z328⟩,⟨Z1219,(R Z4889 u8 8),Z1219,Z1219⟩,⟨Z2046,(R (R (R Z5541 u63 63) u87 87) u127 127),Z2046,Z2046⟩,⟨Z2771,Z6789,Z2771,Z2771⟩⟩,⟨⟨Z585,Z3879,(R Z7485 u64 64),Z585⟩,⟨Z1404,Z5018,Z1404,Z1404⟩,⟨(R u107 Z2240 107),Z5703,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z927 90),Z4490,(R Z7653 u94 94),(R u90 Z927 90)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5262,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5792 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3180 u64 64),(R (R Z7036 u64 64) u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,(R (R Z7330 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1103,(R Z4782 u8 8),(R Z7811 u64 64),Z1103⟩,⟨Z1864,Z5408,Z1864,Z1864⟩,⟨Z2660,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3737,(R Z7402 u94 94),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1249 u87 87),Z4932,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2082,(R Z5575 u87 87),Z2082,Z2082⟩,⟨(R Z2834 u127 127),Z6823,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7534 u94 94),(R u45 Z631 45)⟩,⟨Z1432,Z5039,Z1432,Z1432⟩,⟨(R u107 Z2272 107),(R Z5727 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2990 90),(R Z6953 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z990,Z4568,(R Z7677 u64 64),Z990⟩,⟨Z1610,Z5283,Z1610,Z1610⟩,⟨(R u49 Z2495 49),(R (R Z5816 u63 63) u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3303,(R Z7098 u94 94),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z181,Z3559,(R (R Z7347 u16 16) u80 80),Z181⟩,⟨Z1128,(R (R (R (R Z4825 u8 8) u63 63) u87 87) u127 127),(R Z7841 u64 64),Z1128⟩,⟨Z1888,Z5459,Z1888,Z1888⟩,⟨Z2680,(R Z6672 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z486 78),Z3800,Z7427,(R u78 Z486 78)⟩,⟨(R u90 Z1337 90),Z4962,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5662 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z6862 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4232,Z7584,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u90 Z1453 90),(R Z5194 u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2311 45),Z5750,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,(R (R Z6981 u64 64) u70 70),Z3067,Z3067⟩⟩,⟨⟨Z1006,(R Z4632 u102 102),(R Z7729 u64 64),Z1006⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5306 u63 63) u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R (R Z5837 u63 63) u102 102) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,Z7154,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z7169 u64 64),(R u1 Z12 1)⟩,⟨Z1016,(R (R (R Z4648 u63 63) u102 102) u127 127),(R Z7738 u94 94),Z1016⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5311 u63 63) u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2523 49),(R (R Z5846 u63 63) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z187,Z3578,(R (R Z7354 u16 16) u80 80),Z187⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4847 u8 8),(R Z7847 u64 64),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u45 Z1899 45),Z5477,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),(R Z6724 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3820,(R Z7433 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1348 90),(R Z4973 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2178,Z5667,Z2178,Z2178⟩,⟨Z2867,(R Z6873 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4250 u63 63) u127 127),(R Z7597 u94 94),(R Z749 u16 16)⟩,⟨Z1459,Z5202,Z1459,Z1459⟩,⟨(R u109 Z2316 109),Z5758,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R (R Z7000 u64 64) u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R (R Z7299 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1037,Z4704,(R Z7771 u94 94),Z1037⟩,⟨Z1755,Z5364,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z5867 u63 63) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z257,Z3633,(R (R Z7371 u16 16) u80 80),Z257⟩,⟨Z1164,(R Z4874 u8 8),Z1164,Z1164⟩,⟨Z2006,(R (R Z5508 u63 63) u127 127),Z2006,Z2006⟩,⟨Z2749,(R (R Z6774 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u107 Z547 107),Z3862,Z7469,(R u107 Z547 107)⟩,⟨Z1385,Z5003,Z1385,Z1385⟩,⟨(R u43 Z2225 43),Z5687,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,(R (R (R Z6918 u16 16) u70 70) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z883,(R Z4376 u87 87),Z7628,Z883⟩,⟨Z1509,Z5247,Z1509,Z1509⟩,⟨(R u45 Z2334 45),Z5780,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3111 45),(R (R Z7021 u64 64) u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z1091 u87 87),(R Z4744 u8 8),(R Z7789 u94 94),(R Z1091 u87 87)⟩,⟨Z1843,(R (R Z5389 u63 63) u127 127),Z1843,Z1843⟩,⟨Z2634,(R (R Z6100 u64 64) u70 70),Z2634,Z2634⟩⟩,⟨⟨Z341,Z3707,(R (R Z7388 u16 16) u80 80),Z341⟩,⟨Z1238,(R Z4896 u8 8),Z1238,Z1238⟩,⟨Z2051,(R (R (R Z5550 u63 63) u87 87) u127 127),Z2051,Z2051⟩,⟨Z2782,(R Z6797 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R Z590 u16 16),(R Z3988 u8 8),Z7505,(R Z590 u16 16)⟩,⟨Z1411,Z5025,Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z5708,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2970 u26 26),(R (R Z6937 u70 70) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z960,(R (R Z4512 u63 63) u127 127),Z7662,Z960⟩,⟨Z1575,Z5268,Z1575,Z1575⟩,⟨(R Z2456 u64 64),(R (R Z5801 u63 63) u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3189,(R (R (R Z7059 u16 16) u80 80) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3519,(R (R Z7335 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1108,(R Z4793 u8 8),Z7823,Z1108⟩,⟨Z1875,Z5413,Z1875,Z1875⟩,⟨Z2668,(R Z6316 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3761,(R Z7410 u64 64),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1276 u26 26),Z4940,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2093,(R Z5582 u87 87),Z2093,Z2093⟩,⟨(R (R Z2839 u87 87) u127 127),Z6843,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4088,Z7548,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1442 90),Z5045,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2277 107),(R (R Z5737 u63 63) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3007 43),(R (R Z6962 u70 70) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z995,(R Z4592 u102 102),Z7683,Z995⟩,⟨(R (R Z1623 u87 87) u127 127),Z5292,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2507 113),(R Z5823 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3308,(R Z7128 u94 94),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R (R Z7183 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1022,Z4674,Z7744,Z1022⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5329 u87 87),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2528 49),(R (R Z5852 u63 63) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z192,Z3598,(R (R Z7358 u16 16) u80 80),Z192⟩,⟨Z1151,(R Z4856 u8 8),(R Z7852 u64 64),Z1151⟩,⟨Z1946,(R Z5482 u102 102),Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6736,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3829,Z7449,(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z4978 u63 63) u87 87) u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2203,Z5673,Z2203,Z2203⟩,⟨Z2871,Z6878,Z2871,Z2871⟩⟩,⟨⟨(R Z772 u80 80),Z4274,(R (R Z7604 u64 64) u94 94),(R Z772 u80 80)⟩,⟨Z1468,Z5206,Z1468,Z1468⟩,⟨(R u109 Z2321 109),(R Z5763 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R (R Z7004 u70 70) u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R Z7303 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1041,Z4712,(R Z7776 u94 94),Z1041⟩,⟨(R Z1780 u102 102),Z5370,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z5871 u63 63) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3641,(R (R Z7375 u16 16) u80 80),(R (R Z271 u8 8) u14 14)⟩,⟨Z1205,(R (R Z4879 u8 8) u102 102),Z1205,Z1205⟩,⟨Z2020,(R Z5527 u87 87),Z2020,Z2020⟩,⟨Z2756,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u107 Z556 107),Z3868,Z7475,(R u107 Z556 107)⟩,⟨Z1393,Z5008,Z1393,Z1393⟩,⟨(R u107 Z2229 107),Z5695,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2891,(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R Z907 u26 26),(R Z4414 u87 87),(R Z7643 u94 94),(R Z907 u26 26)⟩,⟨(R Z1516 u94 94),Z5252,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2358 109),Z5784,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3141 109),(R (R Z7026 u64 64) u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R (R (R Z7323 u16 16) u80 80) u94 94),(R u65 Z115 65)⟩,⟨Z1096,(R Z4749 u8 8),(R (R Z7795 u64 64) u94 94),Z1096⟩,⟨Z1853,(R Z5393 u102 102),Z1853,Z1853⟩,⟨Z2646,(R (R Z6256 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z350 u87 87),Z3713,(R (R Z7393 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1242,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1242,Z1242⟩,⟨Z2057,(R (R Z5559 u87 87) u102 102),Z2057,Z2057⟩,⟨(R Z2786 u102 102),(R Z6805 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4016 u8 8),Z7523,(R Z612 u80 80)⟩,⟨Z1419,(R Z5031 u102 102),Z1419,Z1419⟩,⟨(R u43 Z2249 43),Z5714,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2979 90),(R Z6942 u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z982,Z4536,Z7668,Z982⟩,⟨Z1583,Z5272,Z1583,Z1583⟩,⟨(R (R Z2460 u16 16) u64 64),Z5808,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3206 u94 94),(R (R Z7065 u16 16) u80 80),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨Z174,Z3528,(R (R Z7339 u16 16) u80 80),Z174⟩,⟨Z1112,(R (R Z4799 u8 8) u87 87),(R Z7832 u64 64),Z1112⟩,⟨Z1880,(R (R Z5417 u63 63) u127 127),Z1880,Z1880⟩,⟨Z2673,(R Z6460 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z440 65),Z3765,Z7415,(R u65 Z440 65)⟩,⟨(R u90 Z1283 90),Z4946,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2097 u102 102),(R (R (R Z5586 u63 63) u87 87) u127 127),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2844,(R Z6850 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z660 109),Z4108,(R Z7560 u64 64),(R u109 Z660 109)⟩,⟨Z1446,(R (R Z5050 u63 63) u127 127),Z1446,Z1446⟩,⟨(R u45 Z2298 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3028 107),(R (R Z6970 u64 64) u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z999,Z4612,(R Z7696 u64 64),Z999⟩,⟨Z1627,(R (R Z5297 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z5829 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3312 u127 127),(R Z7140 u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R Z7282 u64 64),(R u65 Z26 65)⟩,⟨Z1027,Z4684,(R Z7753 u64 64),Z1027⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5338 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z5857,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u1 Z200 1)⟩,⟨Z1155,(R Z4865 u8 8),Z1155,Z1155⟩,⟨Z1955,Z5495,Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z512,Z3845,(R Z7456 u94 94),Z512⟩,⟨Z1360,(R Z4994 u102 102),Z1360,Z1360⟩,⟨(R u43 Z2211 43),Z5678,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2877,(R Z6883 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4312 u63 63) u127 127),Z7609,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1472,(R Z5223 u87 87),Z1472,Z1472⟩,⟨(R u109 Z2325 109),(R (R (R Z5767 u63 63) u102 102) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3098,(R Z7009 u70 70),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R (R Z7308 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1064,Z4724,(R (R Z7781 u64 64) u94 94),Z1064⟩,⟨(R u107 Z1815 107),(R Z5374 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z6046 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,Z3660,(R (R Z7379 u16 16) u80 80),Z320⟩,⟨Z1212,(R Z4884 u8 8),Z1212,Z1212⟩,⟨Z2038,(R Z5536 u87 87),Z2038,Z2038⟩,⟨Z2762,(R Z6784 u94 94),Z2762,Z2762⟩⟩,⟨⟨Z565,Z3876,(R Z7482 u64 64),Z565⟩,⟨Z1399,(R Z5013 u102 102),Z1399,Z1399⟩,⟨(R u107 Z2237 107),Z5699,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z923 90),Z4470,Z7648,(R u90 Z923 90)⟩,⟨Z1528,(R (R Z5257 u63 63) u127 127),Z1528,Z1528⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5788 u63 63) u127 127),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3158,(R Z7032 u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R (R Z7327 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1100,(R Z4774 u8 8),(R Z7802 u64 64),Z1100⟩,⟨Z1861,Z5400,Z1861,Z1861⟩,⟨Z2651,(R (R Z6270 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z386,Z3722,(R (R (R Z7397 u16 16) u64 64) u80 80),Z386⟩,⟨Z1246,Z4927,Z1246,Z1246⟩,⟨Z2066,(R (R (R Z5571 u63 63) u87 87) u127 127),Z2066,Z2066⟩,⟨(R Z2809 u63 63),Z6819,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4040 u8 8),(R Z7531 u94 94),(R Z616 u80 80)⟩,⟨Z1423,(R (R (R Z5035 u63 63) u102 102) u127 127),Z1423,Z1423⟩,⟨(R u107 Z2269 107),Z5722,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2987 90),(R (R Z6950 u70 70) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z986,Z4556,Z7674,Z986⟩,⟨Z1599,Z5279,Z1599,Z1599⟩,⟨(R Z2484 u80 80),(R (R Z5813 u63 63) u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3210 u94 94),Z7078,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨Z178,Z3553,(R (R Z7343 u16 16) u80 80),Z178⟩,⟨Z1121,(R (R Z4814 u8 8) u87 87),Z7837,Z1121⟩,⟨Z1885,(R Z5446 u102 102),Z1885,Z1885⟩,⟨Z2677,(R Z6578 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z474,Z3794,Z7424,Z474⟩,⟨Z1292,(R (R Z4951 u63 63) u127 127),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5658,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z6856,Z2852,Z2852⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4190,Z7572,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u90 Z1450 90),Z5054,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2308 45),Z5747,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),(R Z6977 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1003,(R Z4624 u102 102),Z7709,Z1003⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5302 u63 63) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z5833 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3316,(R (R Z7144 u64 64) u94 94),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R (R Z7294 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1032,Z4696,Z7764,Z1032⟩,⟨Z1742,Z5360,Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R Z5861 u63 63) u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R (R (R Z7367 u16 16) u80 80) u94 94),(R u65 Z233 65)⟩,⟨Z1160,(R Z4870 u8 8),Z1160,Z1160⟩,⟨Z1964,(R (R Z5502 u63 63) u127 127),Z1964,Z1964⟩,⟨Z2736,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2736,Z2736⟩⟩,⟨⟨(R u43 Z530 43),Z3858,Z7464,(R u43 Z530 43)⟩,⟨Z1381,Z4999,Z1381,Z1381⟩,⟨(R u43 Z2218 43),(R Z5682 u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2881,(R (R Z6892 u70 70) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4360,Z7618,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1490,(R Z5229 u87 87),Z1490,Z1490⟩,⟨Z2329,Z5775,Z2329,Z2329⟩,⟨Z3102,(R (R Z7015 u64 64) u70 70),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R (R Z7314 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1078,(R Z4734 u8 8),(R Z7785 u94 94),Z1078⟩,⟨Z1833,Z5379,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z6068 u70 70) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z3680,(R (R Z7384 u16 16) u80 80),Z330⟩,⟨(R Z1222 u8 8),(R Z4892 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2047,(R Z5545 u87 87),Z2047,Z2047⟩,⟨Z2773,Z6790,Z2773,Z2773⟩⟩,⟨⟨(R Z586 u16 16),Z3881,(R Z7487 u64 64),(R Z586 u16 16)⟩,⟨Z1407,Z5019,Z1407,Z1407⟩,⟨(R u107 Z2241 107),(R (R Z5704 u63 63) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,(R Z6932 u70 70),Z2947,Z2947⟩⟩,⟨⟨Z932,Z4492,(R Z7654 u94 94),Z932⟩,⟨(R (R Z1545 u14 14) u26 26),Z5263,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5794 u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3181 u64 64),(R Z7044 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1104,(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z7814 u64 64),Z1104⟩,⟨Z1867,Z5409,Z1867,Z1867⟩,⟨Z2662,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2662,Z2662⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3756,Z7403,(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1251 u87 87),Z4934,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2083,(R (R (R Z5576 u63 63) u87 87) u127 127),Z2083,Z2083⟩,⟨(R (R Z2835 u87 87) u127 127),Z6824,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z7536 u94 94),(R u45 Z633 45)⟩,⟨Z1433,(R (R Z5041 u63 63) u127 127),Z1433,Z1433⟩,⟨(R u107 Z2273 107),(R Z5728 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2991 90),(R Z6955 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z991,Z4576,Z7678,Z991⟩,⟨(R Z1619 u87 87),(R (R Z5284 u63 63) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2496 49),(R Z5818 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3304,Z7111,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z182,Z3560,(R (R Z7348 u16 16) u80 80),Z182⟩,⟨Z1134,(R Z4838 u8 8),(R Z7842 u64 64),Z1134⟩,⟨Z1889,(R (R Z5463 u63 63) u127 127),Z1889,Z1889⟩,⟨Z2681,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u90 Z488 90),Z3810,Z7428,(R u90 Z488 90)⟩,⟨(R u90 Z1341 90),(R (R Z4965 u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,Z5663,Z2155,Z2155⟩,⟨(R Z2861 u64 64),Z6864,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4236,(R Z7588 u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1454 90),Z5197,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2312 45),(R (R Z5751 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R (R Z6992 u70 70) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1007,(R Z4636 u102 102),(R Z7733 u94 94),Z1007⟩,⟨Z1656,Z5307,Z1656,Z1656⟩,⟨(R u113 Z2519 113),(R (R Z5842 u63 63) u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R Z7157 u64 64),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31852 ok31852)
