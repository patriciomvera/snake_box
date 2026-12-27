import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8560054952304818077732) (lf 57349)) (node (lf 127005875298439) (lf 9372062961325334003728) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 1144050653250650164) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 8707502790911056789516) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3342703) (lf 8781478932684030279718) (lf 110511187435657)) (node (lf 34637770743847) (lf 954849988058644510) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644899552838074382) (lf 139653010145376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 7674692288364302270476) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 131954482479144) (lf 9002857881465015205936) (lf 79724190736521)) (node (lf 34638441930775) (lf 927851479636181032) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762089264516544363790356) (lf 950362886608748582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 127553281785876) (lf 16846315699) (lf 16846315699))) (node (node (lf 119309428007049) (lf 1080987068958376032) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 17046683692) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 7674485120582419595272) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 96768432144426) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8560090981101837107236) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 900803493190008856) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560226109437932765320) (lf 112162668904506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 114358605185036) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 878285499884830736) (lf 6789194546121779052586) (lf 13624270987)) (node (lf 26941189333009) (lf 10603626526) (lf 26941189333009) (lf 26941189333009)) (node (lf 62128917192783) (lf 1004406080392364044) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438094895) (lf 93468018163726) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3422724115) (lf 109964249595950) (lf 8707800049377184710706) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 16107044904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 1044957720908464176) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 6567806583544469602324) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094669) (lf 900799095143464976) (lf 10403094669) (lf 10403094669)) (node (lf 17114325151) (lf 1144016568389681198) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 129754184122416) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 8707718976887310499876) (lf 11074183301)) (node (lf 128654337392778) (lf 102264782405656) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928820162573) (lf 8855365006862502707272) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 9002749775282748817420) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 107212584632344) (lf 7231970447087142141994) (lf 1171471)) (node (lf 133603213631667) (lf 9371954882630858309662) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 14161313828) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 9002749776382260445198) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408787) (lf 1597492) (lf 8781532987974186729532) (lf 14295408787)) (node (lf 16711622839) (lf 918834384642424876) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002143725928598) (lf 1004407183125233724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147509) (lf 9002812830075578630164) (lf 8121147509) (lf 8121147509))) (node (node (lf 10551960982613777399822) (lf 1080943082922688528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1117024657037197358) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 6494019600652427411464) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326229) (lf 114361826410556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 6567833615037838524454) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 9372026936926361485336) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 136353133035596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117024664621465800) (lf 6789194529629104635916) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 927828394321764486) (lf 900827138461597726) (lf 6789203556619568693296) (lf 927828394321764486)) (node (lf 33538930286629) (lf 112155286732840) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 950357388916310052) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 8560136005003482988558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393267) (lf 1117004865827602476) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272265) (lf 6493884492663606050824) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521802424) (lf 104464611000356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1466531) (lf 9150485859658302554128) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 13422362676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 8781478916191355863048) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 6494001601647080685604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 6567833613938326896676) (lf 1204357)) (node (lf 1035927981061849222) (lf 86871619387416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877768) (lf 102266795671606) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 6789068428839538032652) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 3309941) (lf 8560136018197622521894) (lf 900803497552822404)) (node (lf 61027123585067) (lf 1144001175226777630) (lf 61027123585067) (lf 61027123585067)) (node (lf 8191291231262545068174) (lf 139654620758136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 9002857861673805905932) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114910844559503) (lf 107214866432044) (lf 9002893910262034235440) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 13422362664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1044957720237375526) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434528969722038816768052) (lf 6272631656766815633428) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7969822186296669536392) (lf 1144046259834699888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576082975) (lf 426030) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826971) (lf 81372987424776) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 104465013653546) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 7010591500505180471332) (lf 4630585349)) (node (lf 57728185999397) (lf 10200907800) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 123157785346106) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 134149814779916) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 107212047810576) (lf 8560081977201117233194) (lf 1155085)) (node (lf 62125695672361) (lf 7379535385880762466334) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 14966439950) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 103363622961166) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 131954482479150) (lf 8707709980683172020280) (lf 12013707411)) (node (lf 31339772813337) (lf 17046683688) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777863) (lf 1004403883919212594) (lf 1777863) (lf 1777863)) (node (lf 7986798647) (lf 8707628896098669903892) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832279693) (lf 9664004112) (lf 14832279693) (lf 14832279693)) (node (lf 140200551833759) (lf 1008918473160097838) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810645) (lf 6789140484234552836104) (lf 1810645) (lf 1810645)) (node (lf 3293449) (lf 103366038880306) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 8707800041680603316260) (lf 1006706695)) (node (lf 33538393350187) (lf 9371846792941266337816) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344237589254090412032012) (lf 123158724870216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751456828358694338600) (lf 8560036924712169029644) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863667727) (lf 900827138058944536) (lf 8781496949281563050026) (lf 43433863667727)) (node (lf 1089973376418857106) (lf 136347495268392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353743) (lf 14966669354) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194665) (lf 7010528438015769264142) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295408773) (lf 918841538581725238) (lf 9002947960054632546364) (lf 14295408773)) (node (lf 1531963) (lf 1116992771199516716) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1044951124644003900) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 9002839851673342902292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 999886538786652302) (lf 900799095143563280) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 1144050653250650158) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062288) (lf 7674611221371986198536) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473689) (lf 134153036005436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 7674638259462424887334) (lf 40133852274697)) (node (lf 59927477723173) (lf 86864505929758) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898132676) (lf 8855446074954330406990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 8707655913298387664908) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854093) (lf 10940039198) (lf 9002812845468741419056) (lf 26939175854093)) (node (lf 64325255864357) (lf 131948911951912) (lf 64325255864357) (lf 64325255864357)) (node (lf 8855446076609906933904) (lf 950362886474530852) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 8781532962685419290638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 1117005965339246636) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564270233) (lf 8707493781512778776584) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044026257412) (lf 8265060158517142978576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6912794631) (lf 1144026463994478644) (lf 6912794631) (lf 6912794631)) (node (lf 1990851) (lf 8560136001704948105224) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 7010510435711887654948) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7674638258362913259556) (lf 1204359)) (node (lf 22542605918217) (lf 837753097467265048) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 9371954895824997842998) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 91268860657676) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3449251) (lf 7674701309857208188966) (lf 2885787659)) (node (lf 61026049777679) (lf 918821190502826014) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 950362884595482632) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 8707800028486463782924) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114910844559497) (lf 1597484) (lf 9003074054247129382960) (lf 114910844559497)) (node (lf 135802102669491) (lf 13825065000) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 1004417077522071594) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027414004498644) (lf 6936714443421567451156) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1302683) (lf 7822104113566684741648) (lf 1302683) (lf 1302683)) (node (lf 69823216672815) (lf 12214255662) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 96766150443016) (lf 2056395) (lf 2056395)) (node (lf 8523817073) (lf 129753781469226) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 9002839860469435924516) (lf 4630814725)) (node (lf 57727649128457) (lf 900803493190074392) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 136351925076026) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 6567779557548658819084) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 6936777505910978658346) (lf 9731940491)) (node (lf 16174686353) (lf 109961766567966) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 1004406080526581774) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374758) (lf 130851414065166) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1220629) (lf 109962102112308) (lf 9003074058645175894072) (lf 1220629)) (node (lf 66524279136281) (lf 100059182432300) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 1098994319501459506) (lf 2023635) (lf 2023635)) (node (lf 16712130743) (lf 6936768486617095995412) (lf 16712130743) (lf 16712130743))) (node (node (lf 120956615032972) (lf 837748699420786704) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 1117005965339246638) (lf 12819308721) (lf 12819308721)) (node (lf 1040479) (lf 9002749773083725561864) (lf 1040479) (lf 1040479)) (node (lf 3375377) (lf 134152364916786) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 8781713118765142343716) (lf 10134560903)) (node (lf 24741897609229) (lf 9150539907251877609496) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9372062992111659581512) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 6936741460621285212172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113809185431687) (lf 13087473688) (lf 8707718980185845383210) (lf 113809185431687)) (node (lf 31339638579221) (lf 109955994992680) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579145) (lf 14966816828) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161841) (lf 9002803819577788989454) (lf 7584161841) (lf 7584161841))) (node (node (lf 3691241495) (lf 1144021519950659638) (lf 8781713131959281877052) (lf 3691241495)) (node (lf 94902964506261946789871642) (lf 1008908577555300396) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288921) (lf 1071972722408276028) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554793) (lf 8707800032884510294036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140077751713934) (lf 1080943082922737680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 12214255668) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 7674638242969750470664) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 7010564480006927826982) (lf 79791760605864921497911300)) (node (lf 34637904994347) (lf 927828389891735582) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 9372062995410194464846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 8707664920497642422284) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 13086605352) (lf 8707691961886615994416) (lf 44533509398543)) (node (lf 64325524299797) (lf 837769590141796392) (lf 64325524299797) (lf 64325524299797)) (node (lf 679955) (lf 1004417077119418404) (lf 679955) (lf 679955)) (node (lf 1085498367650955440) (lf 91269397528596) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10330573028832560988180) (lf 927853686511222860) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010609527555859234970) (lf 1117009263874179116) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778267) (lf 6124958618387998687240) (lf 778267) (lf 778267)) (node (lf 17114816747) (lf 96768163708966) (lf 17114816747) (lf 17114816747))) (node (node (lf 125355399856260) (lf 8855364976076177129488) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512007) (lf 14227767348) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 8781397866791225835556) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 9002803831672416895012) (lf 1335435)) (node (lf 57727649128487) (lf 1143997876691861528) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 139650191573046) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 101164465455116) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3359103) (lf 8781587019075087368230) (lf 11476770955)) (node (lf 1450033) (lf 1144001175226794014) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 1004392886252634124) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 9003074034455920082956) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256140) (lf 100066497314862) (lf 8707691962986127622194) (lf 936845489248256140)) (node (lf 7010591510958326464662) (lf 1117015860944044072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 1004400585250062384) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 9002749779680795328532) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671579283) (lf 7379409277394614468624) (lf 10671579283) (lf 10671579283)) (node (lf 12819325087) (lf 927843783054671918) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 103365904662576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 8560136017098110894116) (lf 13221568645)) (node (lf 58827831877675) (lf 10200973336) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 7674584201973245181964) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112709673787525) (lf 1144021517400522768) (lf 6936804527508742930474) (lf 112709673787525)) (node (lf 92484965266054652776169490) (lf 9150512888952648220702) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192721) (lf 950349691261059092) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144045712696983758) (lf 6493992582353198022670) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840614172431630340) (lf 123158389325876) (lf 8781505966376422457404) (lf 83418980840614172431630340)) (node (lf 66524279021593) (lf 136347495333932) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826967) (lf 1062972119954849848) (lf 1826967) (lf 1826967)) (node (lf 17114783927) (lf 6789203541226405904404) (lf 17114783927) (lf 17114783927))) (node (node (lf 120958896734348) (lf 1143993478645383184) (lf 120958896734348) (lf 120958896734348)) (node (lf 12752191664) (lf 1080987063388209198) (lf 12752191664) (lf 12752191664)) (node (lf 2089183) (lf 6936723444023752441864) (lf 2089183) (lf 2089183)) (node (lf 3358995) (lf 127555697705016) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 6789167522324991524902) (lf 11208351879)) (node (lf 59926403964941) (lf 123155503644696) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 113263388508236) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 8707628891700623392780) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 711647915559436422) (lf 107212987334686) (lf 9002947950159027896362) (lf 711647915559436422)) (node (lf 64325524299827) (lf 136347495284776) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178579089) (lf 950352990869733412) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 8707691943194918322190) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 8707908152260916215888) (lf 10268893319)) (node (lf 105016045559979) (lf 927851479636181036) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272277) (lf 76974940848136) (lf 15101272277) (lf 15101272277)) (node (lf 136905641107641) (lf 96768029491236) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 417827) (lf 102264245534736) (lf 417827) (lf 417827)) (node (lf 125907840311429) (lf 918844280247222324) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 9002812823478508863496) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 134155988795496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432583) (lf 3162479) (lf 7010591501604692099110) (lf 84122371432583)) (node (lf 26941189316623) (lf 819741997224263710) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 9372062998708729348180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 8707691942095406694412) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 102265520603176) (lf 7674692308155511570480) (lf 44533509398537)) (node (lf 1499191) (lf 900822184887795752) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1098994318561935396) (lf 1728659) (lf 1728659)) (node (lf 111830139851395719213236274) (lf 101165002326036) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84122774184073) (lf 1008919579315667022) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224218816401005428890) (lf 1117024657037197356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 6789041405042750504968) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144052310303654074) (lf 104464745218086) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 56628540137479) (lf 8855446040869469945872) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486430125394151096454) (lf 1144037459110920244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 6051171644292049518604) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 6789167521225479897124) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 8707628904894762926116) (lf 77978150488493595035746308)) (node (lf 100066766635142) (lf 139647641436176) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729796874249) (lf 17046683700) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517))) (node (node (lf 684626317392527492) (lf 3482023) (lf 7010609516003201613862) (lf 684626317392527492)) (node (lf 25841409253391) (lf 1080950779504066590) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 136355548954736) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 8560136003903971360780) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015053) (lf 1335336) (lf 8707718983484380266544) (lf 97316511015053)) (node (lf 34638307680295) (lf 954873077803057192) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1004406082137194534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 129752305074196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828746454143238280) (lf 1117015865977405536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576148527) (lf 100059182432302) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810587) (lf 8559928836122088685576) (lf 1810587) (lf 1810587)) (node (lf 140204578889967) (lf 97867943788586) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1089541) (lf 3342661) (lf 8707664933691781955620) (lf 1089541)) (node (lf 26940786647049) (lf 927825091356885016) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 113262180548666) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 127552744914956) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 878288798419763216) (lf 6936768498711723900970) (lf 11476885643)) (node (lf 62125695688745) (lf 6863008537417445982238) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412305) (lf 950363984375562252) (lf 53331750412305) (lf 53331750412305)) (node (lf 110621361578709332567834670) (lf 96766553096206) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 82814444134824463330082835) (lf 112163272884270) (lf 9003056040948131495986) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 1144046255204073512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 1062965522348212272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 6789167512429386874900) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684845205) (lf 927820693310341136) (lf 12684845205) (lf 12684845205)) (node (lf 105015911309471) (lf 918844280247222318) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 6272631650169745866760) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 130853695766576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 8781505953182282924068) (lf 13221666949)) (node (lf 1053944578863022218) (lf 7822320290746845429784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468997) (lf 113263120072776) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205487820872) (lf 6494001588452941152268) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 25840603766799) (lf 107212584681496) (lf 7674692304856976687146) (lf 25840603766799)) (node (lf 837769598262853778) (lf 131951999451166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858316945) (lf 11006631972) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584211049) (lf 6936723447322287325198) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268876933) (lf 837769597188259894) (lf 8560226102284798001212) (lf 10268876933)) (node (lf 136901614297241) (lf 927841584031383596) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 950367286131720252) (lf 1777753) (lf 1777753)) (node (lf 8121147497) (lf 6936804515414115024916) (lf 8121147497) (lf 8121147497))) (node (node (lf 10551960982613777367054) (lf 1116971880478523408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 16107044910) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 6789167505832317108232) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 127555966140476) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3514795) (lf 6789194543922755797030) (lf 1122313)) (node (lf 59927477755949) (lf 136349643374616) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306960629957) (lf 9372062994310682837068) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117024664621449416) (lf 6936768482219049484300) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 927828394254614662) (lf 918841536971112478) (lf 6936777509209513541680) (lf 927828394254614662)) (node (lf 33538930286613) (lf 113254932578344) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 1004400584444756004) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856721) (lf 8707709957593427836942) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282224791) (lf 918844288233209928) (lf 12282224791) (lf 12282224791)) (node (lf 103916399583387) (lf 13690830892) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950553) (lf 6936606350433440595976) (lf 16711950553) (lf 16711950553)) (node (lf 9187586568371679461560) (lf 107763145932836) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 109960827043856) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 927853678659469364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 7010609499510527197192) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 6567788577942053109796) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 6789194542823244169252) (lf 1335429)) (node (lf 1035927981061849222) (lf 83565971046424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 9371783759039157452854) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 8707529812508821061644) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803498022609030) (lf 3342709) (lf 8707709970787567370278) (lf 900803498022609030)) (node (lf 61026049810447) (lf 86864908632094) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 1004392885984198664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 8707718963693170966540) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316510998665) (lf 113262784528428) (lf 9002947953457562779696) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 1144024264971190312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1004399485335765034) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 6493992585651732906004) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 972878684850667656) (lf 16644595832) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823216705583) (lf 139646432870446) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728715) (lf 7674512142180183867400) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 107763548586026) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 7674674287159932289060) (lf 2483134469)) (node (lf 57727112224777) (lf 1143997876691894296) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 9371954898024021098554) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 6125057699778824273932) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 878301992559493136) (lf 8707655929791062081578) (lf 42334217707533)) (node (lf 62125695672337) (lf 8264979101420431556638) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 950349690858405902) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 104463134605326) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 1335342) (lf 8781496956978144444472) (lf 12013723795)) (node (lf 66524279136309) (lf 113254932529196) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023641) (lf 950363986925699122) (lf 2023641) (lf 2023641)) (node (lf 16712130803) (lf 9002776801278559600660) (lf 16712130803) (lf 16712130803))) (node (node (lf 14832607381) (lf 1143993478645350416) (lf 14832607381) (lf 14832607381)) (node (lf 1144019321196298398) (lf 1117004865827602478) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810637) (lf 6936714436824497684488) (lf 1810637) (lf 1810637)) (node (lf 3326217) (lf 104465550524466) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 9002947946860493013028) (lf 2617319431)) (node (lf 26941055131661) (lf 7822338305145354944536) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827885064449117683724) (lf 9150666034429723279432) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487591464) (lf 6494019602851450667020) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 87420906365067) (lf 918841536568459288) (lf 9002857878166480322602) (lf 87420906365067)) (node (lf 8929061901273685835922) (lf 360488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 14161412144) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 8707628892800135020558) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 1008913531129298998) (lf 8707908141265799938108) (lf 954846693886673028)) (node (lf 33539064487979) (lf 12214255660) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 1044957721713770556) (lf 5973385241) (lf 5973385241)) (node (lf 8121032761) (lf 7010609506107596963860) (lf 8121032761) (lf 8121032761))) (node (node (lf 999903581552459926) (lf 918813493921480720) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 17046683694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 8707628889501600137224) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 129755123646526) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 8560081975002093977638) (lf 40134926016521)) (node (lf 59926403915789) (lf 86864908582942) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 9150666037728258162766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960491) (lf 9002803818478277361676) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898509) (lf 13087522846) (lf 6936804530807277813808) (lf 44531361898509)) (node (lf 64325255864341) (lf 136347495333928) (lf 64325255864341) (lf 64325255864341)) (node (lf 8855446076609772716176) (lf 1004406082002976804) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 8560226076996030562318) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 1117002671837872200) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911211163) (lf 13825065004) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 5460875831733246869512) (lf 16711884953) (lf 16711884953)) (node (lf 8523833459) (lf 130852890460196) (lf 8523833459) (lf 8523833459))) (node (node (lf 11074289796) (lf 8855355968876922372112) (lf 11074289796) (lf 11074289796)) (node (lf 98531217785703672605851654) (lf 1008919572671742004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 8707709954294892953608) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 7674593222366639472676) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 8560081973902582349860) (lf 1335431)) (node (lf 57727112241189) (lf 954846689523728408) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 131953610063926) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 93467883945996) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3187075) (lf 8781505954281794551846) (lf 2885804043)) (node (lf 61027123585039) (lf 1008893184392413214) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523156041) (lf 1004406080123928584) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957302051020) (lf 8707908114877520871436) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 792713258540826760) (lf 139651063988268) (lf 6936804531906789441586) (lf 792713258540826760)) (node (lf 105015777091751) (lf 1117009263874179112) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 1062965521945559082) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136355885498596) (lf 7010501419716539875348) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1269907) (lf 9150269686876188377104) (lf 1269907) (lf 1269907)) (node (lf 69823216672799) (lf 1144014369366392878) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 101164197019656) (lf 1663131) (lf 1663131)) (node (lf 8523817057) (lf 130853293113386) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 7010609514903689986084) (lf 9463472261)) (node (lf 57728185999369) (lf 918817891967991832) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 139650460008506) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 1080971122617221136) (lf 7010564482205951082538) (lf 112709673787531)) (node (lf 16107577488) (lf 7600977379558972555294) (lf 16107577488) (lf 16107577488)) (node (lf 62128917192777) (lf 1004407180038225934) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 134149948997646) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46730922074131) (lf 109964249595956) (lf 7231979464182001549372) (lf 46730922074131)) (node (lf 31339638497305) (lf 102258474123308) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728663) (lf 1099000916571226162) (lf 1728663) (lf 1728663)) (node (lf 17114783987) (lf 7674638249566820237332) (lf 17114783987) (lf 17114783987))) (node (node (lf 120958896783508) (lf 927820693310373904) (lf 120958896783508) (lf 120958896783508)) (node (lf 12685090993) (lf 13825065006) (lf 12685090993) (lf 12685090993)) (node (lf 778271) (lf 6272640657369000624136) (lf 778271) (lf 778271)) (node (lf 3440913) (lf 103366441533496) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 9003074047650059616292) (lf 11208302727)) (node (lf 59926403964965) (lf 116558433779736) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 139651399532616) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 7010528436916257636364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113810124972175) (lf 107212987236382) (lf 9002866885365735079978) (lf 113810124972175)) (node (lf 64325255864371) (lf 113254932529192) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724066449) (lf 15839420524) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129454063665) (lf 6936804512115580141582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691175943) (lf 900827140340645946) (lf 9003074060844199149628) (lf 3691175943)) (node (lf 94905178124558541550665770) (lf 1080966172666970156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901705) (lf 1071979319478042684) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456441) (lf 9003074038853966594068) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 1116971880478572560) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 927843783054671924) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 8560081958509419560968) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 134153572876356) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 8560090982201348735014) (lf 79791760605869319544422404)) (node (lf 26941189349391) (lf 10603528222) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 139651802185806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 9002812825677532119052) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 13086654504) (lf 9002839867066505691184) (lf 26939175837705)) (node (lf 64324987297813) (lf 1116992771199516712) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 1044957720103157796) (lf 1745107) (lf 1745107)) (node (lf 1085497268139327664) (lf 93468420816916) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84628054252196339615170568) (lf 1080976073842098252) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029098) (lf 14227767340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 6272532570977943535624) (lf 680011) (lf 680011)) (node (lf 17114816699) (lf 97867675353126) (lf 17114816699) (lf 17114816699))) (node (node (lf 125355399856260) (lf 9150512881256066826256) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503843527) (lf 1080987063388209204) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 8707800026287440527368) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 9002758795676143108132) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 6789203550022498926628) (lf 1597579)) (node (lf 31338833174537) (lf 83566373732376) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906121) (lf 7527172404258653405242) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 103363488743436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3383707) (lf 8781695105466144456742) (lf 13624254603)) (node (lf 26941189365801) (lf 819741997224329246) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412361) (lf 1004396184787566604) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 6936642382528994508814) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845489248256136) (lf 107214597963822) (lf 9002839868166017318962) (lf 936845489248256136)) (node (lf 9076653869361651925158) (lf 15033172008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 1004403883784994864) (lf 729111) (lf 729111)) (node (lf 136355885383892) (lf 6936723450620822208532) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 10671579275) (lf 9150296708473952649232) (lf 10671579275) (lf 10671579275)) (node (lf 17114325179) (lf 1008908577555300398) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 104465416306736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 8707709969688055742500) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 9150404799263056248856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 8855355999663247949896) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 8560027917512914272268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758505101) (lf 107212584583192) (lf 8707691958588081111082) (lf 13758505101)) (node (lf 92487031301390908245950482) (lf 113260301500446) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 101553901283135817486237712) (lf 1004392886789505044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 6936714440123032567822) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 131954482479156) (lf 9002866895261339729980) (lf 10182981059645083369476)) (node (lf 11511025036863824265240) (lf 426028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2023623) (lf 1098994319904112696) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 837748699420803088) (lf 1302559) (lf 1302559)) (node (lf 12617973936) (lf 1117015860944044078) (lf 12617973936) (lf 12617973936)) (node (lf 1826975) (lf 7010510420318724866056) (lf 1826975) (lf 1826975)) (node (lf 3178773) (lf 129754720993336) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 6936741474914936373286) (lf 13355835527)) (node (lf 33538393350181) (lf 9371954879332323426328) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 116561923440716) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621465828) (lf 8781415867995595816972) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7600770206283894702214) (lf 819744752982736926) (lf 8707908131370195288106) (lf 7600770206283894702214)) (node (lf 29140480991253) (lf 376872) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 1004396186398179364) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 9002839848374808018958) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282175639) (lf 1080971125435793466) (lf 9003074071839315427408) (lf 12282175639)) (node (lf 138001528627387) (lf 1080973869248479276) (lf 138001528627387) (lf 138001528627387)) (node (lf 14564368585) (lf 6051162634893771505672) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 97867541135396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1351843) (lf 7527172381168909221904) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 954873077803057204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 6936804508817045258248) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 130857722298476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499207) (lf 3211631) (lf 7674674288259443916838) (lf 110510650499207)) (node (lf 61026184060967) (lf 900806791724892190) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 139652204838996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 9002839847275296391180) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750796) (lf 107214866432040) (lf 8560136023695180660784) (lf 10035389090457605750796)) (node (lf 34638441930803) (lf 12482723880) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 1099000915631702052) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 103364025614356) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 16107044908) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 6936615357632695353352) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 127554489745446) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 123154966773776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1117024657037197364) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 6272532573176966791180) (lf 7852630117) (lf 7852630117)) (node (lf 3227955) (lf 6936741473815424745508) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 8781415881189735350308) (lf 1106053)) (node (lf 126456052375714) (lf 711652306692849688) (lf 126456052375714) (lf 126456052375714)) (node (lf 99135754527527676485877828) (lf 8264979114614571089974) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 6493920523659648335884) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 3424627) (lf 7231970444888118886438) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 1116979577059901470) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 9372063014101892137072) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144652) (lf 8707709956493916209164) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 97316511015049) (lf 1597480) (lf 8781505959779352690736) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 1008916274136809512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 950373881725190182) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 15033983072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148511) (lf 102258474123310) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 8781289765007005958152) (lf 1827019) (lf 1827019)) (node (lf 140204578824383) (lf 101166478721066) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 872488965) (lf 3293511) (lf 9002812838871671652388) (lf 872488965)) (node (lf 57727649128485) (lf 1080947480969183256) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 9371873833230728282170) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 129751768203276) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 107212047761424) (lf 7010555475006696325162) (lf 13624500363)) (node (lf 62125695688721) (lf 8264961087021922041886) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434513) (lf 1004407179904008204) (lf 62127843434513) (lf 62127843434513)) (node (lf 110620845065368920025317422) (lf 97866064740366) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 113260637044782) (lf 9003074055346641010738) (lf 10134659219)) (node (lf 1515577) (lf 16643981352) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1062972119417978928) (lf 1777875) (lf 1777875)) (node (lf 7986896951) (lf 6936741465019331723284) (lf 7986896951) (lf 7986896951))) (node (node (lf 12684845197) (lf 954842291477217296) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866551) (lf 13422362670) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843421) (lf 6493992579054663139336) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 134152230699056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 9002866882067200196644) (lf 13221798021)) (node (lf 1053944578863022218) (lf 9150485864056349065240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820840) (lf 6789149493632830849036) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43432789811215) (lf 878301993096364056) (lf 8560136020396645777450) (lf 43432789811215)) (node (lf 1089973376620322978) (lf 136350046027806) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 14966620196) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211025) (lf 7010510423617259749390) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295441557) (lf 878304194132918326) (lf 8707800054874742849596) (lf 14295441557)) (node (lf 16711622809) (lf 954863182198259756) (lf 16711622809) (lf 16711622809)) (node (lf 6510288981) (lf 1004410481660166204) (lf 6510288981) (lf 6510288981)) (node (lf 8121131113) (lf 7010591491709087449108) (lf 8121131113) (lf 8121131113))) (node (node (lf 86441664369572064459407374) (lf 9664053264) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 1144046255204073518) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 6936741458422261956616) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408153) (lf 129754989428796) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133315338247) (lf 3539297) (lf 6936768496512700645414) (lf 40133315338247)) (node (lf 59926672416781) (lf 9372062965723380514840) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 7010555458514021908492) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 7010564485504485965872) (lf 1187857)) (node (lf 64325524332597) (lf 116553870114856) (lf 64325524332597) (lf 64325524332597)) (node (lf 8265082710607389065360) (lf 950360687451242532) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856689) (lf 8781496933888400261134) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 1144026463994478636) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272217) (lf 7674476113383164837896) (lf 15101272217) (lf 15101272217)) (node (lf 1121531562716496056) (lf 114360215797796) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 29140078370853) (lf 9371846788543219826704) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1117004865827602484) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 7231970428395444469768) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 6789149506826970382372) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 6936768495413189017636) (lf 1597573)) (node (lf 26940786663461) (lf 83566373699608) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 109963377180726) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 9002677717688710758412) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022609028) (lf 3252619) (lf 8781496947082539794470) (lf 900803498022609028)) (node (lf 34637770711055) (lf 819741997224280094) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1004399483054063624) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 8560172032700990390284) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697043081) (lf 131954482479148) (lf 8707908134668730171440) (lf 114908697043081)) (node (lf 105015777091763) (lf 954875276826345512) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 1004406082405629994) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320661) (lf 6567779561946705330196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 972878684850651272) (lf 17047249022) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823216705567) (lf 837769590141796398) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 90169080578056) (lf 2056403) (lf 2056403)) (node (lf 1148553160883421374) (lf 114360618450986) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 8560118002699601379364) (lf 2483200005)) (node (lf 31339370061833) (lf 900803493190025240) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 131953878499386) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 6272631652368769122316) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887652990688889487364) (lf 878304191582781456) (lf 9002803834970951778346) (lf 9887652990688889487364)) (node (lf 11216124826914795126824) (lf 102265185058846) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192781) (lf 1004396184921784334) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 107761669537806) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 1597486) (lf 9002857885863061717048) (lf 12013756563)) (node (lf 31339772715033) (lf 376876) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 1004407182454145074) (lf 1777815) (lf 1777815)) (node (lf 17114800375) (lf 6567833605142233874452) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832607373) (lf 79167924568080) (lf 14832607373) (lf 14832607373)) (node (lf 12819341497) (lf 13690830894) (lf 12819341497) (lf 12819341497)) (node (lf 794719) (lf 8560027915313891016712) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 127555295051826) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 8707908128071660404772) (lf 2617368583)) (node (lf 59926672416811) (lf 112160387203096) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 131954818023496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 6567806579146423091212) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113809185431691) (lf 1008913529116033048) (lf 7674701312056231444522) (lf 113809185431691)) (node (lf 33538930286643) (lf 100059182383144) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178595473) (lf 14966718512) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194641) (lf 6936768483318561112078) (lf 7584194641) (lf 7584194641))) (node (node (lf 2080579607) (lf 12215148598) (lf 8781695117560772362300) (lf 2080579607)) (node (lf 34638576115755) (lf 927843783054671916) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 1062965523153518652) (lf 6510288969) (lf 6510288969)) (node (lf 8120901689) (lf 9002857866071852417044) (lf 8120901689) (lf 8120901689))) (node (node (lf 999903581552459918) (lf 927820693310439440) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 837769590141796404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 6936768480020026228744) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 130854635290686) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 8707655927592038826022) (lf 40134926082057)) (node (lf 59927477723149) (lf 837756396002148382) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707800064226900869260) (lf 131955220676686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 6789203536828359393292) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 1144021518340046878) (lf 7674674293757002055728) (lf 26939175854089)) (node (lf 33538661720085) (lf 426024) (lf 33538661720085) (lf 33538661720085)) (node (lf 696403) (lf 1004407181514620964) (lf 696403) (lf 696403)) (node (lf 1085498367919587504) (lf 8781695092272004923406) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330428896601853558792) (lf 13423370312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610987) (lf 1144027563506122796) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 78074452492296) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 134151425392676) (lf 8523833403) (lf 8523833403))) (node (node (lf 15302172834) (lf 112159850332176) (lf 15302172834) (lf 15302172834)) (node (lf 13893181639) (lf 13825065012) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 8781496930589865377800) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 8560036937906308562980) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 8707655926492527198244) (lf 1597575)) (node (lf 31339370061863) (lf 1116976278524985368) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 136351656640566) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 96766418878476) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3219847) (lf 8560226090190170095654) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1116979577059917854) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 1044957718224109576) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307833233612) (lf 9003056020057410568204) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 936828446616682632) (lf 10939170862) (lf 7010591508201761865778) (lf 936828446616682632)) (node (lf 101717107859607) (lf 14227767336) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1062972119015325738) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136355885498580) (lf 8560027921910960783380) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1269899) (lf 83572547584016) (lf 1269899) (lf 1269899)) (node (lf 69823216607263) (lf 900822184887795758) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 103363220307976) (lf 2056347) (lf 2056347)) (node (lf 8523751521) (lf 134151828045866) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 7231970443788607258660) (lf 10000343173)) (node (lf 32438747504683) (lf 954846689523826712) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772246155) (lf 7600977402648716738632) (lf 15772246155) (lf 15772246155)) (node (lf 9076870068535266164902) (lf 6936714439023520940044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 10939924496) (lf 8707664936990316838954) (lf 13758472331)) (node (lf 32439284441139) (lf 9150503881753393463326) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750363153) (lf 1071979316391034894) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374734) (lf 6125057700878335901710) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46732801155093) (lf 116561319460916) (lf 8560145037491505184828) (lf 46732801155093)) (node (lf 66524279119913) (lf 109955995041836) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827015) (lf 1004407182856798264) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 8707655917696434176020) (lf 16577880247) (lf 16577880247))) (node (node (lf 120958896783500) (lf 1116971880478507024) (lf 120958896783500) (lf 120958896783500)) (node (lf 12752224440) (lf 1144027563506122798) (lf 12752224440) (lf 12752224440)) (node (lf 1843423) (lf 6494001586253917896712) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 104465953177656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 6494019617145101828134) (lf 13355786375)) (node (lf 33538124898317) (lf 8855446045267516456984) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 8265069198701746569292) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 7674611223571009454092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955787) (lf 107212987269150) (lf 8560172049193664806954) (lf 113810124955787)) (node (lf 33538661834789) (lf 123151745138728) (lf 33538661834789) (lf 33538661834789)) (node (lf 132506252353741) (lf 15839518828) (lf 132506252353741) (lf 132506252353741)) (node (lf 7583965233) (lf 7010591488410552565774) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893331) (lf 918841538850160698) (lf 8707800059272789360708) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 1116994970222805036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 1062972120357503038) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238745) (lf 91270471270436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 319523) (lf 9664102416) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 1008908577555300404) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 8707655911099364409352) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 129756331606096) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 8781451911086266007590) (lf 79791760605869320014209030)) (node (lf 61026184060971) (lf 1144001175226744862) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 131955623329876) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 6936804511016068513804) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 100066497314856) (lf 7010609521500759752752) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 12214255656) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728707) (lf 1062965521542905892) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 96766955749396) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988168) (lf 13691805772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150620029082) (lf 1144030862041055276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 614427) (lf 6493893499862860808200) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 101166210285606) (lf 16846315707) (lf 16846315707))) (node (node (lf 1368103) (lf 113259361976336) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 1117015860944044084) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 9002947931467330224136) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 6494019616045590200356) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 6936777502612443775012) (lf 1335443)) (node (lf 57728185999399) (lf 819738698689380376) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 7600959380553625829434) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 104463000387596) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3441023) (lf 9003056034351061729318) (lf 10403045515)) (node (lf 26941189365777) (lf 837756396002246686) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434569) (lf 950356287794053132) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 90169483231246) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936845489248239752) (lf 102265520603182) (lf 9002857882564526833714) (lf 936845489248239752)) (node (lf 9076653869361651925142) (lf 1144037459110920232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680007) (lf 950362887279837232) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 8560036929110215540756) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 86871082516496) (lf 12550660251) (lf 12550660251)) (node (lf 12819292319) (lf 1116994970222805038) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 107763951239216) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 8781496945983028166692) (lf 11074117765)) (node (lf 102266058326154) (lf 100065759117336) (lf 102266058326154) (lf 102266058326154)) (node (lf 59928820162629) (lf 112163608428616) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 8707601870102859120652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758472325) (lf 89620398571544) (lf 9002839863767970807850) (lf 13758472325)) (node (lf 92487031319405306755432466) (lf 116558836432926) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 1062972117538930708) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 7010501416418004992014) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645284720644) (lf 136350381572148) (lf 7674728343549600366652) (lf 10182981059645284720644)) (node (lf 11511308765289750364200) (lf 139646432870444) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1630359) (lf 1099000916973879352) (lf 1630359) (lf 1630359)) (node (lf 9372063017957968363702) (lf 7010564470111323176980) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960965571011592206) (lf 900799095143514128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 15033172014) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 134152767569976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 7010528451209908797478) (lf 11208417415)) (node (lf 26941055082509) (lf 9150666008041444212760) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 8855446073854818779212) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080992019110461640) (lf 9002776796880513089548) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 927820697673220230) (lf 878301993499017246) (lf 8781713122063677227050) (lf 927820697673220230)) (node (lf 64324987412517) (lf 139646432821288) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085524113) (lf 950356289404665892) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074449) (lf 7231970431693979353102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 12483584058) (lf 9003074085033454960744) (lf 10671546515)) (node (lf 103916399648939) (lf 1117002666804314156) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885013) (lf 6124949611188743929864) (lf 16711885013) (lf 16711885013)) (node (lf 1121531563521933528) (lf 101166076067876) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368227) (lf 7600959357463881646096) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 1080973869248479284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 134156257230956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110511187370119) (lf 3244399) (lf 8560118003799113007142) (lf 110511187370119)) (node (lf 34637904994319) (lf 918821190502809630) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 131956428636256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 7010609501709550452748) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750792) (lf 109964249595944) (lf 8707709976285125509168) (lf 10035389090457605750792)) (node (lf 31339772796967) (lf 1144016568389681192) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1004399485067329574) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 104463537258516) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 1080980471888609364) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504365) (lf 1144046255204073516) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810643) (lf 7010402333927667777544) (lf 1810643) (lf 1810643)) (node (lf 8523735103) (lf 129753513033766) (lf 8523735103) (lf 8523735103))) (node (node (lf 88859811120682653817520134) (lf 131951059927056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 16107044916) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 6789041407241773760524) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 7010528450110397169700) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1138821) (lf 3473719) (lf 9002776810074652622884) (lf 1138821)) (node (lf 126455045701766) (lf 711652306961285144) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135164195684672269221896) (lf 9150422830154240180278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 6567707499954620760076) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 3277173) (lf 7674692302657953431590) (lf 900799099506311300)) (node (lf 34637770743823) (lf 10603560990) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297862) (lf 139654083887216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144620) (lf 8781496932788888633356) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059465) (lf 102265520603180) (lf 9002866888664269963312) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 1117002666804314152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 1004417077253636134) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528305913909) (lf 6125057704176870785044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878684850667668) (lf 16107724912) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823216705591) (lf 123151745187886) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 9002650693891923230728) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678942) (lf 103365502009386) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 6936804524210208047140) (lf 2483101701)) (node (lf 31338833158153) (lf 1116976278525018136) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 116560715481146) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 130851279847436) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 89619861766160) (lf 7674638261661448142890) (lf 7453250302387237781643)) (node (lf 26941055115281) (lf 9371765731446508404766) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 1062972117002059788) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 101164599672846) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 123158389325870) (lf 8560136028093227171896) (lf 10403094675)) (node (lf 31339772813353) (lf 1144050653250650152) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827033) (lf 950360688390766642) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 7010528441314304147476) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684796045) (lf 1116971880478474256) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866527) (lf 927853678659469358) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 6567779555349635563528) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 101167015591986) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3473749) (lf 8560172045895129923620) (lf 1105927)) (node (lf 26941055131685) (lf 109961363914776) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 8855446071655795523656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807456308923179341512744) (lf 6936723446222775697420) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863553039) (lf 878304192119652376) (lf 8707709972986590625834) (lf 43433863553039)) (node (lf 1089971177395601554) (lf 139648580960286) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 14161362986) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584210993) (lf 6936741461720796839950) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108257235077) (lf 900827140072210486) (lf 8781587031169715273788) (lf 117108257235077)) (node (lf 136351858475160) (lf 1008906378532012076) (lf 136351858475160) (lf 136351858475160)) (node (lf 5973385289) (lf 1004417078730031164) (lf 5973385289) (lf 5973385289)) (node (lf 8121131065) (lf 8707691946493453205524) (lf 8121131065) (lf 8121131065))) (node (node (lf 105014031999119) (lf 1143993478645399568) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 16643981358) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 7010528434717234380808) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424537) (lf 130854501072956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 7010555472807673069606) (lf 22541666230281)) (node (lf 33538124849165) (lf 139648178307096) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629901) (lf 116562057658446) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 8560081960708442816524) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 1080971123556745246) (lf 8707664940288851722288) (lf 9346855575561)) (node (lf 31339638464533) (lf 123151745187880) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906966672) (lf 1004403882979688484) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 7674728318260832927758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6715326495144419672198) (lf 1008916280780783688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 1080977167783411756) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 8559919828922833928200) (lf 16711885001) (lf 16711885001)) (node (lf 1121530463204868280) (lf 127554355527716) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88255274414891845003001860) (lf 7600977371862391160848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 13690830900) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 7674692286165279014920) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 6936723459416915230756) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 7010555471708161441828) (lf 1138823)) (node (lf 31338833174565) (lf 819738698689347608) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 123157516910646) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 90169349013516) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3375481) (lf 9002857875967457067046) (lf 1138699)) (node (lf 61027123585063) (lf 837756396002197534) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 1004403881100640264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302051044) (lf 9002893890470824935436) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 114910844559501) (lf 1335340) (lf 9003056039848619868208) (lf 114910844559501)) (node (lf 101717107957927) (lf 13690830888) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 1004407181917274154) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 6789140490831622602772) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959676955) (lf 684626311284719632) (lf 3959676955) (lf 3959676955)) (node (lf 34638307647519) (lf 1116992771199516718) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 93467615510536) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 127554758180906) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 8707691955289546227748) (lf 4630683653)) (node (lf 57728186064937) (lf 10200924184) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 9372026955618059157562) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 6493992581253686394892) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270128132100) (lf 900827137522073616) (lf 6789203553321033809962) (lf 9887797121270128132100)) (node (lf 11216124826914795094032) (lf 9371783745845017919518) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750395921) (lf 950362884998135822) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 129751902421006) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 139651063988270) (lf 8560172056890246201400) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 139646432821292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 1062972119552196658) (lf 1728711) (lf 1728711)) (node (lf 16712130791) (lf 6789194534027151147028) (lf 16712130791) (lf 16712130791))) (node (node (lf 103364428988556) (lf 819734300642869264) (lf 103364428988556) (lf 103364428988556)) (node (lf 12819341489) (lf 1144026463994478638) (lf 12819341489) (lf 12819341489)) (node (lf 778319) (lf 8707601867903835865096) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 129754318340146) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9003056033251550101540) (lf 9597689991)) (node (lf 33538124898341) (lf 113259898847256) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323595) (lf 136352864600136) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803303) (lf 6789167508031340363788) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87420906365063) (lf 1080971123154092056) (lf 8560145027595900534826) (lf 87420906365063)) (node (lf 31339638579237) (lf 102258474074152) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556937) (lf 14161428530) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584161873) (lf 7010555459613533536270) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691192343) (lf 13087719478) (lf 9003056046445689634876) (lf 3691192343)) (node (lf 34638576050203) (lf 954865381221548076) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 1062972120223285308) (lf 8120967257) (lf 8120967257)) (node (lf 113643491687329514818043960) (lf 9002866873271107174420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 999903581552427150) (lf 1008885487811067920) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115943859833552900) (lf 1008906378532012084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 7010555456314998652936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 6789203551122010554406) (lf 79791760533807327459983364)) (node (lf 26941189349415) (lf 900806791724859422) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 136353267253326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 6936777489418304241676) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 10939121704) (lf 8560118009296671146032) (lf 44531361898505)) (node (lf 64325524299813) (lf 139646432870440) (lf 64325524299813) (lf 64325524299813)) (node (lf 942163) (lf 950373881590972452) (lf 942163) (lf 942163)) (node (lf 1085498367919390896) (lf 90169885884436) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330573011789929414664) (lf 1144024269602144328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 1080980466318344236) (lf 102816351084699) (lf 102816351084699)) (node (lf 761883) (lf 6051171642093026263048) (lf 761883) (lf 761883)) (node (lf 17114816755) (lf 93469628776486) (lf 17114816755) (lf 17114816755))) (node (node (lf 125355399856260) (lf 8265069165716397735952) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503794375) (lf 1117009263874179124) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 9002857859474782650376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 8707610890496253411364) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 8781442902787499622436) (lf 1204363)) (node (lf 26940786663433) (lf 10200875032) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 9372062982216054931510) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 97865930522636) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3416479) (lf 8707800042780114944038) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 10603577374) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 950349690724188172) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957302001868) (lf 8781713105571002810380) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 7674638247921714299016) (lf 13086654510) (lf 8560118010396182773810) (lf 7674638247921714299016)) (node (lf 105015642841255) (lf 1080987063388209192) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 1071979318270083114) (lf 729171) (lf 729171)) (node (lf 1117027414004498644) (lf 8707601874500905631764) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1532059) (lf 711647908914774032) (lf 1532059) (lf 1532059)) (node (lf 12819325111) (lf 918836583665713198) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956932425629850) (lf 107761266884616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121098337) (lf 101166881374256) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 7674692301558441803812) (lf 11074084997)) (node (lf 25841543503883) (lf 1116976278525083672) (lf 25841543503883) (lf 25841543503883)) (node (lf 8634004080183119200394) (lf 7822338331533634011208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 7010501415318493364236) (lf 1908841) (lf 1908841))) (node (node (lf 9731940485) (lf 13087408144) (lf 9002812842170206535722) (lf 9731940485)) (node (lf 63225610002451) (lf 112160789856286) (lf 63225610002451) (lf 63225610002451)) (node (lf 62127843385361) (lf 14161182740) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788341966) (lf 6272631653468280750094) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10182836929063844724740) (lf 123156241842228) (lf 8707718990081450033212) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 123151745187884) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023647) (lf 1044957721445335096) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 9002803822876323872788) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282450497676) (lf 9664036880) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12752224432) (lf 14227767342) (lf 12752224432) (lf 12752224432)) (node (lf 1827023) (lf 6789149491433807593480) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 107764488110136) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 6567806593440074252326) (lf 10134610055)) (node (lf 59927477723179) (lf 9150593950447406153752) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 8855365009061525962828) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803273) (lf 8560054939110678544396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955783) (lf 107212987285534) (lf 8707800044979138199594) (lf 113810124955783)) (node (lf 33538661834773) (lf 131948911902760) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556881) (lf 1004393987374891044) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 7674674275065304383502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671562903) (lf 954870335869190202) (lf 8707908145663846449220) (lf 10671562903)) (node (lf 105016045559987) (lf 12482723884) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901657) (lf 1071979319612260414) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238713) (lf 93469494558756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 352291) (lf 100065222246416) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 12482723892) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 6936777487219280986120) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 129757942218856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014209028) (lf 3309933) (lf 6936804525309719674918) (lf 79791760605869320014209028)) (node (lf 34637904994343) (lf 86864908615710) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028331806735) (lf 136353669906516) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 8560117989505461846028) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 107214597963816) (lf 7231970450385677025328) (lf 44533509398541)) (node (lf 93091568025198314593222676) (lf 1144014369366392872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1990867) (lf 1062972118612672548) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 97866467393556) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560971784) (lf 1144026468625399884) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150619963546) (lf 15033172012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007643) (lf 6567680476157833232392) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 103365233573926) (lf 16846250171) (lf 16846250171))) (node (node (lf 30239724216359) (lf 116557896908816) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503777927) (lf 15033172020) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 78074720927756) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 6567806592340562624548) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 7010564478907416199204) (lf 1597587)) (node (lf 57727112241161) (lf 837753097467297816) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 109963645616186) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3473791) (lf 6567833617236861780010) (lf 11476787339)) (node (lf 62125695688749) (lf 918821190502875166) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523123217) (lf 1004399483322499084) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856700463) (lf 91268994875406) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 107214866432046) (lf 9002866889763781591090) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1117024657037197352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 1004406082808283184) (lf 581655) (lf 581655)) (node (lf 8121147507) (lf 6494019607249497178132) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627467) (lf 79167924535312) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 12482723886) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 134149546344456) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 127555160834096) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 9002857874867945439268) (lf 13221601413)) (node (lf 128655344099490) (lf 7379535382582227583000) (lf 128655344099490) (lf 128655344099490)) (node (lf 44535388872717) (lf 8265069196502723313736) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 8781388846397831544844) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918813498284261508) (lf 107212584615960) (lf 7010609518202224869418) (lf 918813498284261508)) (node (lf 102816619585683) (lf 123155906297886) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 11006533668) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211053) (lf 8707601871202370748430) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268876947) (lf 1335348) (lf 8707746011679214305340) (lf 10268876947)) (node (lf 12416639129) (lf 900819985864507436) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 950363987596787772) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 8707664924895688933396) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 918813493921431568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1144037459110920238) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 8707610875103090622472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293461) (lf 107764756545596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 9002776811174164250662) (lf 13356032135)) (node (lf 59926672416805) (lf 131951596797976) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301325) (lf 131955086458956) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020816129425608) (lf 6567833600744187363340) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927828394321764490) (lf 878304192522305566) (lf 9003074050948594499626) (lf 927828394321764490)) (node (lf 64324987412501) (lf 109955995041832) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178546321) (lf 1004399484933111844) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074417) (lf 7674692289463813898254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 13422362668) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 6272523563778688778248) (lf 14564368537) (lf 14564368537)) (node (lf 1121531563521933496) (lf 103365099356196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1400995) (lf 7822320286348798918672) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 1117002666804314164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 8707691939896383438856) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 6272640672762163413028) (lf 3260709) (lf 3260709)))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 8707691956389057855526) (lf 84122371432581)) (node (lf 61026184060943) (lf 927828389891768350) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 136354475212896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 7231970430594467725324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605734408) (lf 123158389325864) (lf 8781496952580097933360) (lf 10035389090457605734408)) (node (lf 34638441930791) (lf 918844280247222312) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 1004403883113906214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007061) (lf 14228676692) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548475) (lf 16643981356) (lf 1548475) (lf 1548475)) (node (lf 1810635) (lf 7231763262812585050120) (lf 1810635) (lf 1810635)) (node (lf 69826975227967) (lf 130853024677926) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 88859811120685952352403462) (lf 136349106503696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 16643981364) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 6936615359831718608908) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 7674611236765148987428) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p29709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15942e252138b52484a425c89b1096148a930c7330e6e17ba92fc5b924460e8429f87889acb13cc6b2525d8b6a136c2b085c0a4b70b547ae5259913e20f6441883ca4af01a40ba516b8e460cac8b5525589c2171a922c3a10b761dcc9228788a4a7064490f52518c561972927c09700414936266848ca4971cc43b052498b4613542e0516d8b7645b2923c54d096a16fa922c5370a7e45b61cc916c8fb3205c3ec52439f663f241748f5e8b87168c26b85c2900b2244402524182e2217e42f87c791221f1a91fc72f0e5617ba91ec6ad090d48ee2dc83a10f1216540e552218b5a063c2df885b113605341c49220a44716e41d091668f9f488c3e752398aa216b40c7808d037d48de3b8876f0bdd48d627b876f0e051efe27987bea4670a2c87f451189e6169c288450d89e614421e8c3d10a1948c605d85ab098610ac235522f8c0e1a3a916c4f30a1948ae33686d723810b0e09482c2811b45c40b8408b8116001404651fd8ca647f2445c6250c0e222a914c6a70d5617ba913c56b030d48961948308a447226c42d52218f9e06fa90fc5bb073a058c0e551fb8ad647ea331c1610cc548760cd80cb039148162a584ed2409202e40b880aa4371cc490cc5670cae1d9290bc6730481226644d8898a42b06742dd916d06ea05740b182c6a42705140d952118746058c8b6520f8cae1bc21d2c3a523cd48360a1813f004146362da85a52319482e2058845908a482644b8828a40f15ac1a291fea40b140c0b887c5908a225c3e252038ee61cb4900c5b907361e228ffc157030d47f639685b90c9e17bc3b886a70f0d47ee0ad8186a3f313cc38791830bdd1f5e43187d6a3ef056c39c831ca3eb15743b051f38aa216fa8f8c19b039547be2ad85a90a1d47b62d383d10a1d467604c919ca3d718cc3188540a3d319e435851e78ee61ce43c451e5a38a1bf400f85ee841307743198208825b178c2f3812d0591478e2f385db00a6081a3e5c8630f954786303865aa3b7077c8ed51df8efa1b0c35151dd8ce6476e04c8242a3b3183c34a51d78146165a8eac673047d474e2b38540a3a31b94303862b0cb51fa60f087e8a39f078416151cd8c5646828e5c6250d6147260a585a90369471e04f8240a38b078437e82c6a387078438082c69043216441051c18c0e1a328dfc1e10baa0b1a8dec5d50bc61a528ddc45708ce165a231c60f0e261c643ac85a90a1e165c23186710d2946e622a8596a36f189c2f751b5877a13f41e651b1861e07848d88203061e46ce0f08011058d46c618781e10bba08128c2c6090cb9222e36b865c8413017c10447a5808646123b3c7a511151d7e3af852b0ecd46be336868ea2c31dec3514889873e1ac23ccc799000521d6309868e8fef223443a42af8fee0aba443d1ad0d290f8e1e0846507c51fee1de860109fa0f3a3fcc1db22c1118e23184530b2d1f3644987f88f4f1e9c3e647a38b2211ba385c70b02761e8c44441f183b6184c0f847f18ff622343f847a187820f8a3cdc6250cb904e609086f703b2206440f879b0f421fe43de888705761c24198813883d7076c01e81ea848b080c102800f0bb6091234bc1db0d2d1fa609480ae8fcb224c3f241ed83b6185c0f6479f8f3e1fa28d6c66f0ce2165a8d5c1ab0b2d0ab615687f78fca224c3fb42018bde008410085ef00421cec0b283208fdf22543f751a9800a001c10385db04810ae609082b8a34f065c1ba41f383b607ca8d2c1db03d937d61e080450c320f7a6f9c5e30d1d37c61e080450c320f823dfc55d0a251e8e3d187be8fdb076c30681ec88e7224c3f6446d88e615fc2364dc9a30206da3d7c8590f5d362e2ad8d658b5214423d6c88d103902be37e82c88123076c0f78df1234607b40208d8b007a35940118007077a076c2e985f10c26185c6f98df5088a13f41e7881d0f3e1eb41208dc90122096405751a383b607aa0f7c1db008a18640f747dd90ea22343ee51a180b2081a8cfc67d014a090a434c79f10d2173a8cec67904811a5e16182c5001217540f946938d26174c34b519b83ae013414181faa333176c34651978f62456644d87ce81c3164c23540df81be003c0704dcf83c2064c0cb82c89b8312a431d91589b77012c31081fa95932b2431f8b5c98971b3c2018c4a9b6736ec6d98dc104ee371a6ddcdcf1b7609c46da4dcf850209bc6e751958a4e14940ca9193814a165a13ed19304fa371c1398d7c84fb09f41388d72a327373c6ba82871b81464633686b8905b220c4164663819e462a330c6630ba219826d6c219041a36b28c7c5b5231b158c2e2518b832207228bdc5b722f5329633c86b29947328c6528540a31319ec12051878eee1dd42f7442783360082210c4270a5210828c2c3c10a1618541f151838cee19d42cb518183260654010464d8ad2062a325c8971089172e32685cb0c9545fe0cd80a6889310a4224517d8b6e0fb421584bd091145ee1f6848ca2f31dcc3c544cf8b6a133c2d185c0a2ef10ac23451758ee61c0416446b78cf2091235ac6b70bb61ad28b9c17522e31f3c44d87c2a2df0d0c1b9c56b0315063611e8241032e19ec33e859683070634296818286c70d8c051824286e30dcc2ca8370a2db06740e5516b856a0c228b4c14f026a05ca8b3c191039545960a881be812f025c04d8596a2c7179c2e99161808207ca8afc129058d) (q (ReplayFast.packedGroup 6 0x4aa2987c03f07bd05be0a680c502de4bc63e392f081af035c8c5530d812a02fa985c5a503694c2629f81caa60f0f9c06292f110561022982c5610b894c0e2c88470a603031444043a7874e4bfe3b98788a5fb1e243c383810d32070c23e92fb907a1f523e2c469007e0f820b6c7c502d94be604b80be905b148c4168408a5ef10c43548486a5eb1ddc8e3525d8b4a4972979c0350109102e2058845908a13fa975c0b525d54bc63e9883b11014bbe01980bf001e0212976c3ed09114bae217846aa5d300e41ee52e78c1e1a3a972c42d0b2d22360b2888ca5c745640de52738b5602ec93952e18792140422392df906a211a956c59f07924ab428052c3816e06e2959c5a524e54a462d285c4a49b057401052478ac2172291ec61507bd1c6e21584868e2b1c6c2ea8714a443158c2e451f98b4a171a8f9c57508f547960ae812ea307460c35951df8e721e228eac60b07bd11e62148478a35314ec3b251698d3611e26ddc3ed083936b62d085c491370cb48f94897806a00e4287489580aa1502449c3d52459224630786110eba14ec20e488d82be0082442c44708f220dc41748838e1a47e2440c5af258504e61698138831b077c0c6487f8e4e4a4243cc551244121ce0f091e490d7187c8ef48678a9645a2431c2f125652166262923c90af16dc92648558b5a491a122c1df0489205e0ef91d48573085c6d641d983b20ae23c0c21f1b750f3e0ef91a8847f077411f41c18b66070215dc1d905750af60ec82bc83f707540fd41ff83aa07fa11dc1d704750f2e1de83ca879b0ef41e641e9877a0f3a0e9c1d303d111ee2d7847a8a0713b428144ff89da13fa0e2c5b3038906f62d981bc838716cc0e145b18b621e02240c5af090111fe2d7847e88f316bc23c447d8b5e11f20f3c1d303cd1ffe40b87fe8f73218c3dc4003911a000a40dc89510351f6e44a87da906b220c41a47b591061ed237cc8910df120964488824909b225c4264831912e20c23fec8970ff9048e44d81228fe7226c3f94815902a2202429c81510e5208e40a882287d721641f547a990b21ea2407c87f101d1ef643f87bc8b9f224c2e7479991261e62428c89310f11be644286f88b9f219c2e7484f90d6173a2bcc8570af1213642a85788a4721442914825909e148a3dcc8530a451e76426852287d720941f541238f72048a001c79d000507f60ea81fca5bb05440dfc5b3037d4b6e2a885bf8b5a16fa96cc36723ce178c11e92d7802e0b221e8c55b0b4e0f4296ac19125a7055c0e545c38b6a170a952c56b25494a9e2b492a6a3e316ec8f851fb868647ea161c1e1058547be27991ee8ff700bc3fd51c783be471a8d0c1dd234146760ef919c8cc716ec331518b8b76462a057c1e1015d46260ef9188a2f316e48bc517583c245d235bc1df0d6d0f6e1e083da87c30f041f0470389ee1c0a1b1c1df06c504be27c812e84170774105423d83be08f22e3c5b50b8d17162da85c48b8316d42e0420783ba081a102c1dd0409080e0ee82028a2b13cc28a450f89e6143a289c4f30a2510de1e2843687bb0f041ee43df87820f7a244c5b7091117262da85c887f30f0c1fc51e783be08fa121c1df048509060ef8240891716dc24544878b6e121a246c5b70919123e2db848e8f1f16e43c747878b721e1a3c5c5b90f150b260f082c88597078416542c783c20b1a162c1e10589457e0f0915ea2df056c8b741cf8b76073a0e4c5bb0391072e2dd81ca839b16ec0e647898b721e223c6c5b90f190e8e1d191e6a46b1ccc91a51dd83be47728e6c1dd2399467e0ef919e899f158426752d1816e02c4967c021241a05540c252cd8b4a49562da9254a59700e423552c9817606d20e8c5bb03a1459e2dd9166a58f16ec33180b1020200840ae918aa58b16ac05d81b0a58706f42ba847aa58300440a551f3829e15442d6817510be47ca95fc42b08dd48e60a69238a57b00cc0415205826a481295dc5a9016e05240d852b98b5206cc0da814902824ade0588020a56b16dc1f68540a5670bac1799026a56320443e8521d8b76487240ec40f0a811fde3fb881ca49316d4924520987ce1124203920910614abe306865ca55b211420240cf8196033c01052ab8b4612fc23452a98b6605340df482b912220aa953c15701020612952c73106861d9205cc0b9004114062768500a40b1c1c9024b5b8c7a19045ad52a387ce10223fac8830fea0a5a950c73106861d8294fc72d0ec14a761e48404a5371f4c402830aa533181c2f74171829a05c294bc08109be046a94ac06702e90e962dc83a4a2cb16cc1c79164a47b0fb491e52938a7a061290bc82d0f911ede40b87b6906f226c41b4a2180ce01ac510417783be485a0b6c1770a3605b2948c391250536ce0368db2a51f1d7491a91fc87a313cc1e851ed89e647b2946c6410aa601ac1f3849f08114a2e29692898a7e1d82943c72f0c9e1d72942c5b90e5a1e22941c1f7061545ee262917aa503220c3fa51e78b76058c0ce81d086370e5c2da91e686330c6429f831aa4ff0534902527d828a49ee0ad855f030d49e62c0858306e948462dd9210a4c716d493152778906037a93ac0810c9949ce8c081b0a4e302ec08e526f80fe01e4010526d85620eea6c5c4f31b1549ae2b481869023225c408526989da0f2427f5267806602fa400c89b100149962d285bb24c7) (ReplayFast.packedGroup 6 0x1b242f9868492f325e4a2c8969095a258aa2cc4b3094e25ca4bcc98112ce12744bc485d8a8a2172a2bc74b1ce951563db8864a72b15149ca54539c26093c707545184d63fea545c38507062a2a3ffcfe520fe4d9472242f790921ffc17b5441846a5102a27d00720a6093480c544d9c82414c1329018a8972e1c11a8bd4a89319e48f3544784a63c0aa22c21f1fc1510e1c181f71ef1510614d8ff4a6533ed41678f60a2d7063c8b58385265142d685a944104a609447385441a046096471850b5a16a3fdc1358e4ca87f50fca2090e7048e408aa20c24d04a64022a1fd0b5213e097c7fb50e5a1ca09c41409060a1cb43941379070a87b0794a1dc3272035448e891943b204a0bac786543b85d20b9c7a05123a2363ce4179901aa22f50ec8918747222d50ee3a58745223550e6a1c8e31048e397aa1cc25104964022a1bce4d213e09747fb54358c264692994c80310220d4297ac62f2651189e313873c86eb06741ba837125ea0732a19c043004150c623e942f8ada16faa01c1912576198c06783ad280550b61d080cea85721c4323542980821452a13c041008a143aa12c5df0bca1acaa11c5a9245950862ce8be6a83f2f9c3418b3aa83b16a49e445738faa20f43e985b3018a0f9c412857308f5506e0cb81b4a8331bf4a0bc60f0e25505616287010dfe1e22a09c7130c2a143aa08c5810b060ddaa07c53d02c21224a06c433004147b62ad91eca817156c2125409848219e433986ee9eff09e47bf5407807600fc28752c38b5205249615405832206d2067d3eb019d500e8c092b8819f033c213d3eb039e07340b08426a80349843c641b98b52459c9f581910a5a05840e681b10a1e025401f8020835f06bc2c181b8a7ff025406e527189a649c29fec37f076d48063b99200a58f02dc96353fb81961ada419c3c907ce166c41953f9833a07329fbc52d0a7a108a068c3f501a212229fac79314cd4fce2f18716a56f02dc95b53f189be04728f2c19923c94fbe1c2815122d6063c40487d703894fb60ae916ca7d705748b3480b901645aa52ec79514b94fa612e826b1e694f9e323807127cb1ea44384a61858e0dd252dc7930f2e298252aca5b0f2229529f1d16b279e4b72926c161249945a6254842907ce45a226bc5a309ad4f862a4855314854f7e3508eb0a7bb4c242e293db8a5614b491d53d9a7b2280a984c5830b020e8498493d6a7b31e444fe53d787421e22419c44925be20cc9eac82b0e8a10129cdc5a327354f4e2b084dd0b9120b62d783e71059135e26b85c6a2d705448b553d1832610dc2cb53cf8fae20229e6c0c927134e240e253cb832606ca9e4c19706fe06ca8b5c38522d505be1f3816ea78f39ac12890aca78b16043c453c398661e4c61452c1a5824f149e190a304ce392a9e2c24704ba096c72853c3849e094473152c1a582403471782551fe94b069608e2d04c23fea9e0c24704be096c86353bf849e094c87e52c18496092471a4e5d848e097472e4c17824a059a603c00525812e760208aa38c2e07ca546cb9d151a0e541c58aa2951b2a341c68b8c973b2abc1c38393151d2e3e5ce8c07182e0e2c5c74b9d955e2e741c28a94955f0e3c1c18391155d4ef60038017029549fe2cd927e811b053404692a8a777010c3d052e18b3e10a495686c925c105be034816ea773167c28153b7882e10342a053b58c52189c2a053a58b36140a9d1c7450b954e7e9d2939f05b24e8a405c80b10914ece2dd85b907554e967e493a51f6114061e48500a7631c1c4ea53af8dfe457a9d6c6fd22bd4eae501879313f54ea61ba918906e14e9e0038240a74b0b547b653a385de3d6a9cfd39f1f514e8626485c6a73f0b747af539d8076052a9cdc4d50b8d4e663838a52a72f37dc6b680f31d4547be1f684c508490f4e1e9814923dd486e1a0921aa72b1f3c9bd4a79866229e29c9c5670cae10729c8c0070109492e1a0924aa71f151c970538d854a03f243ac67310e94e2e9b48b76a7134bec23f529586724a529c3c09904814e1640087c2a7071304245538180a64af29bfc3c50b2d4df65bb8b810f262dfa9b6c39526d94dee2cd85bea6f31ab424353778d5a1e329bac625246d4dce1a093718f121e3494f87650ee21dbc31286090bdd4dbe1c7936d8186070a9b5d2370f0d4da63cb8b7ea6cf0e240e053658c264d8e01e81f2a6c3183c9afc66d0bdd213e427882107954d7639c86af26a937260038dc8a6b71dcc1ba4dc98b5602d46e45313818a4c4c23e5359818a06f29abc5ab0b2d4d561cf92370f114c460c79310a6a7019c44d53518c220f7a96fc59f08924b7c27f5315a62a06f29a7c5dd0e254d3630a83daa69710bc2385349a30200849a3c0b503614d1637d8712a687056404353418ee61e3a99fc15b03154cf61f68486a67705640c253398102060a99bc52b0a7e061299ac03f07b94cce29f8186a66318541f0532f818a070223cc3e708f14cb602183e0a6570f84308846ea653016410553278e923eea992c5ab230206ca980c3e7260145de2609176a6471cb43b2532182ae4874331920ca63f1cb43c3470385821c0a98ec6190f414c6e29f818aa63320f4430531782ae062a42ec5030c9621742df53158a3e11ea96ec385031e4b72967c159259d4c4e2ba81bc9b5b15646d643a98752072a905c3c90b3e482c2805311871a))) (q (q (ReplayFast.packedGroup 6 0x4e4a746ce8f0e8a3a32a62ce611cf209347275393878a0f0c9bc52419b42374c809821120d53ce61e083c3272510cea6287950bde10cc35d83c1001a007c3d7898d2482488c984925f24a606442968157279225048ba894f036206cc28788d112be0ad419491db12fe04d479c81f312221a3c1d9943ea48316e41e0801f13161cb490182c924824e562ae85a90a1d4906475894112fe1c642a2859b272a15ac2b388d112da04d40a684b310ba4dec77b82d324814e569ca94cea9a3157428754cf89ea007c1e180150a821d841a281668f5f1e543d754cd8ad613d41e1873102b615023d7c5ef001a007c4c5898d0f5e1c640a58f73868a15ac94f47af8bde007c90182c90b721cb41e084f5078615742d481450a8248b47b98341073e1ebc18c4f7391a2480c4af872d1282003400f8015129e059c15a8329074206447d3878d039a1d5c97a81f31ee62412a65c345244d4e561a08760837f4e540df4ea5818a3a92a64cef705ba3bbaa63d203073e0b2aa1dc2b5287553164c285eea9870a7c85544338f2e2612066c0cd08661222a3dd47b0d1a19bc3c354ab8996171aa2ec4c51b7534962d0850e86a7142c1f0435186a615dc1a84d1f8c4a19d42f74d0d8b4a498a595c0c7132d26b64d68b2b018626ca4d6c0c9018a26b267fc09f19e719e41204c0b981633cc686825b19b533ce1248cfe9817347c66f824f1a152f06a558d1e97731e445bd4aaf800a003c05f4aa799e62a9c12d82691a492a9e66f826319ed0f8e01f861107c52a362db85b528b91be62dc85bb151a1be45538aaf0712302a5c9cb9317822eec3c88bb897831e4c3ca8bc0925724ac49685ee9aaf0a2c6ab4aa78b7216ec37c8aaf151a2a9aa5ec23d23ce001ca5e4ca78b6e16ec0618ca1818e2aea647cc8f194232641348ca6996b32d459454c1813205da668ccd119aa09a466247818cfe17ba0eac1d50f0152fe6498ceb0422340a9c0c10b270134de2ed82409a13077c12185e5004133fe1238cea99e7353c68f825f19d5335e67f8cd719e6083c6844cd7843a08a466b4cff99fe34dc1098ce6a97b174c0f94ccd999a3312a5dc099047933366668247199152e630693629aab331466a825f1999328e67685350a6e14e42938d551945345668a8c9b04a6329a68ac25104d63452a5bcc9919b6096467b54b59a36099469c54b38c560812a58c18f255152be30694ad806e07ca647d4ad04d6099c6a74c8b9916339c647822b1a6d52b6675826d19ed35561358d54a957324c1118ceaa7874f0c61847f1931a1e4c4c240ad815a074a0ecc7f103b152a60628ca899fb52a468d8cdf041e33f2a54d4a919ae088467f54a9842a083467354a78dee048415d53ab8c56014c1054c95a75627fa5e4c62f04092f163c98bc697272f245e28797177d2a6602c82028df316e42dd8a8d15321be45c94c8b991608cc1138cf2991732541148c8aa94b00d40434c8d8c561eba183c307294e529468d820f044e3232a53c30719be339c10a822d19ae527c64554a5841a08841118cff293e323a646c30719fa527c64654a380a6081aa50c0530405527e0298d178c56081a65acb250f262c6a538c0c7018629c2656ccb5195a0a4c68b4cb585120a1c65a40ad815a1f823d7c207002a17ba056c7af01595276029949b8c5e081aa4cc04b03f92e66026829117311a1e33386bf0d0d1be61c28ba08af31be42bc4a69959e2b741c68a689733188c0fd4a8d8b7216ec5464a8f8b6e16ec5478b99018a26eaa4bc09501b552563c98c7ca927027c35b537b8a8a4deaa48c647291f214c3f5548d8c5e4682183c3071a6e346c1128ce6a91715ac3b24d2185c60b9c81f4307860e34841148cde860f08841178cf2860b0c1c2908304a913159c2b58088982f05e460b548780be016424454858ce6471a2e1c5650b85520e1f3849b08f551f62b28186987751f461d849b18ad520617382d1201151fea3f82e705a2408aa3fd02f05b6446261ac4ad186930e624b849d187130d625084b3186951f624a84a7188151ee336868ca8f31054305803907c1049e303860f0eb90276093809d00411f3e28c851f0b7e1f3c0df547782c60e740e754758abe01fc0a38184a8e705142d4855f0a1e143430a92bb03624b1405883df01024b3c0c254719cc6403413590fca8df00e4305841507bd511633990e58c261a4283cc1f7072241e2859c33506560cdc507509f828a143a82bc1df03ba078487290b320ae09dc84f4db585620eda419c4a710652b7e574863b15bd36866da8225043208c46d04db5a88a08ac1098db4a88b51146d2546da032099c73550a9a152431481c824721f542a6854824904b64002854d013049e42a2a35d46b20723a0c12e90faa8d751ac733825b1c7551ae1338261202551a66cd8f7b04223d9a564cacb16b62b245bc4fad806a02227b9cf5b1ee6084c7d64e6f89121aca726d4691cde42c41338e4c9cdf093c1288e6ea8d33fdc80e82551c61519ea33903704a23a02a33c255049e38e272ad0c31caa099c7ff5451a8ce514472882531c69514612c9450a8cf3a1481d8251218d5196a32825504ce400aa32ce59049e38f2a31c103021e1222a30c21304324032a2fc6d723c1517623084e6a1eb4294807824f21e9516ea2d945d2082098c819545d84b6097c89b545ba01e440c13490f4a8b3) (ReplayFast.packedGroup 6 0xc6439a82c8942702049f84991942601ac4c8555d872a3aaaaadc04526394cd61ee9335008606ba6eed12f25d23772aacc33706622f42aabc2a91f4155562e985db0cb5554e02081f0a98708d434194c2aaa3025406c554f8ba617543bc554d82520b22aa5c203040a01748f55549840e017418e55478826225c1ef55458342165a615c557029a05ca608c0a5048515b68cf8596889b19cc121444b889615b42264c05980a0e341c28c10980b30ac1c98c04aa030e6ca8085c4aa87018c15c51d58d7618f456f441188224752aa0c37706f20e5c8af553f832e1dcc1bb553d8a5614b418e553b8df61de2a9cc5d30bc61c4aa9bc04f010554d61cf91deaa6754bc7dd55318c2e4d8aa97cf0302d636720afc3190642057c164552da8224f22a95c2a9221954a61678f3eaa4f1ce43c655258a4e165aa91c5b9233e02642cb87710485548630786110a29547e1cb8db4aa3b0dfc1cd8db4aa37026405f551985620ee2a8bc1ef08412efe5df838d072a2e6a5dfcc2b07122efaa8ac4cd091537d62d48d8b1be9544e2d48596aa230e7c1db4d65a8263592a87c39b076d50ae30c9362877f0efca15550d873645e2a85c38929615426606806913ad4e669cc8a38a77304d438393b8aa0f0e6c1da54f5a9ea436aa82c5910f0d4a9e99092a6aa0706448b381cd012a0492a80c52b25fd4eee30893baa9ff014c04343ed8916123c1f684ea9beb37d428a54eba9da4b4224bc55f29d50fc61f88496a2b7001400380d8a2ab10a406281bd25f611ea7a8d15b1ea213f48aa52058b3e4812a7ec14102920082a7dc683185953e604c8020a73b06cc9ce81b4a9ef405427890aa9d973b8c75f824f1d9553d685d874921bd53ce1e184f50a814f4600b84f927a153c68f086072331513e489855f247a53aa967c52d259d4ccea279293a526097c12390dea527444412990ac85ef0bdc9dc513b8ba6176c32f412f82aa04ba899c5250a66061a7a5c52b2665382e2c08595036138167058e0304be3812798c2c9063d27be87b910109fa3cc2422cf4b226613f489d44b18a524a4a24bc425083e182c3d04405809e00cc0434077896212b424b89ee80eb2114202400180ea000403b5475895218ec90548dd922653aca3a923c91b7236c46e8020a9df23a44758020a9db056403e8184a9d705146b253f38ba64fca263c4c725d9170629485c0a9cf04d495645018b2607220b0c59f0a0104960b08125004132360ee8c8ca2d70ad48b553bf813e08f294ac5572529482e2a3920aa55b151c95648918c0e22429b7c6730d2130ee61a8c3a9873128461c485d8b362172690c2eb1a4113c612393be87d705449b7412389e2048a1dfc3bf07d5219e1948866a29316e48a454ab8b4a52aa1a9c61506a5517e312945e982f014460b54e5806e468a9f0c55727c14bae2d592ea8753058c1d448598b722162a3ec15722d934962ac8d24a81b0cfc0ad947c891b123424583f52819537e39b8733246e48a43c54885885222129c6c0692719520e0ab818b243a49ba964c3c10bd2175c2d494dea2a710a4a41514989ea0f0c2b5872d0a81260e1c2838912351ebe2f285e90bda177c2eb84330f26262226ec3c1122617a42eb87190f5e260c26e928893070dfc93683c1122617a42eb871913061eba88bc5ab25914426a73910905ca0bbc8175109a252454c174903a8f5f20cc68683c1122617a42eb8719001a0f142f2801f0786006c0f994e529da0ac412094eb22120b1c3d7819706f216040da810b021e518ca6c898b12f2445c955914920960b544a05109a9d60ed41e089130bd2175c38c815b072e442426e852b030d53ae2ef801529da081c2f4801f06fe0ebc164831929d553b61e089130bd2175c38c801f0bbe00541dd837f05921374a75815b030e081c295831ea9d70f0448985e90bae1c643d754e9922225d43418986a9cf44c482982e122a54aae9558940a9cb177c2eb865f1b42196a955c70712fd4a262b59288a21317a400f82c90bbe00543d78207063d1ebe4a084dd0bae00340f985e9003e0b24891894f056a257a26ec3c1122613748c688330f5d260e2b585df0bae1d7c3b0853f24ea19723d7c56b068a1cfc09885e50bd217b42ef85d712fe26142a289750f5e1d7c3b089870c6e195c29f896d0316129c031920a906717942eb92ab12d61a3a26ec9410bca006c48882430bae00340f985e50bd217b42ef8d0d086626141e0891312fe13744c583c10bca175c3838793130e26346d082b11d1e25b44bd896b0d2a25d4a2783c910660974884496b87820f142d580bb09b211aa26ec5450a92151c4c1896b24ba1372a71c17d0775536e05481aea6b71574a1152ab8b56536a84fc37f032e0e6c9ad49138b52427a486c3c1078a4aaa2d0c5590b4248b226ec3c10786177c2eb856109ba196c20e490b9216244c34d890ca5134a2491354e1868a1cb4a4554df8e2648b2a6ec7790b2d536e1e083c5017611c2920d1231e920b3c78c4dbd8d62123a6d0c4df29a50ae66d0924105723fb41118dbca9b30f041e185690845519e9fb864c9cab519c72a54d78dc604346d090a8a9ab078ca28826928c94cbe1b58596a1e325c485d825f214125c6123825321e125961c6932e92c7258c24a84a712c9258e4b8849b12c5427e2af909ea9a70f041e194cf810215a420f4e8f899a)) (q (ReplayFast.packedGroup 6 0x58d4812911d05c2446ab1ad635207e0b3c8965635859a0b548185633872e5822ae9c1830316050c299853902b2574a9bfc5bb03224dfab18c2b5064e41baa1dc1e5287558be1be82b503ca4072a09c143016e06ba288c55f0b4e504c288562d867e49f2927c5950326493a9b9c39f0e7215749b9562b8322501498681c8a8bb14ac29d872b0e5e2d7c32b945d098a1d7c1e092f70c2a243c2f7562983ee0a5ab13c79317ed0fd6243848b07ea0362b12c62f19e6588e0078206ac4315ac3b0561f8e325344389561d809a09e40fd561ba01640b410c8fe4ac333d647ae822f1ecd3c3e78782df2061585e0c881cca8e3585ca38825b04ba3a12a38d6171cd2099ca38561784d209ac12f8e62abe3585caf88e2f04da51c2af8c2632be1585e80a8e3d04c240eab0ad615044a08847dc56159f3e08a47cb55bd9eda3bbc27e8f62aa9f19ec8f3538d8df6553c38c4dbb897a36ea2bbc4f309ee1c622bac4b72719148625a95bc8a3f1c8c1979282829306441cc93ed06fe4f249ce94050292540a240c53d039107060e181c10a3e14842ba8577090249642d85613894657eca6b851b90b6146a849c39103ee424ab08c7730f0d583e3ab8609269e197a8e4c1972391583601285f3088a3d2620083ca9e873d0c7a482ef1e1d582e1a2948aac130d142b5815b22de47ec39892a524961fa4b03d49f063d19f633e8240ac0b3dcca7087890f1a1bf43048d1eab7345d43c455498632177439a95488cab065c05a93a88ca3195432892368a37070c0e0851b2b71570695287610c12580aa76c83722b25702a6bc7d52b6220f428c847ea62703148ac88372bb60e043c686992625224e387855d112522462b38890a74b15149d247038e6a1c0a0b0c54702c110160808404a81f15a4a7652e1821e535a24ec49d25c115ce24f8572a6ab0574a075301893e4c02205c5470815485639c9354a413124c9044965ab3e48523d7c5bd0f5d1f3e1c6818f018a128c4b287cf285d57f62a684b5018a57f2b01c6fd0e3146a629491a8976303140618bb0ac0318bc8f455ff8ee64c7aafec3e7285d57ee25195daabf310cc4c455f7826a2172440c4a3018a153442a83e710b650bc41b8880abeb13e40a555f38c5e1acaaf8c2651c6957be00f800d029526964d280691605578630687f88a17142caf055ed86ae0c82583c60f0e31269e4d38069160d57ae27c84f7058d57a6601879517f9579e196887eabcb297c3ca8a6694bb29745324c8999061e5464452e38f6215bc97155df80ce577aaf1c55d0a2157869738470913701b444d55df865a05d2aeec01500360f0c06c8488abb720dc8ac80c523e7070c0e0851f23e556ee2a795baa6831dcc0cb85b906ee464c8ce8531268157663838b88abaf0334010537f89ea4dfaaeac49b16d5143e356850eaafb55f463355d3a302165aae8c47108da10ac27455cf8bae17a438b55cd8c2a11c2ae5c3e526f157263de881ea70710ac260846e8a1f10ac9c143d787ae143aae3c0c913e957162308457090d570e40d886eab830314989d3130a3e11fa9b3c18f26cd56fe21584bd267956f603480fcab770cdc0b8542f8faa456441e885b285e11eaadac4a30b3a16fc42d9159106e56d2adcc56f0b7d56de39c839f0f1956d62149315818a4c529bbc739073e4ddaad9c1bd262615bc41b885b25b556c63ea9159107a216ca185379885613049bc536781864d9aad7c42b10b156b62669378a79b0f9c0c793cca4ff04d493f5205866e4812ad5c5930361493e2998159249d4c6e295931aab4302a4ad055a9a9be1e22ad3c2531f0d0d4e0218352ab4b09ac7d04815902a1faa91ec50f247a1432ad1c04123455686089811d0182124423d559f83c2077c1b8529b87ce124c203528382a20e3c94152178c22183c916516582a20e3c8b281f7253505ce0b992172545564e24e83e70192564aacec5db0d1d56660cb9598ab370e7ca8c559986fe445a965c5ab0b264b2c8c055978b2606d2acac5e70d1d564e1c4869f2711531634094c504b209948505591829a45cc0de52b1a5620d52ac7c4d90239009e01381e6ab1b27dc4f183c913d94cae995846a97672ecc06289c4a2ab45540e0558b8856130c237558980b2036227fc3c909fe11e2ac3d3a10d5a5616264857f0b02121cac1c53b0f0d11e62498478a4e302049385581980e4bca99dd4730abe0514489819503260f5c010926f26754d16a3c846c8b83168c25f85c10e350f5638a85910b024d141ea860f08d13aae0648eaaaaff137c379557d8e0e2fb2ab6c913289e051401c818289ff55b427f557b879213fe2a4859f09fd4bee062842925f555e62b4814507a653b448983c1230251ca956c3e725594a76254929ca5f7070c97d9578886f19f421b513da27a11147405579893211eaabbc5310f0d55a6ab48bfcaaeb1ec407e55738f6203ea8aad19701f514762d98429018a12648aa81bd0a3a21343e85193a326063232cc6070cb155c605880b711191e3e39b878e8c6b0fdc31a556f90420f32608c6b7182206542cb556d907a211aa8ac6ad2a294d3e2e8934eaad744b41769030aad31c1c63a5567a3d6082a8ccc5d123311cf62ef85e90e7a53caa6ec5e90bca0f14a6e55658bae177c32c4dbd8bbe0f0c2f283c51b79558e1d583b4aac3001405f555f812a013c06c53f18642) (ReplayFast.packedGroup 6 0x99412c8f8097ab3e441258fa0979f3854712824d1c252e1e33192b6939f07bc28949c9a89e0f7249ec8390fa247ca49cc5a9036124de705878892634bcc04280330361227eb528160808b0114a1445b1867e1ce4190444987ce10a4ad0844881ab4b540ab918b0702030468680d52c4e189c49c893717d64c845c389cf24a651f49118bcf17aa2fe4393876d0d4216c444f92812c522b9a453c3e7093e11fa3fac58d263d189eb5592d528fa494c31396b102ae462c060838117ae2e245e8876d0d421c9c57687f50b61189eb578d0d02ae189c453893124ea0d1482c893c8c4f5abcb13862712664c844e446278ef627542b4962702ae16ec93a8081264253642f494f324a60d1431356b181aa2fb2b57c3fb25aa0e84b57528f8e5a4a3ab57cbdd17fe15acb13815723160d140c5804f294a4874b5956ad8e5a19343ae56279a1a055c91194cb2d5a055c68696af2c4d4f4620281b081af0b142f1870127a1035668681572316035c06a96ab2d6224e449b920d2c4f589ca658bf4ad63055c8c580d501ae5ac4b59c93f12824832b58d6ab2d5f1e4c0ab94cb17fd5ab682c8c00ad57300cb54c3a125a95a9e0c885bb09ea4dfc1ad94dcad4b210c41b8478a5ff1cb497f43a78e5a0e9ab51c03703055a8609a808cad3f0d1c1dc569d8ba2189438c875cad3706e4a819404ad33159c95a56978a5a4a42b4ac56b016202dcb49807924de48340aa9226ad274b3c0c55691817616ac0c8932103615a3e99d9579289d5a361a2931b2c415a2e1c586a10eda16c2a47c567084929d62d5959708e129b65368389071629d2536ca6d072a2bf27a4c541081e062a776c1e103ba0c62775c79516353ba6147877d15b93b9e2fb8f4883f707eca4786449b0b127c6c286e11dce3baa6c2ceed1dd210046c24ee79b021004773478f840a2f243c756899f023e641278f58ab831cc41a1856b2b8157aeaf5915f0e02165ab14c2a12c51035e0ac80d6ad0f467c33991d704855a161679124ad07004c00c80dcacf759ec550568189ee0b22b3fc053294959f6955898aacf72b143838abcacf338540738d9080df208c3d5806eacef056444a53b1a7623d62056c26b0bfe02b2b3ac2591fe956762e8959ca7633e041288e148c0727fc9d889f6804f180c0135569aad2320aaecd5d9176d2e361a6828106062e325b3c69d0d422d9ab39c3a52ce3553ca248786a63311e42a6859d2631474e32e865b0e62474ab37c103039113c6b3793c109e2428ab37d00d207609347fd547781a651dab36c6df0c9959ae033854b22e652c2927c55f028a507448992130b52060c0c381af276600e4927556b87320e74165514f8e96453a7a1c22704363f9a431cf4310c655aab34c2ef2035599e16c9634a227444c16982e92039444e81382dd2225453e3a3914eaccb04a48af8397059156e61cf87392b7247da205c4ab0792102a9c4c3e7093e03149c45663ac1618247b9551789be195ca8b82b886bb0d74164566186821cc418e55038076540a91dc399076947561d0815725a6073c91d852b23a9590eb2181ceacbf1cc41a0815b2c42582c190831d0c9e081c00880aea6334c642df52e5a5ca17bab2ec05f040d19368fe876f263d01f60ac807d0c99596e9de8c0701b948f634585ee9487225c91e49df8c0e1d7a427c3bd109d2696396878c8a1b548428a850d08ca156c987478189ea13dc2c5858d0f010bc61788efb1f920bac7d942f185e23be41728f0485e30b8c1788fbc932326444d2806d00ce277a4c8c9911485596630583e0acaf10f41ff83ca8d8315942e444bb8d8212ea9dbce9d1ec20a1c7ab44bb88ee12ea7bfc6e9276e198218ac52d062a3dfaab7c2db05be3db25dac4770efa2ed27bfc209041601742a047dd8fc213f4ab746878dca47820e9c2690d0e1f740e9427b84f63e8c7bf8eb084f709ec13f82911ee109ee751827b1d3d591e0078007010d44760be81aea04b591c5754f419f3208347bb4f3ba04a447479d82ef05aa3d02812d657204a40fc16f901ca04b0b5c1789024acaf3c3478882d91e313cee88e8f3b05ba3d3288ec2f305da0b6c88e53f5a7ea298aa32c00f000e020aa28d45128ca09b412b8e2cacab060420d808a882f1d6c20b8660aca717e40f345cd85fa1732b28c20f03cd070e064815103854dae356926126d5495e2aa9256a907055c0c59483020e06660cc81c8aae710e427d83c9266a365aa76c0c529da55ca9a1c1872686060a46ec55f2af24cec46e564f828a5072b26c3ef0845592e00d800d017d592600c800b017d2c9e30a930e9647159c2b184ea886310c42474aef8022005c06e4ae995d62ba43c88aee963f2c943cb8b20963b05140c14b19963a2c7c58c8795164d2c765918b1d0f222c5a591c7930f2e2c8ab0cd45501f55856b0a96188b9b1f943e694990b9a0aeab23caef0f262b9ab22cfb51f0a0d347d356438ad60d148eac18b030e013c01a809ca0b3475496a47ffa0ee416412b824f04aa1ffa8eac3a117ee2f763c98c0295bf475456f864117b91fd644f82a103ee1fd2b20c6fd058958fe0c78151070a07128bfd599017616a427985bb0322198c96294fd019610bc8bf954f0b2d58f6024802501ce01c2b1dc5f30c42100c3658646ac7317dc0ea83cb10361f9aaf8cf5f048e3e1aa38d4712be158de33d8242ac6b)))) (q (q (q (ReplayFast.packedGroup 6 0xd84057413984a61a042ff825f1f0209ac70982bd1b1e078c3d287c1026e3e3437b82e7005a042c394813d027219ac11487490d96079c3f188530c8a187431094a31edd04f6129826b1c261a042fd8729035a1f0437b82e703c61eec28a84fd17e104e6a3c8415092e022a09bc6f7021604dc39482e7005a00cc38585fb03c604e405f813d001e1c2420989c9010904e60d281ad199210e422d84510f76165c27e87fb103e04e43de8f8302760d84380811f059104de37b82e7005a042c0198cc90e1617ec0f181ad034a025c05f843908b611443dd85970df6587c304866b04520cf40f38011023e1f7c3f087bd104204dc1e5816907f624c204bc1ad1992005c05a80970df60cf47c7946f0c12587a19ec6fb05ce00b411481e70fbe203c1d7837f1f120b243a58f8305f60cf23e0c25304d6384c34081a70bf50af6129826b1c261a042fd87db0f820af23edc25f04a63e0434083b30bf51f060f187a502d60b9c113813100c6060c50647bb8e123d8a3d2cf5d04a63e123d0c81b10a60f2c3418646847308e470d8e1304ae38923b3cf571ed2095c7af47299f2a094c7ee470b998e094c66947099fa2094c7c546f7a88e3bca335cf8f04a63f5a31cc03f07be362c3d045fb8bf609a4ad345fb9f22093c7e245098c4207ea15ec1a71de50096013850907d20ecc28482bd04a2009c1f480251b1e09ac7c885fb1f2a3e143a382e90c7212ac3af45fb8c1e141434986950dca1b6c3378f8f1f264c7c1d983af1f0a3e248f182291dd23dba284c025286a53946ce82591b1d0af601383e91eae09647b482bd09563d9a231d54d1b9e06c215ec2591ed21a4c36d83b31eba1d2c15e835f9ed60ebc7b082890efa270c4d289c6857b09647b486930db63dac05583af1ec20a243be8bab134a2eba012c027057a0fa41af825904a23da42558f670d261b9c7b28025087f0ecc7ae409d8a761d72012c40301ea1a4c35d8cc5198200943a582330b9621bc438881b0f5201c4000963d008e012c0b58e9d1eaa3bbc0ee843f1ec60f04308804327761a5404e8509235910fe012843f1dcd0d7e15e83e9004a009c7ab826b1f2217ec779835f1f2a118c2558f8e88c70bcc11587452ca61f8c42986930d761b9c2e584031f190d7e7798cc71992183c34986950d761b9436d86e70bc619bc7c78f931f1a17e4115861f0806191c43787db2ca60b9c16d8f851f06118c1af812c8bf70af47ab826b1f22018c01385fb0f4a3e2c34986e50dce3e3c2108f8d080210fc07a89da8bf7009c15e8f5704d63e442558f95057a3d5c7c787450bf63e143af82e90c73274c0558be48bf7009c15e83b307d112ae372869287d30fa47ab82671f0d0fa612a82511ebd0af62fd82bd07d2568ca1a84aa8c03178c38c44ab83da0964781955b1fa2018c7ee91a509fa18344fb84ab01564fdc2b38185161a019c52545fbab4618047c283e92ab63e2c0318ef3030605ac0f685fb1f29180630083b3004d180630082388c331fe40d746018152554c0d742bda86a0af22fdc4fd13ee02ac52542bd804e0fa40f682390fda469430c95a307660af2255cfdd1fa212ac78184fd186e02ac4fb42bd80c6060c15e82591de63e547c78f8502d61d241758a36857b060c15e8fdd2a663f4478184fd14a10fa60f683e88a0b54e434a44ab9fae10047e843e9ab4637d2185cf8f04aa3f0a15ecfdd264e3f5a11cc2391f2209547e2423984da09647c341f983f23ef43a58fd883f31d1c3a28fb8804f009c0fc82bb286a08e215dc2bb1c26091c70742bb84ba092c7ab41f9804e08e47c08e1504a250d47ac4153ab86172a032c7f915461c64b0f8505284d009e11c8153199a07e403282bb035a0694013888685775a2412495f0804f01940d6802680cb332c1238cc0804f069c0328611004e3d8c1238f9c80cb3bd41238eee804f183c30385f1005e01947d28f591f3e0bcc09e8d910456009c20087dc827b13f4179802f006602fcb23946507f605a48da95c90279019634981a72a42184430786070be217541238f671eda56f44fb82a70576363401980bf25f2019400b82df17d63d6a15dc02f0d7610048da882110e24e8a032c1a72a42184430782472b7a27dc14e82a71eda181c7b386930d7617c42ea85d3017e4be404780951d3a03c47b286d91ed61d14335861f00ca19147ad886d06c221448b0877883f3054c6668239198e3e047ab825b1f0e069c0d681a51de600b48d686950be2181c30786111f1e3e547c5822505e613f40f387df0fc21ef4410813d236a05a41fd840125de363a0a9d3650471019637b8601077a075c017812109fa04ec4fb87bb0f820a7423987cd0f32173c411876704760aec0a981f90e520fa43fd91b50e120d342a98065095618e4204882710021d1c185423997aa2f3c5fc85fb19aa334c7c881d70492091c7e28f69034e06b401e8f0325f202fc5518017012a3f746fa90591d5e4c747d78fd102421bdc16f83bd0c0213f401789f7027603b43dd87c11b3a1f344118767295e0af48da87091fae08e431c85ce8bf7098c12f824d1eae33247c38cc7007a069c0d680bf25f2005c5518f950bf641643858f82a0b30d8438082c88e173bcc6fa8f950e164c747c54bf997aa2f3c7c08fa104a607ac7ac470b89fa00bc3854beb86c20b22385c1210dee0b7c3854bd597aa) (ReplayFast.packedGroup 6 0x25e10d816b02420b4404b880d05fa0cea04bc0971d3a47347aa821b0b9903ee016802f008a096470781a7026d025e0eb809300921e62017c00300e204dc02282590fda388c0d3803d15463f647dc8063078e3c040c1816b05d613f40fc8138800701c40228259000653946ac94b91b35000e0168045049a096409b807103c617f43348f591c1e36347b3810b0066000c20d802f2a6e069c8ff955e805f00b40388f67008a19a42fe8137049a3d6412c8e0f000610647b2843d07f600cc08583bd03ae3a74049809700a2020c0bc815b02aa3bbc9d5802f1eaa0f2c0268283103211cc3cc823b02420d248e78f5a812f00b40388f67008a19a42fe8137049a3d6412c8e0f000610647b2841b0f4a025c36680fb034e061a07dc10b075e3d840198083270200447aa837f05fe4fc4609409780e200b47b380450cd217f409b824d1eb209647078003083633042078cc50a824ed474e84191eca00cc08586810d761b7c7b584770516069c7778f4b01f600bc7aa80970c46206442886a4800700cc0858cc519820ef40eb808b010e1014008804700a6056474e81a71eaa489c04982831dde3d2c330802f1efe1aec36f8f651ed611dc31186a510fa21ec3cf800310d21fbc0ff81210dea08ec17c8f5b06920b2a038c137008a0964126802d00e2100409980ff03c707540f591a3006e35620eac3b31eb104ce09981a71c1d04cea7281a71ab1048e2af922c81ff01c4200802d01fe3bbca728d8881ff00b402282590266383c03884011b1a0ff41268f5902461e947b28cc5198200bc1fd8137078e07540f380ff05a23d6c37e81e30e2a07f448992ee83fb3634288808a83c71bf401981ad034a078c228859706c20b24162801123f602120f1c033017e4bbc00b91fb238903fe12c8e0f07fa10041268f590246363401983fb0cd2078c27d871501fe591c05f41e99e96522a07fc2591c1e3d9422f824d0d92463c7078f651eb2048c0f486e103fa4dec43287b701fe0d7a0fec37f289507a64e88bf301fe51549bd41e78e961e920f1ce0f0802363401983fd1eb2048c1fd81e3011615ac9a141e387fa10042fe83c717de274c69280ff17ea1ed443088550b3a51643fb81e883ab383c31b8f6d2b7a0752099c071080204dc1e3804504b207b409984fd026618dca728d591b2607563a482eb02761d7c5f7413b835a145209cca370f7e28d2099d4e51b3d048e085810f1b3101c60228259049a00b40388f5903d6385207dc10b00a64e04105808702b649aa038c045026e01c412c80fb03d6468ca7291a5000a35642e882071c22087c09d40fb84b207ac07d83af1c3903ee1408289050e3844713948d1bed01c609b804504b200b470780711eaa01cc09980fb075e4eda07dc6370246081c31783af01f5048e1e38005001e014c05f810f1eca108421e8ba281f73d8407d80731d3a024c2fe86691ed61af40ea84430876048c0d38eef1ed6187c7b080fb197e330c1e383bd03ae0f3409c84fb2b7a079c43688510b9e078c3b586a283cf3dac30f86430e7e1c520f1c1d708e621442e7823b0d460d341a7877f0af107562fe83cb0cd2048e0918818826710e4022802d026e096470785fd0cd202ec0d382b31dde1aec01783cb104221dc342412390a221aa039c095020656249298a9880e3011412c8669049a075c0168621024604cc6c6821f00e604ec8cd8237050a0a040384133824600b402282591c1e04dc085843f04b2383c01986210c6e0f1c192821d00e6466c74e8095080a013ca9b80bf0ad2069c8ff8dbb01b5048e016804504b2383c09b80fb805e069c77740738bfa1f9c3d087ea80e317f41de804b03aa21b443788710fca173c3cc881b0f52526427796571dce0f340398071029e0adc39286830876152c09980fb0f621ed441b812308fa15c41df852283ab012c2fe83bd0c92191cb1d86831dce213c40c88230e3e1f943cc87ab293201cc038814f056e0cc407d8309100a1eca09dc621080200a42fe963903aa1a0ca4841378d0200b409e8766808b078c7c281371f1601140168f5703da3e542fe83fb234607ac8d280050012010401b8e130ba217543068ef31b1e11147c784fd027220643f287cd02763e540f3821f1ede082c17c830f294e3e0a0f3cae107a22b920f1c137008a00b47ab832503da3e548d191a5008200dc3068ef31b1e519c7c782eb046605ac506413d83d608e209cc02f236904de01681ef1ead01160168f57008a1fb47c74045805a3d5cad181371b1e00b47ab81ef1f16100477981eb1c261114b0688190fca468c00481ed234a3e542ea84fd0272011409dc2df1f060b1c17c830f1ede012c310821f03f901165ed8bd90b4e011209ccef31b1e3e140c1816b05d628c209bc02d29ca3d5a016c6810bf6097c1298f81076600b208fc05102f6020a04bc033011651941fd8415017e1eec21c83ca805b078c3d2825f04a63e041358e13057a363c08580330bfe1a0438585fb0f821bdc01682e7026e3e3409c80970f7610f408f87e1104207a41e584fb07f60ff438a8f8f0eaa4d0c045411f821600cc0f3965104523dbc7c793ab00a64e040ad80870836061a04bc2e7005a025c0f3965104523dbc7c793ab270249eca3c40978fbe1ef430a82e7005a042c0198cc9035a069404b80bf08aa165c37d871909f604ec08f81211f06)) (q (ReplayFast.packedGroup 6 0x428a0b6c09706822b2c0b68b2d012e07fc18442a3879248220ffc56b0aba159c2a1832524064f6c0ff8b4b16ae2a1c5b98a290706063cb5041ff94362cc45998a8b14ee07fc59a818f00da45cc954416d812e0c2411d816d165908ee2dc8bc90fea552a0b6c09706121cb4900816d07020c2404b834507422d2c565832503ee2d5c5148b3b150e0ad4a5893cf060905b61518309012e2b2c97f941502da2cdc5a3823b16a105b697f9415068a1cb43c4876f0b2a16044d286990b720d3c484890716a6287c59986ad0d5647f4914928f169a220c30b870501f62d3c4d8816d0562550a1a7d2ff282a2d2c59d823b83ee08ea151cb2d06120a8c3b780972406553c2dc858d06820d843ac954b069e0eb41d883a886c3025c1a0830924060a8c3b782c52a9e163459d8b2d068a16e41b089a5075a0ec41d4954b040615740028c0723463cea1b0c09706820c241518b2d17921e141a7c09706820c249018acb1696510c5ab42a3965a025c35d83410612480c3968acb263e1e241a79449075a0ec41d485d50bba13dc2f191a50d660a8c43991cf00220024095836129121d6c15c43618eba4ad432e42a3812e0ea42ea91a516762b2c15183410612480c1a292350e0a1d5c38682b900c60ef45a3836116a10ef6514816d16e50ea604b8acb05460d041849203058a2d2c5ab836183ee4154832834b20c10d7e27c84f30b1e4e721a7c313179105b609a832502da4e9219ec04307b90c2604b918d06110c6e0ab918b03224f440c24309812e0d045a58097068a28a45c08b7706120c6c04b8341064a1e5419dc14f0aa22b2c19d87c302ea018c0368b7b136e2d7c158951709be2a6408d433b829e200419e431b95960c6c0a782bd0f864564400833b067b579c596433b965e0fac544431b812e0d14514430996ee025c1a28b811452025c56583090676053c15e938506350cee1a08b4a8613025c1a08b4b1596053c18d8809061226da18dc32510fe2cb2184c0970f2a2dec3e5890f0682198c10189110562500c5b9830910ce2cea184cacb00c601b4a8b8b5e857b15440f3c14f2bbd04ce94193cf07d5025e0f3937d159604cc5a5890f057a2d5c04b8a8707422cb413e9442812f2dfc0998b4b057a2d5c596818f012e2b2c0998b4b0e860c948b242bd95961dcc922839b0f1e2cb454381f7071e3de204bc09703ce04cc565832526fa2d2c5968b7716fe153c39182bd150e0e3c28f880910021f5c447874f0e0a0fac4db951d16ae063c9548a29092e2cec3838b7285ff1ab4a8a88570b22560a15ec19107424b4c1a3409783ce025a15bc1cf039a14fc2ca93d684fb081454c82030bbe0014213423b856a0e0c8384237898a4cf20ffcb3102a229da0fec5dd0cbd079e0998d0d068d078e0c894052c5600ec0d941d996ea1e445b741d7895e4d4a0c3c59f081504ce0998b2c82734e6c34a4133867e28a45bf813903ae04cc19f8acb064a155c9298a8703b20c6c39c839f2a6a59cc3c6858103c626cc5a689ad030d078e35682b3159636b42e385c5260a1c54241841701162d6c13e8fd91442180a0ecc14d159626dc94a87c322b24db45c041d7826652ac5b5413982722dfc09993d309ae36b45658b3b16e62d7c5b1813500da1904249920a83ab1604a9a413b892247e209ccb7f24a604e40648b2a827311d406f81390275061e03381368277155c5658325136e019c5ab8137150d04e61cb83a5150e55745c04133867e2b2c192938b26fa1ce41d2839f2a4e1e242ca8132826f063cac841338d322ddc5148b5716f615443568b2d16d603ec4db83a9150e0e24a85923902620324ad88495258a2d8a07dc55100ce0a8425180c701fa1ec43da883710c250c2039cb5700e62d2a04bd38b16f5024e2ce85be80e74f8c5434071824e1a52022c6070dae1a3a017c66d0db61a42016c3f501bd000e01680970d021d9c02282591c1e01c41268f590f4a069c7778669075e0dfc7b080031eb60d3417d82d101262f340398318800700b404b804504b2383c0018f63049a3d643408767026601c43d2837f075e06940d68cc5198200bc9db80fa805f0254081802f0e020b2400893eb01b104ce01f86c90d9a3d9c7b2812188b6104207dc2591c1e09347ac8bc32c2e00fc6628cc1056200bc38082c9002e02fc22d80fb0241024e7b0834d05a2024a07dce9d007e0f0434080b50a1e04cc36f87830d563d9c2f9874b01f63d540ee8bc9040e22340089175063904ce7b283c11ed61bac3c684770c162494a6f41219eca164474e8f6102423dac2458bb4824319d436f953b0ef207e43af87012a922e3a07fc60b261d024e74e80931ec24edc17d81d9047503ee310821d009a0a0c0fd409780e2000c0228259012e07bc70f8fb7007a2a8c7e981a71dfe0baca5c8fcf0e9253946cb818302d61d7c51b40978006011412b8681047250ac7df40718006011412c824d04ae00b434080710ece07bc7df407183aa07ac0f78e1e805f00fc8dc92f88007011412c824d005a04dc038800303aa1fb40f58e228007000c0318071026e011412c824d005a00bc7ac8e0f0f4a3d9c07d8eef030605ac04b8f55239a3a740248f650dd201be08782b28093012401485fd07fe595c077806e812f09647078029078e0ef4777816b012e3d6c07f8f6d2b7a04ec1758a3481ff182437e81ad2c3d) (ReplayFast.packedGroup 6 0x5294027843116d60a5c9518a87104e51f444c8b572d162cb20c3c09707720e045658b5f00d6124438281ed094e2a1c14b961516d618dc2608b63030e55b45b944a7812e51f40ab839d16ae532c5968b4b0fd207dcb188b3a852f0314afe95fb0a35074e2668b6b012e0ee41c084d916c62444487856b29062a1c59686a1019211e441f87d90381008e04b856b09662d7c5658023136e0ac414b81d3094e07b428144b38e5e193c3b244a7840a528c8b7429795962d7c15881d3012e243c48884a709362d8c5b584c50965074e04b890f122215acb10875f24964a1c29d872b1e964c6c32985ef0ff24eac97b95d50a05008e5af854d1596243c488856b012e12d403580232c421d7c92592870a761cac31b8653169617bc97b8b6b2546209c3f981d305322cb40fb83910d42031c14b41d38a1e2b2c28193ab1b31008e5658b5f00d612d4072890f1222008c0e9960b0e5e1cac27741d395962d7c03584b5012e193c28781d28a07140c876907b041a40aa281c503202208547f54503841e088483441d395962cb41508dd121da4044a51820f20d1008e565856b012e2cb4281864f0ea21b9436f850f1b32528c2888b4b03ee0e4483d909721323fac6828d0721220c9c2ff9677075e021c843802303a514460ad96330641143ea5780908a072cb4565856b012e582c952853f0a6214dc5a5954b03ee425483d82291fd62e74a6544fb9596243c488807308e60cec9be856b012e0fec90c86572436517429d872f0e561d7c5a58b6b09f613bc20e82b103de2cb410289b703ee128c84a8feb045241ea27dc07326fa025c239921907f651745b5921b1696195c3af872f0a7e2b2c5c0833b299601f45ce820b09f61b8459681f70d423fc48408229213513ee04b807326fa11cc32b875f0676486429f94cb173a585456544ef8de64d8437844c586a648c2259d4cb030614f40aa815900fe575a23ec2b522350cee0398b77067611ce5c0879516f50cee59d8073170201cc5bb8a2926fa2b2c239865716be01b419986bb165a0cec2a89253150e05340ba87c322b24c449b68b57136e0dfca8f433b96ee2cb40398a2915962d7c036833326fa025c5a594b303ee36dc04580e5067511ce5148acb0666154404b875f0e0a07b4596847316e6166c09a850324fe210c543880124a62d2c0a795e688e72cb4565809709e615743b285370e622d2c0a7954b03ee579c83e8fe5101208943e59063057a0ac44db44558262536a221c7fd100510fe6c994a11ee910ee7d3925b1f65106e2ee873b082f0b2418e43dda32e15d217fc397076908ee040927500fa060c0aa943280e72ddc039890f1222025c17f8b7b26d21cb411d8a8707424f6c9b8423b85fe2dec1ee936924062d5c396890f1222025c2598b5f0ace0efc596929f0f122cec565839f04762d2a1eec2ff16f64da49018b570e5a243c488859b012e4dec42d915925ba2d2c1cf87890b2a2cb420b960523ed0bfe2cd809708362d2c1ee82ff145210ec54383a1248a4f6c5ab8b2d253e0e0c5bf83311f6910ee17f8a29087e26dc2cd841b1696053c04b843b0e3a1c8c9008b7f16ae48641c2818f16be12d40df443f85fe28a42cd841b1696151404b951907020e6c1d08b57150e063c59d83292d410bfe2cd841b07ba2d2c4878911012e47547b98a8716fe1c8c21d89b72a320e6c5968b57087e030406482ff16d510fe9f78b3a8877039421d8b572a1a1a643568b2d135a2dac1c79612887705442a284ed0b5a0e140c792dd037e1f4c25184af104a2dacae58b628837243c4888097074a1ce41cf8b570f1a1e2459686990d5a16545b59519136e128c063841723aa2a1c1c49612882f28a443c921f150d0f7627d859b121e244404b8b3b0e2a1cb4901921916ae2cb45af83dd169659041c184170e3217742f186fb26d64f5c98f8b6b150e1a6424d81512799105e9018b57056a1cb404b9663082e28a21eec0970e5a48645af8b2d24062d5c35d890f12220e7c1fa95272cbe194c3568a2916d60ee424d887907b901ce5b9890f1222025c0398b7f0e5a15748fa870d0eca2cec901937316ae2d2c16282b5167615742d4890f1222105c5148913028a532c0c1815502b2225c9a4946e882f0ca47d3407396e6025c20b84971452106c5a5833100e62a1c1d0925f248a553ca0a964516ad01ce5148331037610ec1cd8073167510ee04b83b51f6a0dfc1c28b5688372ddc3cb8b7b012e1ce41cf878d07721b7c0fc441796e6025c20b83a524a60e7cb168b57150e2cb4514838916760cdc7da44179696105c54383a124be0adc3b98b2d15322d5ca218aca882f2d2c5bb8b73165a025c1c7841706f60dfc59d964116ae0cac9f782b522d609cc88a83af21c1105e391879716f6243c488809707760ed4158924f159626dc5148339026510469ea883a881f00a4773440b87420ed21fac39f2a4e1aac90a43dd87ba1cb404b875f0eca1c142b3855d27b62a0c53d8a810562265c25a95f714ed0f763968097140e0f749ed876487bb22fc45e966d14490f3600a801f02ce53ca1e3c39f06410efe39685670ca21d921decde11b860a2c6bc43a9a0fa089483143619e8636e211dd64105f207dc19382b5047641ba1a7c5ab08d10c26269846e860b1cb44d293750f1105b6396864d2915025e04b918d02d907fe8328ecd0506))) (q (q (ReplayFast.packedGroup 6 0x20041ed8b8886530ca4224c399173d0ca61d783ad024a0e745c489c51722008c15a8329145e481c239814308922b6a194cb9106523e5c1538ada8893468ca1e406389260f9c276859f07921e7442585231062209c41e8062824b0e740928b9086a32f145e542f59b56085c7f341258732008c17a812503c2076c477891d06a258bc48a435183b607841d6943b12290bd61cc83a10046175c00d801f0bd21794006891f11e207cc11e956b05ea23041968351075a0ebcb5381ad298a245c41986950356110ea3f8f4686a30e6448f801f0bd255acb17891685eb007c2f4956b0732006c11e819102ae137406a83ad08e9049617c8663040606441cc83a1004604940ab96912316237499092a724ca48740ea93bf29960bd48d18021025e0b142ea85dd0bc61a5435c865f06a206bc963966f05722b6a1a8c715075e1bb499995d919122eea17ad41300fe0eb40c1412583220e641c0802308921c9c09292bb173e28bc5c48adb176e0df415a832907b6079409a844305e904961cc8b9f08921c9c17c8663040606441cc83810046468c092837b075a0ebc5178b8915b60ca41ed82b503ca200c80d8fe52016204416282c3042e0d442ea85e3258a36a4126824b0d2a4b1c71e4125a346198c0c88023257204945178b8915b62edc1be81e5026a3c42092c1910cc64ae48d182f90732008c9de82c3024a08f45c4847586fa0ad480e90b11c9a091cb3790e288930e845e54445a75209042f182c6880f083c87743db829e0ad49124331867e4cfa0eac0d3231504ee9948faa812f055c8c54023812e2e042d6813b00461e445af925d16f504ee0118dad027616b404b8d0d0b4a171c0ea833116ea2db426584bf099226e45b18b7d00d251d409a8b3c866304ec01185a506624e845b54331977216b20eac5ad012e008c5158a230f221324512413b8046343409d81d5145104ee09d802283ab16b40ea83310f2226dc01192cd16f50cc601181d51b5a0f9c2d6809713722dd496684d716fa2d8c31d94e7167907562d681d503b301a42a9814d260e1d2c2e641d5804636b403483e70b5e16b42a9809703aa20ec4158409080e1d0c31d833107b60764276882524a6053c60943db804636b41ed83c916e50f6e011939b16c50cc60118dad07f616b439f8a81098a0f249cd8a7c83ab0f9c54380230b4a171429680972316030423d847f08520754596847516ce1a7c5be41d5812e008c9cd8b650d422cb2031d29b00c6112204bc09709f626da04bc3db0662075401193dd012e039428d925d0ac215d42a98579165a037c22289ad094d111634c80e50046025c53f8a0707ce127c063806908fe3b5c6bc883b09aa1b64977882b14fa3b646fe8445253515e601193dd0af22a1a2e7c84b108655ea2bcd5b72a1a146c2b0857503aa15e4062856101ca075401193dd012e129a2e6c0c5093e0f9c0a692f124ad15e65118b43169a053496e917124ad15862b083308aeb008c9ee833124ba29ec07281d5012e2d6406284a781be3a9a1edc33100464f742538097150a13ec4da85750aca36b4360924924ba2dc42648b6107b62d741e48bb101be3ab22bac4a709f626d401193dd150a0cc40ea925d144e2d740a692570f86456441b930116d21586356857889f7008c9668331894e0cc45bf43dd8a564a42198c023165a0cc419cc56125210cc601193dd150e0ce44db80c303aa2d7c2a98331145205340349257026e1f243da85750b4a54045a9433196be008c0ea809724c636b42d18b7316c60f241984339894e008c26b93d31b5a2d8c5af8b7307920ce45148661012e008c26b93d31b5a0f6c0ea84a7159244ba1edc33d25d2060a19cc4a700464f4c5af8dad16e6135c5b183c903aa025c5658661159201b46ee43319f6e4d341ed860b03f107560ea802327ba129c1988a8516f20ce429585610aca48045af8a2716aa063c27d8b2d07120714a5589b4838b053406183dd038913ee253833100460ce42b28a2703aa025c27d8b49065a2b2a27dc52d0a5654d41cf952706421dc4af94339a522008a198c0232522008c2b28a2906722b2a0eacacb0b5a0cbc0ea95b7169507561988acb0b5a0cbc01193dd094e1b8435686c10b8e075427d45ad894e2dfa27dc02324ba1d343a3874b143a2cfc5a184fb09ae49546d68b410b3201d45a24579804656149d045718a561e1a198c4a70662008c04b83b9073e2d2c2b88d0d144d15c61948b388663008c04b83b9073e2d2c1988d0d1451147e2d192628a37343401144fb89f62cfc5a189af029a01a424f93068a23509c551450f8aaa01a498344fb950a29e450344c595062a1431d8a7a80eb151c1e4849307ce01d2253d18d004511ceb3293ad06771cacb10430782b60c7c1cb87e883a73dec1148f54830f07dc19390791fca41bc1d782d520ed008e0118b7680e7056ca51818a804701cc19d937d08e62e0427d80230922061c04b856b0966074c04b856b09662b2c10282072946056c39892a52496001402f81890ca61c140f98131060e21742a084f316e5074e37492a50409061e0118acb012e061c15886e9165a582c9528b4b03ee14fc4db8f4b2636529402781d323162a1a0e9c0c31d3d061e5658b5f0046074c4db806b0922025c2b584b30a9a243c48883b90702061cb10875f0a761c743958f4b263618dc32986dd0bde) (ReplayFast.packedGroup 6 0x54046801f0682059c1d080e5002a006c271456f803e0054adb878d0742059a1e6c08d0e5a16e42b394f3029e03941e683dba31a07462f285e90bda177c2eb8433130d06f6046872d029e0394183918d12f617942f485ed0786177c2eb81bd27ae07442b385cd0cd60f362b383c1001a0f0c90c8657023e108a0e8d18d029e0394046872d12f60c1c0de83a127ae16540e8894b119a003400d8015010a259c03480dd124e031c1c18d7c83a3006c00a816301ba07420dec8cd0e5a16e4472818f018a05340de87d30f8e0f6c34c95b712960f342a195df11fd0f6e47288cd029a063c06281bd0faa20f42f285e90bda177c2eb83db114e259c90d866a87b72334472814d031e252c1e683850ace4e244b3408da31a261400f83490bd20b244bd8307029e263407283c10bca006c00a8779128223442a883db0b3215bc2cd937f12fe036c35e94d1071a0314a548ea502621bd404682cd1d510f6e2a884a3001a007c00d801525b61f3c42d94ef1002494c4a78727070e0f6a24dc5e50bbe5464359434b874254620a7c14f060e46341a588a1116222e42a885b90e5a126c1928341115622a438f88a3079a063c1c2855d2d4227da38fc01b002a1c7a24dc14f069622e48c68307114225ec00d80150936228c38fc3a109c70374b0b449b916217942f485ed0bbe175c38f872d0aa2486445288af2a1603241f3849b285d0d2e0a7898d0bca0d2400d918d060e090c419800d0bbe175c00a872906960d0410581f30e4a0ac43228db501120e8439d434b8bca175c34a872d0b720c1c8c685e9003e0eec20583b505620e7ca6394e9079a159c4bc84e321ae45141a591208e53179441985d70d2a0d2400d918d060e090c00685e9003e177c00a82c903e61c9415886450e5254641a0820b01121d343a488c3122e24cc6d988f28e9b005400680890bbe082c462891b128e36cc47b4749856a50fc011473b8e5a16e41e6875b05722412394c2b10e5a16e400685e9003e006c2ef85d7002a0e841cf83ad01c60f34105855d02961c643af948902361b7439486438c86448c16982dd1e1d1ca613d89168e4b17942eb86950e5a16e41e0800d0bd2007c2f685df0d6653a4adb878d07420f342ae856702961c644bc84e31ea210cc4be461d90b6024a0a7c92d0ef60c1c4bd85e50bbe1a8435c814f0e4a1ca41a0861c8e531a841a485e9003e177c00a82cb118a082c39d872920e91cee0fb88ba8e530ad446147258bbe179435c801b12f600540718724829f1dec2ef85e50d72006c4bd8015029e038c350814f0e4b17941a4801b04863e4c7588235019223520a7c6a107161ca4392814f129d1ca61ce8fcc8e4b253c1c587272d16227440283db2bce23ca38fc43311651c762f285e90bda177c2eb843311cd1bde01186a3a9aa51422d6c5ad201e3ff41258e36860f0d141a485e90ad60f042f285d712260c1c38c8f730ef218dc37a92888c6f14dc3b0437382ae0dca183c637068a0c1c17c86a30ad60d2400680150dee3dcc38e86572ac6021c98b471da31a0c1c31b86f7068a0d2400f85e905f20b2c2f285ed0bbe175c38594af0e3a10cc49d471d856a1c22385c6f72d191c26b1a87092cd2444a384d63505ca444a37bc3c1122617a42eb87188deb0f1427a8681834646aa31bc3c112260d142f485d70a2f1c643af43738036005431b4307868a1a8c1a485e9003e0c1c28b86f70bbe005447b820b06e5145e00d801502ae03740e74373915646344a5897b001a007c00d801501b6236c4c180c509463b5476295fb04360854aba43078dea0d14351918d12f6003400f801b002a0e04183894b1156128c1b9853f02ae486446d8297128d0dce35186f5060e22ac8c6894b07020d142b5897b001a007c00d8015229225443b68373010e3ce426889490a2e236c0c886808a2f167421484a30b5e063c062893d2b6a145c4264373868a0dca183c3450ad600342ef801502b61cc490d924b010e081c18381888deb46341a486f48def056c39884168deb17942f485ed0bbe175c37a843318251bd61a285e9003e177c00a815b0e62081c79846cb85ce3e9a35ec00d003e006c00a94ee80e70d142b5873123f601cc183924a8d470d1426e4681803600540ab93170392041c06e451d829a1472335c433130119260ab914881271254049464589be3ce21a7c3c1078a0d3a321d12324820b4416d90308c6f03748c5461f8e323dca2fdc5fb0ecd18762ef80150e62058c1ce8207064117fe39885bb02c653ca2e6c58d0b0e15022d6c5ad04ba094485245ad9cca091c72945799c66393c1298e788aeb58642df4561a8aa14822a9c37f06e1148e0f2900a8a1f0534287451ba1de1d1c88744fb9cf61d2c74a44d58e9643ca262d1ad245d129e349866d0d1e174430892310d6511fe2d581b4824b04945e183a117961e545de83a1179604945e18791231a2f1a23dc5a5274111d60748d58857b2a8c3ae4125857a343409244739cc238cc1238e4e824b0af46d6939b024a06442d29291274214b48c584492cb606c2224c0952ac24ffa1a8c351141601a4568435180ce01ac51642bd857a0e84194c35117790af61d08bbd08922f2c15e8329068a481c1ce847317220d14903856b02ae062c01a91a315b62e24b178022857b28bc09289c5073a2e443938475057a2b6a23ac3810f86)) (q (ReplayFast.packedGroup 6 0x57e20e1c063001a00544b08649118e0e844d2849b056e4fec1a092f511f6247ca1286450562254c0448db28383018c4af808d12f61af40e09211129d070617c85e50bbe1dec00a86b9041624b41cc90931209024e031895501260e9c4bb409380c625544bd85e50bbe1dec35c89230d420e649088fcd12460e444a4408d833a16f42f285e90bda177c2eb8093011a10cc4b9408d9316024c2de85e50bd217b42ef85d708660234031920312b502364bd8373011a262424a81c11251024e042819d1316018c4bd864512c60e8c1c9809311be57fc47686a111ad024e4bd806313160674042864512c60e8c322809324062694adb8953123e0e044a283e70a9a0324a1781c281271914281809312c2070448f40938a9a0ac44ba859d0126216c41b91530192108c1bf83bb068a2302211c37f1b6a0e5c478889b12350e4e32283930846166c98c89748b371914aff850392de070449044238c8a108a1d1c64500c625ec34c83a30725108e471931911c10e4e4aa89530a9a11e441b861c810b262c031897b116e02141c9895f0747480c2f285df0d710e4e25185e50bd2177c2eb88eb12be57fc4c681c1125502164c5819d12ea0c1ca3e88d112f622dc251859d25b6216c41b8085129e075c482430780c6257a180c567084502162dd897b116e128c2de800d002a17fc1d194cd0ace030427280851b32140c46591531191070606486a1072a535c0e0419d8e9222dc4c5819d002a1d2400d859b01b625ec180800d003e177c1838ca9299a082c74f86dd0a7e0e4c38b88db03ee234a38bc97b06020e4c18380150e92006c06d85df04163a7c2f287170e4e1ae49ef89508e2f128c1f594d70d321a7cb08871687270c1c46b891b07261c9c497439389460e4cb0982970d3624843a689288dbb25ec2cd8307002a1d2400d80db0bbe17948a486b90dba3ac238bc4a30d420a3c4768989052e1d344b746dd931a1af6350892c860f0314183459ba8fa0c020cec8d113160c041e0801f0b3616ac0ce855d245a17fc8e2837f07320dd20cec3010b56166c00f819d06fe4e722cdc0150e92006c06d897b001a166c04286bd018a140c6b6459b8bca0c04393874d0b56065c00a87490036036c4bd800d078a13d42eb8373018a1c5ca54890b0b2e1a3c757800306ca3aa413481f31d390dce2de871c860316f403185e50bd217b42ef85d70e7a1d2403188ad001a13d400a874d12a616ac18088c7010a01a41b985bb03221c7ca6e437380c622b44bd801b002a036c36e88de860325ec03188ad09460f0400d8015068a0dcc48980db11be255ca5480c5052e166ca668ea711020c044a2474d89a23ce23a4d59900c617a42f685d70b7a17942ef896b0e7b10cc4ad473b8b4e5342394c34507711c9e3b985b9078a13d40cb935689c313843604725803e4e7238bc14d018a128ca6b95b2811b17942f485ed0bbe175c2de843280c7018c046898a8dbb03146b6451d8ed21472335c33f2b350a8611a82a086933a7c75082851d6105fe1d092d280c702341a4806302fe4e6c966964b0bd2175c0a78711273619ac2f485d70e2200342f2801b04861a54b3e81f32666008a335c5a50b8e00342f2801b0bae1b9c374824303e61bdc1d981f88b4316540da43cd829a59aa0bfc985079a05fc4a793e312810f360bf81bb12f617942f4801b0bbe175c00a8793131a0e7c071892b07123aaa031c1d100c602342f485d70b4a053c9829565079a1c447ec85a10c76190448045a192d218f447e43cd8b4a4c1400680150e8a02246cd88d112da01b448240639a1a018c0e842fd818a3aca031c17f12f6007c1e685a100c60cfc26e85cd1171018e17e88b70a9e0f04489896b1b420ac44a785af0e4605444ba897f00c625b22e6c33f2b71168600a817f0376006c07280db011a25ec06283c11226573cb3e8eb2879b1e4c17ecd0d130905fe0bf88ea854307dc14d905482ff0a84046801b002a05fc1e682fd05620374b0b83a10fe10bf692981910b760d2427a85a129ba16a41a382fc8b43494c1d0969e8b331e4c4c6456fa186429c12d8ffe89c717ec01143cd832216ec1a484f50b4a0f1e9ee94dc85430d2427a82a10b6a169447593dd03225372183c0c711ad0a8615088e50f2e239a17ec5e90bae1c441a4801f059600340f995ef0c862502150c2a1244614fc1d094250f190a862f285e90bda177c2eb84330f5e26020bfc349003e17a492982cb0b7602341e0800d0bae244c96a815706e60e8426e873d075a05fc0f987171e76035446c41bd9a4a2e742d04167831e564a0a7c559259102364bd814f037a128c0728307231a0d241e0800d0bca006c2ef8015079a021404688c9117601ac12180dd040e230406382a11b0235cc6b88d7509d20a143748d84811b0d24183814f011a06f41e681670e5a16e4a79855d01ca003400a808512f60f042f4801f0036175c28180dd05fa0d043ac82cb125a07cc0a580c71ade35ac6bf8d771b0e0b7427e893485fb177c00a82070bca006c12185e9003e0f1c165892d018e35cc6bc8d711aee0bf414280fb11ed059e0a780e5060e003400a83cd010a02344bd81bd09461cb42ef85d70a5a15bc0b3876509c6197436e8d990a0701a403388fc89c725ec25188c901ca003400a80850bbe175c32e88bb0dbe1b7403582070122140a0b3c14f060e) (ReplayFast.packedGroup 6 0x219e16782d11e252196945966090c70b148e785e3002e090a430c2531e69217e4b890a090bb3ca478f825f1e11214e21485ae90a30aac4ea41d390a2074c7ba485190a23ee41078f6690a3084c10e8f5c909f51a4109821f1b1915c62b8954a887f019c196843e88772c8431d8b0885cb49f492742e39b5a34340a541cf85ae073c17887e905d9073e0e782d785ae10ec7d482e305c20b947ad8b9d1f6110ee16782d3059a0b447e48f5f173a3bea16bcfb31f4e10ec16b82d91df22e747de42e39f4e3ea41718ef690871e54609441b86e2470c1bb42ed85da3ecc7af82e71df50bb620d8f5d05da3be220dc2e105c63bba178d24305e20bbc1728f5c85e33ef41708f6c839f073c17880af00122a8a0e7c0412a9a17540f9415f82be477a0e0d3eb02c6073c0e0841b234121065368a6887070e0c5668acf070e2b7241ec3a524060d1a1c1c83d07160e0c57b483d95e20e4457e4837963e2c6a413c07f030520960ab964325a5208e1ef85128dff0b14b2086ff2c4104c690c86570261207e158958e9037064495d48198f3e405485582511cd1067e120867d23ce067c2cb456d86b20d8c2b6481597aa2f3a181cf551ec20c0c7ad480f8a7e14ac088818a901b20344078ffd04b238da407c26b04a6394a406ce8b2082094486848058af209641358ff89007200c40290e9059e4062402c2e905a64022401d0f320160b74870431b8ad60c6a083c04f0906041c400c09f01b91ff62dc85b70d691fee08193fe8fef000c7128f9104a23da23fac55d0a81196e306865a882f159c20f416595161fac54d415f8ede1dcc39c815f2b6e18bc103801102ca105a3f9c7492a9a1c223f7c76f0ee248a4a0047eb870a0e245c145738ae64d623f3c22b1ebd1f961e180630c8a1dd4356848e8b630e7c2d895b68fc71dbc4d294e10e06347a2e6c2e7203d16c619f85b10b9a47dc094949d03051f860048086838b0e240e247df97ee1f765fe879717fd07ee026862104f207ea3edc6090ec91f662c085c48fab0a0c145908c8fa74b0401147cf9b9a087c87d44f989f25a023e2c4bf08561f1495f47cd8ad64a823e5c41325d11f260ef84f709ea19cc94c47c784321eea3e0c31315311efe2c695768c8f570c32347bd8b1e15f45ce81b68f771884b0e47b58bf2084c31086468f67492ca5947b18c0e1b8c32e47ad8c4a1eb23d7c5250b891eb627b84f50c0e4d7a3d5c6db0cda1aca3d4c7a919ea095c66c47a984d2093c68946a58a4a549225dc0ef087a12ea311c6231732205435247a584923a123d0c7a10f4a392c12b8e628f4b09b412c90a28f4339a4855825521f91e7e3cf825d04ca092c801479f8f3e38f41238e588f3f093412f8e2c8f3b09741328cf48f330ba4b42478f8c1e15da3c1c5d10ba61ac23bfc4f32a251dd600a801b01b11dae2a392688ecf16ac995474990c61d246908f1105d23d32384c709222658d2384d6670e111d3e5f883c917c11d264318d2105c20b9478c45fd86da4cba25dc5fd07fe1eb442084ba8e6b3a1c81e826b22a11c9e39a91b688e711cc393900b04963fe2393c25d04a2428215dc2bb27611c965d980c32b8d0c5609292d4815b14fc18a402b805602b224ec3e7093901d62cf8074811b155404641d78b3a075a38fc39927f90a5e24f8296856f0e8415b45b182b616c238ec7392ce51c5e1bf923a8bfb17f4b2b47038e5a598a2cdc01b0b35011633680448dbb0404aaf4599878a1662365cdbd00c510de01b8aa2814b029421b467d814a19f235ec5a7112519269c980628c8b3a3c031461d921a018a300d1a10bb6471a100ceed040105ce2aa81728bff19e4608449d8a8e12722e7d35d2b6d16fe27a94dc8b5f167c9c7459b803237222ccd5dd00c5156e75193bf1f01142e92c88a68a071cbc315948a893708d414d8f80892b1dd43814427a8e2008a211c1ed139d101e01f83e308ca502c9a843d7a05a1d1481843c784be099470743a98b4e0f5a110d02f04ca38ca10ac221078e586c10a821d2025088620383a9044208a483544079fca3f841178fec878f08341098406874f0c0c80d43a38ba618021c9cf0b1c063c5c132802286e712544f8430783be001c00d809f084d066e9df823d0336073217ece091c1a0b4c703427ba77e585c1d78125277e512413d41d19fc2405c1488eb883870b6c36541c182c64fc20cecfcb1f5e3e445c68f7c82df0e6406993f8826314eca4740938b4e142a042c54909da16bc1f385ce80c70c1c042809300c62614393859880c706741838063010a1cfc0e1816f283a4b24098855b12c625d446889410b3a4b6c42f95ba82df02140e18093060e07042f480850e7e175c3888063037625ec00d801501b605bc95580848387024c4c2419d812626141838085012606740e0c79303a254744c6419d860e018c0dd808512f6006c00a80db116e17a439f85d72c9e1c4495582fc82df0bf445b40939a1a021439f814f060e16941bf81970e49023624f816e80c723ac031808d012625642d281910b7613d41e34093811a2614b4b916d11d50236475806312be02143c99245131902164c5918d130a262c4bd819d010a023404981c103860dcc90885df002a082c1d3859d092a19144b7854d125e179400d93190b7e216c41b915305160a441208f6e86e7070c1d385bd0bca17a42f685df0bae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d7a4b3d02704d644a2435c25d10d5258ea7291a30082060a288c1e5054e3d62091c55f03de1444091496194be1a0c526495f9c7a0b74738495ba07a3a1c12890c892b31614238411588de0454217926e92af0d140ad873106625704b0392a492ab3f1c1428f8692a7373487c83ff21ed25466e680e71d99253e123824b1ebe4d9470d44ffa8ae3a0a23cc007129d104627f841108f1253e217932a929723fc234494980d201ac50c494780d201ac5084149a8fa0522246c8d9091912ee01484ba8847568c211435f8afa0d7a056c5330159143e1cf850e8b37003c2cd41478abe051a090c03f0241251635586a70d5a018c2f749418ad23d221fdc3fb2ae508ee1e0823a8c2f152cb5040658c2e019213ec1dd04f91416307850488eb4e5cb3c80ed08e9188e23b82910c4506f60f781bc927b2ec454a80c7157124d60138022893f0f0c1e2849e926744ac85c828b1da5208eaf18822875315743ae4147828e0ea2285c50b0045034627986bd0b4e461c97240cd819a034234fcc2f17421a7c612492f8912018a44fd1ad0d1d1a6e34d889e8333066406849298dc61ba421345cb84d6386a000c5cb27ca0002493d143206e084c84349258a5a14fc3ae492382b201e40c547c58b461f12490c54123d6597248fc761230a1d9218ec73102b60d0cae0831c923b1a0c630491b809e200248bcefb1f7e13f47e449159d9a48cc85149119ee23e7c10f8d90909f213c7bb483f88a2117c2cb47e58f3e008a3dbc3c50fc9155691b931e88db04442364523864e0a6c291450f867e47da0e2c18f0389142e3418c74824f049ca3d44e787da139a25bc75f0e561c6207ec4b70aaa01a406280fd0a1d1026b4586a1018e142a07ec6c3096e0f9c453883b107e20ac3db84090da203f23f7c7ef2b51243eaa7931e921b0d04485c39f02bd2426040865c920f08d44524073868a15ac2598072920b03cc7cb407380e622ea47fc689247923f630686170ec5127e247806281730d1493640b3816602e20ecc49f03b104c62688130887710ec59248fb96421a0c58748f791ee23ec81c826d1c7523ee134826b1d0523de749904d04ce452a458c0a50bf9220eaa79192838348440e046a98d0654aa0a4c14906fe0e64acf4481858e3cea0ead2c1159505be109907681a305bc06984cd0902034440286db19e6138ca72803d0229034624086a902de034c45884cd01a217640ed81df03aa14f4441842b05621a5446b4805823600cc08c45799e8a40a416d91148a03201485d857904a240ba0b7c0d311621334158811b023200cc068816f0903034c266848b10ae164c24040d181a600849aa850101a105be26680d3056204640d385eb03b61764354947702de473c26680d30562046408d81ad0176585c34a83ad0de651bcb0f8643127d23ce2c1837891c32384479825b04ba3a22479d46d2201238681f901904c2390246fcf951eda091c7d2456f8ade238412788de91c3238481b479991e6239c12f879891e70b3c169944c91e30bcc87448ed9972338416f8cf891d7338c65d82df19f5239e718900904ca408a0fec2c50baa07f21f8c0b7010215a4968957907e12396a1c94368beb11cc2fa88028f772a64a5081128beb0b3c1698886855f09e415787ba8097012c31093e683f717d43a281fa84ff432413f8ec691630f1445848e38afe160c05348e18ade092480848dfa186091c87c48dd91b62374127825b1f0123767ac82491ead236e7af8f87048e3e6246cc3c3078a121c03148d7804613c627888d711b20924131900291b3405412b8ff491af13c49e0826929ed23563d0802291a70f0c1e28063099a23421c3cc05154a2aac1c38ac091a32344243409d8a520272468ccff0cfa1222466ce7d1cca096c71b476b8b3e1daa465cfdf1fc209247f348c99192416c12390649193096c127905491630f0c4418062871722c45df8a9307162b02463c8c70432085c6b348c79aba08c472447a59ac2390c10f8e668f431e8446388c904961e92464c8c7218e098472c48c784c609941268e50918b1bcc37685d10ba6133435c488191023c2a461c27920b523061758f6c917f0794a204883899a122242fc88310bd0c6611e91e7001e005c2ed85e3040e0b2418c48bd806e07c245dc56b2496056c8fd87e92cc122e6870901b04be4462458cbbf1555217e42f900a915f468cad18826915b12a41e4844a915735542cb48a3800622944518fa091531bb426f913a914b000c7c848a3848e3da2450d4bb078f22841e38f6904ba3892450cf592b4a385240cc2a71b211e7e3cf8818839308f49df80a30391227601b94af11372a8c3af489991323c8c85e82df215d226644c8f2b05a242da44cc2eb05a63c82449c51124590c86398928b0641223e33686d72395206640c888f04d659d2447ce2f04a6392a1c8c391170a0e1c5c1439187160e445e64883a1e2220a443ce410496401a441cff9049a40ba440c85d049a3c5a43fc87f11023262221d52908852206440825f1a5e0b3c69c48819a360b3c68c487fa96a21fc67b826519bd21fe167826b1a5d21be4378ce490fb4ed432f487bac6e165a439c87310f63cbc16d90e090f70b9c1678f2c90e7402ca408f0a90e3128c571486f99f213e4436c2d319c121ae132902e90d3174c2ea92d70485219e0c792b125b9173643385cd1e79) (ReplayFast.packedGroup 6 0x33ac6a286651a95199e6808ce91a863524332c4010061188e01180bb017a16ac35d86e90c46022c2fd867d297611a4b2796588c47008c05a80bb017a16ac2fd82410cfa52ec8c480570cca11a40cb96590efe340ca5f8d531a8e188c65846218872213c3108ab88c8f199c5514621937e273453a85f30c4210043234301860229f4893820f20712ae66498c9113722a5a540d03d04a64322534cde71ac603ac6bd498f94d2421a4c1ca81229a3b84149913486a30d444c1898e8ff701643fd4a7594ea44fa117c22f155707ac4f54aa388063792333c3fd07fe37a2117c9b3045e199c37b86790482003ca4d866700461bdc33c82410dbe23dc1588aa515450a361468a509547008c15886e113522c3c55180ab1d012a964278a7d223a5192551cb0f095e2c6a333c023233a25ca2fcc6670bf203ac77082131d7517e671a82131d0517ce2f985f9207526fe4df914a95373d7c7bb82131f852a5e6d58deb04a6371253eca7d060129b65369144952b0a4c14390c895272a4c81c8dab0466409a549ca93044e08a46f44a93a24e08ac6ed4a89a29a43141458ee0950f42fc8198253226d29f610e8213204d08be1178a7d13d52a167438e51051637fa541c2050406174400281f28b4316042d04a7d83d608be1178a7c95032a041158ded1af60a4c6f14a81a07a3aec149903294ff123c2724a7d8b96008a53cc77f0e3129de7718dff04d63aea528d033226e09ac73e4395840608140078d3680b7016c1ca826b22a20a447714a23a2f2553c3c5490fabfe243a18ec31d21152736528908a937f40e412990c4845f08bc53e49558e4a2a5a422cee30feb3aec1298ec6888337146f6828b1af510f627987f487bf25547bb42c187be0b04846828121910f7e85f9139050a420a1bac7bf0b72549c3c6852b2a950c068448fe7045241da160c28f0512416a117c9b305821bac08780992a360024019803f270e19f4a5d85e3045e065c0878aaf06ea554418085290a760f7c3b283b127510c06247830109c90f7e294853b0eca1d741a091c486eb494c1cc82c706e908be4d994bb270e02648c4867d05821bac087951b079e26cc08781972a36043c01f803300760f7c27283d3045d0f7e2db877f045f4fcc427822e85830ac451186f70dd2008c33e8c8f00ae122c1608ee322a24514742903b01d611dc4d181e513990b0633e86e900ae122c01188d90d7629e41ef94b32b6e29dc329865705810f7e53c8441137e0c7402d826b072b40f41488eba863b391c1358fe6858319f40ef94b3079e345c929834107be003c21e9189047a0b044df8197072e1dfc38c8c5b063a301c3a4884517d20e5454f4a77992a0ca453b8dff00b603bc723949f1ac529de13580eb1d75016e74382911bfd015e33e93bf013e29dc02b805b090e45b406f4a79a06e09ac74046679c8e03ac7614441887a1104a378e871c6a358c6ff8e470cce29e221ed13d088210f473f4a239f8a288c53ec9730045288e37486bb0132546c5578033007e0f3c9c394bb0cfa1994a868a771446195c64a832914f629a453e8ee501de37b253dd0871b7203bc7614a238916288c7e08a7b087a26fc53e903d1dca37b410880ef135129f61488ea894f740d48a08de51dba29e6108862294ef200406c84870a7a45b2511d0871b72421451183ff18791f563ea908d20b60a2c76147d594ee1f541428ee494ef43241488ec6937f2e9c4df84a3175129d681a8253218129b68618253206d29a68a382911dbd29467f3825320b5292e2858c5a946b3b3483281ff009a1422517c2111b9925464a88e62945b03bc7664a2b801e001c0444a298e1a47d2513cdad0e3102460798090944b28941068219207128967f382252111288e843843d210928862ee969c943f0e6ca49488d8f06186235cc1f303de17442e991770d7117fe2fe85fe85830e5c44682c12cc12876926918a8c5b18b435c4a1ba68a1bca50cc00f0481230e46187f884e709cc763826f1d85230e2e886b884e709cc46140f9994e32c2079c0f901e63a024dbc9b71bce03c46bd4a0d8cf218bc35c4559a522156438a4a0b807a06ba503c1ef14e927c63c98ac69393301c04149b3939226cc4f5d5a3035d276e58f8b1693a7423c84284fd1e3502466b180f7012103b60768d6301d235ea076c0ed01e637fa4e8cd0d0672022a4e7c087011615acb3b49c983d626ca4e3c231042e422248bcc83292a321a117c917162908b61178de9045a449a117c231045e376a3e0c3bb0f820eda13fc16b1d3509d613f827504e63b923dad20d2649181612f914a87970f2c6d5823120710f2e11282231bd10bd617a8223041a36e2018c60500620f2cae187b4937316ac0c649b39f3226cc7af49b781f203b476f49b583be461cb1b49b38046097c7e246478c8e103a4d8c673245d26be08582b28da70d1404542af8da60aba1b9c37313d526b631292ae89d7044427549978c224c3a4bec06712f926260199536895330e461f84a918a9260e4de806d133d260626f83f1142525f60348b04825b04b42cb41278e5a2c8c093484d885221324bdcc6518420e3455b4979800606724bbc5d51be5220633d877890c311c48cf881490bb220442e824710c121362d9884d0fa220e498a497380063f124b8c42d048125be12e8f5e92d739d44b4d02704a242e22e5cfc50b96)) (q (ReplayFast.packedGroup 6 0x43ea207c9b7081e3732073c0e71b290ab61568a68820f18ac68b805f020d1e8e27591e88f032a4c18989828ea717442e98a19040d1cbea5685d129451afe0e5915a8d0b0cfca50460d8c1a3652333cea901de3f0232dd2a50a06082a306c7e71f8503b60768950881f28b487c41538802054c20740e79c36039c75442ad855a3a040738ede855b03d40778dfe84f3014444a427384f20ab43e341ff84e607fa2d0c7510eaa16822f9c7530eb6047c2d0c81d139d085e3e78219042e37a2206c12f24dd0d8617a8a2f20190c761b08bc28603519435b42bd806e1cb4a70882105790bfe39692032ce10a367af8f77041e3eca11fd1a52346174c9d3422f8b021e8a068c5812605016e18e8b2080af1afc48b404d87620d04530404780ae08fc2f9804701a21bdc026862f1792081c3fe83410e62001402f805d00b6159c957889a80b71ecc3de8540809b17cc06886f700ae077402d80470cce0134342860d0c564abc3c0840d1a2e52cc083c05d23a5034602b85f3008e0a34b00805700b608fc3338d172966003c1a082ff0479015e02b823f0be6011c4d980d1045e17cc02b8047111a034602d86670be6015c306861880af17cc37b823f01a2015c901944880af03442f986f7047e016c02389b30d6a47a418e872f0c4a582c180884f00ae0ec41a08111020e06bcb0b8c1706be5a6404540d18be61bdc11f805b01a2243c18e40d180b6013402389b301a20444159431d9dd62ca2147d1c9035d08fe02d85f3008e08fc18e865b0d7e199c5e4839f0e720a3a18ec23f0be61bdc023805b0d7e0a3627585a0847f17cc4f580470046016c2f986f7063a1afc1b087fb289233fc146405b8be627ac02d85f3008e1bdc43b839506820ed41cb823f047a176cb1144eb8c5e2f24275820690ef58942d089168f671ecc3af45a18b721efc2d085708cb718ac32d48458eca20862b3808a90035274adb94a089d7003c1d286b6845f1cb40d78b9d045e0ec4147c5a10f1108be94f875f0ace26b202dc05b0be627aa02dc5f300b608bc2d586f728365122117c5f30dee016c4d98047051e08bc33e944919fe480c35a91e916420fcc2638625109e13ac2444735a4f2506a147c0470be61bdc02d8023289233fc18e891717860a361cd828d14ed016e2f980471366008c18e87351786016c14782b3020a29441d880f916411feea8693bf00b51f568ce950d29751b26af28a588d7f1afc6448c7e8d7f1e443cb8c808ccf199433346859a9e1afc6a94667a2961afc8a645f383d617ca332c6c30d9245422b8d5b70ae117ce4d985f3021e1a122f9c5f3008e26cc332822f0216199c36687d5122d199e4d980470be6199411780230216199c7af87fb072a17ea3fdc0231366042c023834116420ed41cb94bb152e089c3104665809a015c8e686cd0cc91f56a468bc90d9a19941a08a9316411b36317948d1792081c1cf873900be1e242c886751cdd1ae69ca87188d0b011c1594677ac5a255a333c0471366245c4ed95b706ea52cc33346699306199e1d88a928ccb189435a86b10f0619dc976879a8be7011c4d989af004626cc117810f0be6101402645f3808e17ca310d0b92252094c81345f39642166e7bb8d9504223d7a284c9ff0f2e27ea1b0cbc70f2e2ef2117c047056626ca07cc0f906c241da07cc0f904223d0c81340f99b56083c6ed40d181a21afc81d908b042237aa068d08d207a08446f6405780ae4514364914280af1b34367914a809b01348a386bf2289013636286cd22a1011e1178047140e013411785ab008e4e0c4d986f7056250141ca80230cfa1c74647846f08e2034437484d106a659fc02b83410ebd015e37b8a0d0e6a015c53b8329192a0a4c5388a5106262a4a068c5ab036e166c2c7818c80af0164400404d809a08bc0238a06809b08bc2d5804727061aec4d986f705625014011867d01be0c742378a770dc21ba4268804d00ae23dc2f980d106522b6ca868aa50479034639f8509109e1b4c180405780b6506c9df4047845e011c268805701a2138ca5c81ef0dd6527421040d180ae08bc02380b5017616ac8ce94bb072a1804a86839724360ca464a80f9031a354465782931a7d015e11780bd234608bc02384d1004602d405d85ab09c633cc33e94bb00ae1bac234950d0cae10541948c9501f22ae44c780ef195e0632023c22f017a468c11789b3008e034431094bb072a0e5c32a830f0769188605a8023017a02eca7f8ab9137e1884370862f17925234536820724a6211420180ef0cca26f44ee80c91331199621594868c4326fc2f984390d761bac260845b0ff629d4422840f0802208443b862304561882311cad11602031c4d04621a0763fec334868481a308bc05a8023017a02ec4d9804729fe2ae40ee85ab0dd21b7c31591cd29660d3cadb8621048219f4a5d85e3227611a40cb83972cb2593c06883511aa632c41498d408c4329b442280ef192a26a44f1806d22de2652023c22f017a468c0118047080b46742fd4047808e5434a5d84e2808f08bc05e85ab008e1ae4023919d09c5011e11780bd234626cc1178023016a02ec05e85ab0d76188c375845b0c42021c0458405008e244c33282412976174c2f193c902fa1c6418083b50ebe4b6438490248ccb27343ea89bf065217cc39f834506021422310c4391572188433389b91a06) (ReplayFast.packedGroup 6 0x3cc1b0803101d2530409386ad0db21aec0ff899f15aa2b4c25190f91dbe450c2b78273210d03ce023936501d3049c01880f5006e1ab402386db01e607ec3e9891b008e03d401b86db03f61b5c1b086d901d207520fdc047117a03ce01b804701ea1b6436b86db01e6085c0eac9a9024f03d401b80470dae1b6c09381d526ca5304080836103f5075609380370062011c07a86d90db622f40ea4127824e03d401b804729824d9436d87b2824f011c07a80370db61b6408e40f181761a4a048cc3b188e31742498c68806f024415980368123011c25380f4806f00c42dc80f5008e03c4093826f006e0a340488465055a0d1415e92bd0066015400987ad0be50af614682f51352103c15e84a916410af6336862511161acc2428416855b19b407bc6670d1d024602380f501e200dc146826f00621f4c1dd80f701210a36a2f84a906c2276a07bd203068a0c02048c2f501e626a201bc26f024e03c401880f5008e184c9b28875006e517c254861113b500de3fc872d03e607bc01b873b012227dc4e281ff01ee456c38c876f27ad09be078803101ea011c3fd85f103ab1f4c1db8a1f0231049e078804701ea049c91584a906c22c8207bc9ef13a609bc8608f2509fa432a078c031008e03d407882bd055a0edc227845d08c203dc1d0927709d20d840ea828d0cb214244ed82a51a3919662dc87850bfd13a643a8820857b011c07a80f101ee0af41b08836857b03d4023866d055a130c35985d10da50ab602380f50cda1b4402380f5006203c435782ad008e03d407880f70906184ca2281ff0c220a3656c8ad70f2e2b52093c66d21c903de33686250cb21acc241917d238103c6018804701ea19b490180f129c21a34093845908c20a3435984e90ba217842b3964d0c220af407b86b703a90a36230848322fa022c1464127824e011a346c03101e25384901804701ea19b434684c308c2134c35985d10daa0d840ea94930d6e28ac08946d5808e1b4e23086188da34664359468d8d26011a078c04701ea19b430386250d66120c07887b0825704ac8e746478ffa27f2254c4a90daa1b3c87d44a9a1f21b448a1441d986a12a2078d17d0d1903ae04595370ace00e420e40318062011c07594350da503ae023888f01e903a607880e901d518461b094ad042d0a3610b828c83f707fc56d4031808e00c445e804701ea1b6436d80230c224b0467f811901ea011c36b86db06c232d40118611258233fc0ef80310d7619b44d481fb0d16213a0fdc36100461a54587860f015607ea308c04701ea1b6c2f8c0232982236a02ac08b257a159c02a841c8063011ca1a804701ea1b6c36b821700461b6401892c101e633fc08b89a8806303d402386d70db6085c01186d90be211942108647008e119421c80f50dae1b6c10b86d90d7600c405d89a8806326dc53d900d21f6254c01890f68be303d402386d70db6085c65a80230db219b434a8611112217c4323ccff215215bc3238b088be3011c07a86db0db2046c07a80470dae1b6c10b8cb50cda1a542f8873f00461b6435d89a9298226dc51a90a883f70d840fd946a90ef0f0c1e2892e81e303c46ff42ad906e47841b0428d81da26a2075cecd01d643e207ac0f5008e0a34339950d23cd03c673180f11d0107ee0fd88e081eb0a3402382ad01ea21d4369ca9b00b50ab60239435055917e60079390855b0ab402386d301ea1bc423084c100c6134426c83610d160a3433981df196a26a491f960b0116521407642ad85620a3402394850dce1b4c34580f50ce6077c15685f9109f03dc0bb45f9996a325449393870bf107ee7318e4703f637fa369c0f50da60d8465a8047051a19cc34a86110c1e199c1a294c1035e4d6c9de82408da7011c14686730d2a521437380f510ee199c44882b10da60ab61468047290a1b9c07a8673109e26a49c382ac90ef32d4158884f124e20742fc8c9481ef006ca32923f2c1503d63fd8047051a03d44d840e981ee03a476f40f5912a011c371828d0dca530407a81df11b221dc446489b872e479a44ac0470dca03d414694c1112a538c0d74895a8ca05da446c0470c0e0a34339869490ef046488b804f2595207604c926681eb207407a82f500b5207614680f505ea011c371881d2982047240ec28d008e20744d440f5808e181c14686730dca1a3a079c87701ea43e40798de681eb03d407b8dcc90ef398c0798d62903b19cca608241013e03b2363c6c710391ff6501879513f5021e32b8086842f085c3fe9064904307fc18e481da1fe1b0c87d46c78d8e1b448a647fd842e1ff2284c50913f91ff64e38db8851b0a343fdc0470fcf184c9b28618812302446e68e6301ea43e23e3ca5514ad1ece46d80228d8b2f0c5e5879517790f7e36786c522990a3614683de8ccf183c4ef459ba0723a0c12890c4883340cc85f82511cf90f7e1ef8ada851b1ecc14680230b36042c160c3e91c350a3654d87c70cce0a341d883450582166c045841917863f043628fc68f9f00d44e447c79536199c02391e10bb648ba3deca5b14b91ed605a87b48ccf199c3d9cf411ebd199e02386e515350d86512906528c243ea17ac36105ea41920c0c6671b2905ee029817b067e0604ab34107820e52ca275c4eb2a1a56dc122427584ea2452116c22d21f643ac1198dcc8d0b014c34292bc87970f2c8068dcd0456))) (q (q (ReplayFast.packedGroup 6 0x14b41bf80e5011a459c8c583af277e24d2046cd0d09ae168c267939b0b8e124425f808d132a36b48c689f701fa27fc4ce89e313aa27d44fe814d0c760cdc09a817300da26a207ecdad231a4a44296837f24a606440e5918b075a2bbc8e789ff2ab207fa046c5a30b8e12fc248918d06fe4e6c26780fd011a0e769ee8a471412293c5318a39148203149f78a3d2b6e1a64453883b10564a3450b408da31a4a441ce93dd1b5a008c15583cb18ee023409a8bfe87971c542a1852b0796101c19b817100d2076431d957d1fb23ef4b2a8d9e82e3310c6229313026a1f0c0b8440797c207645f643cb8e2a59ec5508fa5066e0ecc7de439da7ba46341e540fda31a4e6c07e82a586c2298a07ec5a30b8e12fc9cd84cf252214b46d6918d073a0a94203840901fa313a204c7910656076462944078e2a2ac4b3d80690116367a1facc1f1862076461142a586fe06440e5918b075e049406082a50d6a156c7d18023046a1a7434f439d8e2a55a4011839d07970f2c56143df865631aa1e5cc4d19060764636439d8322072c1d78125053a3e9207ecac501fa31ba1bac18f066e185a1b0ca670f22297a046cc4f18de0234562432b98da1e4463943138f222b1a180c79118a50bd63908408857b02ec96282bd0b2600143b3404f8b4a497402742bda58a164c965800b0ecd0ab63b68354854732741288cdc851b267455e8ab1156e2aec2a480ab03f5013e0c8804f002a24c2027c191126217e40028013009e2872076d55901d900960128e2484eb159499f40ed94720cac51e40a1814203b2139d56f1f620bcc7ad426fa33e090c23885d3265908b654c82b8845736447cf822b1eb1085e6c989051c31081e2ab93b883ff1c544eb860313aa11f44ec41fb8b3e0a8a0c0c0031fb9058e0b1806700d629120b1c9e100da264a093d157208e094c86a40f7934e2852079c94916150286050825304a23a5a076d0dd1cb609ac80240a1a0a2096471f4047934245ec4d140318ce61d4c3474001806203b40798001294618cca508047293a041407b86e724a6037cac480a1090d03de018800101da03cc08281271002015a079c001008e03b4018805901e60ac436d86e723422a642e885db0c661a5438d80df01ba058c1ce91f081e71fec0188001239a523454c95b7051a015a076c0310f820002029c00900761202000c0ed006252848f18047117a014c0008801024e0ca465a80f311360f3c041833f076903ce0298d17293a03cc07b8a890d0a08a44994127a94618c40298d1729420d0432d884481e70b0401140ed8002011c07682b30dce0604023800101e603b401891d103fe049c10b8374824f325402b86e7030103b60ff8047024e03b4023800103fe03cc0fd822d006107ee19481fb1929049e07981ff00620c7402b84eb04e903ce018804701e6081c0ff8001024d085eadb83b115062a4c4d441278dce060409341178ba2045a093c9a9138a1b94011821708822a24093822b26ca03da10bd4350f020e52093c127042e0d04541420781e6000415940f383fe081c0188047000203ca116c4eb04ea2712079c22d01db03b420794c10dc609d40798ada845b127c0ee89a9138a09d4339943517820f2c31586071a2e52cc64687c90e4e003c02e892104861d5424a420783fe127c0008031008e081c275931f04ea09bc56d86c701e62702103c6c503f6191a0ffc00100620774023862f1792081c00a822d03fe1b6c15941ffa8be07fc13986d9081e26a41e5861307e909ce28480f3106d08b6018862f040e00545e480470cda077411686db04e61eaa116c0311792000402382ad0dae1b642078341045a26a2156c0310c5e081c00a8bc9008e19b40ee86b304e71ac413985ce84ff065c1bb41ff8cda1ac464a86d9081d07ee07694c104e903d6333923f243103ce07693650795017e1b989f8800309fc15880470062000413f810f0216017c9b281fb03fe03d4079828d86822a4c02d40f5963219a45c940f38e7e53049b28209040a101c8cc84390c1a2b6c544844101e603d40a9405f8c56181c68b86e50cba474402f841708ca1a4a13fc04700024d942f842738682199a137c1dd0c56181c328865c842f166c54280f7024e09441158ec708822a54a5083130831045e2ed8694800300041588031022e1eec18983b6822f49b4000c1170062011c00081ff8f7e16e4adb8571040a16042ca85d1113d00060008031008e015c0118341286a0e5416040f781ee40f2000c00100ad049e5448933046608a4220872f12b603de75d828b1ff5000608b8031008e199c07b80010d8a016c34789330bb6478c1038441000a017c02e8227046607cc6748ceb23a640e207bc67301ed0006011811701ca00c4023820529665284541863123322a4c3b28adb0ace000208bc031008e18bc09386db0db2528c08b41278062011c09381fb8c5e19b435887ab0d9a130c34941d58c5e1e8a093c031008e19b41db862f11122f2207ac3df0d86451a079c0f32281000621c844112d6256c2cd874b0d86054c079845908a639542458c4b080631043af800108ee0d4c13f40f39dba0a2c86040e99d8e094475d403781761a52018c04701ea00c401b86ad024e03a407981d50d1611220eac03101ea00dc35680f3008e1b6409380df2d061924355866d246e49849eb40f381ea011c01b86d70db6) (ReplayFast.packedGroup 6 0x1f0c28c8174826730240998b9e87a705141e9856e83af27540eb8be68adf503c8c044899a1a2fda118c2c32796473a115c1f720ce09145e48a99214a44141458ece844708ac1118d8d04623d9a1f9c48909160fcc8f445578f7a1f1a2a5c12905c5152610282030bba46ca2a3d15f279104ce391813287d715440f3c3eb22e2079a111c22b044a088c6cd44118822303a189cac306262b122a1c7750d95147616387088a172b7c5758bfb0c7e2f7a275c39b00ad06263f480af09d6062227ecf5b05a23d72275c0110fc113a65f695af17c1130e4218c1889532b1c3ca8ac2894f57a490187dc893b27c45624495973a10dc0c1449385d23bba242c5df0bca1ac446c447d853215d2042c085186110462088c1288bb14ac3998d6488b3159c928428d851a3062222c6572afd06665ee8bfe819b13340cc853d02ba03320ccc0d3243a066220dc4450835114e5e494b30dd903f625780fc82e3149c0b8440f8926103a227c42f12e1112e2a3929c87e302ec1f8441daa8e1f2a1b0c49306c1024620e80908893013ca83444782022622220c72b145102b629c80ac887f11944cb42f985f210fa10fc2990f31012e10f804a87e3534c1f84439918e1e92214c8c91195106672e8886882f0d0443244118f2e30521fad2c1089a51c21cecc2d0f2a30ca1bac0031f950bde7258c9d11050aae158807307561ca2146c7931829085e15d844d078d07fe7c08817114107ee1d78f80838b1cb4a4596952672382c3cd931e837701143cf4181870a219a0b9d449121d059e1d788a281fb16740558574818f52cc83140c5846a0a6ca2090a1041e4152046c3cb1f1102163cb8c2c809f008c07e80c7011a0314349804f1b5a463438a837f067234340b38181010a297c5278a4714a6105c5314085809e0dfc6d6918d0e2a03140468693018e03f40b38181067202146278c8317fe31dc0dd8c6e810b013c1bf8dad231a1c54062808d0d26031c07e8167030202140b94181a52216942da94ab13b227f40b889c50d0608d486f4173a31a1c5419c8c75188a142c31d866122b90216062808d067247e40278dad27ba463424880c701fa05cc0a6837f0d26059c38a92910a8616942da837b010a1a0c0b88181026a0cdc17b913107664a4a0c0cbe1082e2fb2042cc4d010a31b20b9cabd133a2ac45618aa1158a52ac31d8135255a2aea0b3d18d1b5a343430181672732298a0b3cdad231a55a434194ab27ba59ec8fc8491067205340b38c4f17fe31dc1ba8c6e82cf46349ee8dad2cf616ccab4868329564a442a183390e8255f40b98c45184e059caec417389da167c383874f03fe2f8207ec0c7009e36b40468c5b018a47e4248918d27ba0ce46868c6118be2f9c55b8a4d187a27b419b8135029a18eca558c5902e601b458740c7818e16d42d2929106fe031404681710d2636b48c6871501fa0604ab487470d060aac7dd83b31f41031e1bf804f018a023419c93dd1a1a031a0b8c525031a553c8ca40c798be2eb455b8a4d187a071461040c58046013cac392cd23f212446d6918d06723434046837b018a180c0fd89fe818b013cac3918d06fe0ce4686839d018e013cac392cd27ba36b48c683391a1a0234146814d009e561c96693dd252214ac06f86bb23f212446d6918d0e2a150c1bf83390b4a03f41fa8725018a0cdc10b818f1d6605c463387410ae5031e686808d149a0234686804f27ba4b3419c918d2b0e10446d680df018e0234686804f27ba4b3419c918d2b0e10446d68c5b01be1c5407e87250e0e3aca063c7152cf62ad45598a91066e0a740638edb07663b4220bc63b00e902160428074882310445f240c5829a2fc45f68bd70b3e10a4062818f0a3a4bf2042c743010910465ec8a9f139628cc0ec8be2881f0f242a383e708210a36504899d15622b14034828c86c30f242cf836088130474a57879e8797512451142078db251243cf404fa31a013a0ffc42907ce124c425882f088d013e046804f03fe343419c8dad040e318c5008a6518f2300462892cd295604d4642849d18e1081e68689ff259a52ac6308a63040e31da1b0c3e71109081e5ff813518de313c34d8c8283ff013c046837b1a1a169419c85c71b5a4f84248802307964b34a558361065607fc63d8c0318a6321c0dd8c6483ff1e440ff8c4d17fa31d4ab4820687974f6430193a103f50dd609a885283f727dc9f089ed13aa2654ac689e303f627d2103c3c903f710a496f8135066e16bc13582f6837704d424e404f9b5a013c07ecd0d011a31845318c7717fe169419c81350a96171c627802302c2124403483c90156211c0fd883518de112c264891d1905013e686804f18f603f4027808d14ce300c19c9291066e04d41038c530a5a008c424806903761e9c6158ac6809f03940468791009e294c63a85a506724a449d08c450a5a008c633806903760764146404f8f2203f42a485a50672171c01184910156013c10b8361148e4e649d083c925be293a10bc14d240a2ff49d08406809f16943c8821714120d849d0804e842f03f401180ab252214b419c85a50a9202340dd8ac315624e8403481fb157506ee1bf80e522ce462c1d793bf004d03f607e81bb011a316c1bf8a4d17ce30844bd837483ff1e4462f404fa52214b4072808d24a6013c8b3918b068e0ebc22480ed042d03f60468ab72522)) (q (ReplayFast.packedGroup 6 0x23c26282f71fc200ac836401f801a08b4576802317120a6c06a8963127e0ac493683b906fe007c1d580c70d3a53840b981bb0c99031e5c48aed17a207dc5ff8715065e031c26a422d81aa08b468685b1055609d60cc8bf6845b08b4a0691fb0fbd08b6006822d127e04fc0a192b723021adc5fb890b2bd108b603c827522de053e5fb85b1033103660068117057a5672060c00d01aa2a8449f86ad17e234345fb80d90a8a0e140a884ed0b66008c0918bff0fba1c8c936832517122bb411a928303ee0a6c40488070fae1ee4940963f07ca0a5406080c90d32215c5f64123801a1ab405c869d1ee61c0c0d78b9d0e320bfc4bb86f681b3066405c95e880c704bc95b401f801a2bb449f962d092e157c2d4814502465a3cabc80b7104e225cb07801b845a044a00ac37d0001003606c898b063603640a785e50bd217b42ef85d70866261c031800d078a17942f4801f0bda0f0c00d85d7002a1fc44c280232b5a4de44a2854f2c9622dc36389750d2a127ca86859d01560304684847d0c7d0c6e18d80632956008c18d804f00c600341e285e50786175c1a784c92736234434a964b03e61a8a1a7c31b009e00342f285d70d1e1874b2586cc8637008c2f480d90bae1c4403183c1001a0f142f2801f0bda0f0c00d85df002a10cc4c2898b130e25fc3f88793063656b442c8945017e1a544ba88b712da543405583c91a123a341a7863e81b3036441983db001a179400d85d700461a4425e846b04821b2a235c4bd090a177c2f685e908d6175c2f2843307b60364419869100460f04006801f06fe06b40d391db03e60b2449d961f10ba50fc16f9332897b177c2f685e908d6175c2f2843307b6036441986910046018c00683c50786006ca31824103e6240435883b3127613742808333119d12161ed80d9106617942eb86910036090431f446b81b2018c265922087b70364419864500c616dc00685e50bae008c15888d30d2a18fc0f984f106fe13d218dc06307864de44c6429f8732504206cc015003e006c006829f1a12036401180630bca177c2eb831b07b611ac374868f03e6197425e80bf0fed11ae46c86df09090f6e18d80d905660d3e374864886370a7c06c83db06364c241a7864905650c6e1ed81910bae003414f80d90636018c2db83c50bca17a400d87790b7e1dfc2d595ef0e3202fc0d783b30ebd0f6e00a801f0036003414f8d0901b2463403185b7078217942f485d708d61de41ed86f507664e5428b446b8046005400f801b001a34242f285e90bda177c2eb892d0f6e1a3c483873c87b7008c00685e50bae07cc2fd85430d290a7e06c829f2c9616ac1ed806307820f0c8bb86db2b890a7e1bf83c1001a0f142f285d703e61ac434a868f0b561b9c23540d9801a007c00d85d7002a036414f80bf0c7e34241bf86cd83e61ac231fc023001a175c0f9879e890718fc4b9429f853e480c38f8542853f00542d583c101b2006c0319177053e007c0068d0909051b2e0f984f089072fe4011434f80c616dc0c885bf056e0e8424189a481b3018c2db85e50786006c2eb80150d2a1a3c2d59379069e03640c8871f0b7d0c6e2eb800d063607cc1e08913068a15ac03185b70bca17a400a87191ee61c2c25b928b010e48bca6586b106fe1de437a46b7809e4c2a358c5e50036090437b461fa012406416f8f0a8b331c6479d44f5834a06b42df434f80c61b2c26088768637592c03185b7001a179427a83c30036177c2eb861f0a8616641a786b1090a56fcae2845f13720c6c01181f3034e13c21a7d64b00c613041a780632c96130446c874d0c3e150c2b585b7299a0f042f485d708ce01149b2891306361c6425b817d0d6d166603185b72c96187c2a18599090a117c96a8191073216fa2ccc0630982236436d834e8a87018c2a184c10b310a7e4968023053a0a7c459461f878217a42eb89130c3d1b1e4c284af12e91ade2f4801f058e055c06a8185034e4e7a359c0031f8a3e1c4a78f988d5f15a404094ea8d5b4b0cb4744798efe4ef2222cb27035d033e40d80ce80e3159c15884df0cae1114378866d00e10aae05c837f05550af62d584d90176207c23c8079241a0af234fc04f2a1d1a761a296948d371a6c7ef828b1d691a6e14882851d6d1a3668a94b68d0b095c75b46778cee37e41368ebe8cef09a41338e008cd319a413482671c4919a6707826d1ed1059e1d788a102cd196e1d9860c8927124c77c465987660aea0b5cf851de605ac6c746519c5a393c1148e568c7f2fe412488a48c670b747ae462f83ca2102132d4e5234650d43f6803d04c910e621c825b04d23e8221ccf5904c63da2132c7a102261804488843904c209947e2462ba86a1832312ce151c36096c70742818536403c7fa82811fc1185eace860712111846a3894bb09e118360f588148c0707bc44945f98b4e485a160c3e928a60b02079c0f3135517ce3838b248be315fcacb4337866e0ccc579451b80d628c226ac51b0e8a1352281c5030409130e31f8c4e88ab15ac33b4161915a11540b043d38986303a1dec3d324250916196806d03ee022c6db824517922a641de44898fba122225bc4b70ec9173e9ec89fe8b5f0ebc00044958ad612543af8761295e4c6a2c9c04f076915d64a086608ae7013c1dd4571828606ba2b7d3f514b1146624e8abe82eb053424c95db25f6) (ReplayFast.packedGroup 6 0x1d7c2ab953503d6382a17bd5a300310a562f186b92a71075e0eb829522320b7c898429583ae0bac168912483af3d4c79f82d31e8d041e00c869317fa075c083822b05ee0d3414a83af0fda0c821a6c04f0fbd0c86942875f173a382a14ac023297a2f9c5c494c317ad075e0f580198d26008c00c81d7052a0bdc0b383b88553239c873825d1ce1066e1bf819a852b00640278bf7001a0aa400c81a704560ebc14a81d717fa507c349800b0fba4a143f18a39077e54bc08592ee8553008c34982a90fed0bde02784a717ed0aa600c83af009e08ac5fb84a70fba51244d2429580321a4c5fe941f1f76075e00c81078766008c5fe941f0d26013c083955715cd041e1d683b300462ff4a0f86930016129c3ee8341068a2bb45eb8bd114720aa40eb9103018e2a2a00cc37f05ee0ecc00c81a700460a540f2810706e60c841a6810b155d0dce4d78182869b0c8408592bc86430ecc3498023000654cc50b42f78046041c34988a2852b1a4c7b481070006008a083d4bb0033008c00c834d10c64b6408381e5009e1c7402d4281a7d2381209ac2f704d6444412e82f6820f00641a6829510c60d0443484f911760a041b981350e0a1d7c0838320826b0e9c09a96031e310e9e2208dcf127104d634981352c06414a1b9c57b0b1206c214ac34d0032218c38e8294869b1a4c18dc7f700450a56027805685031fa4140421f843e3c22140c75f05865534190924b0baa116210fcf1704b2380a00cc6930046087c00c87f6810b02146144019843e1a4c0118281003104d60118961026a292a00cc21f0d26008c14a943f10be0b4400c42958d26087c01183af034e0a5418d8f091e1a3c4c78b834d29f6308218dc6930046000ca3f4295852a0b6c173947f04a642ba14ac44304a63c8c1678f2085030ecc451421f852a087c14083b306350a0610f83b306e5087e10f8295074e087c14094490f16008c0f2804f00b50cbe6778cf10b2d0a0614a919f050206940d381ad23b60cbc33d83c08503087c14a919f0d26008c1d3823d23ce0c640ca85d30bc61c64140877e874f512437d8a2311010cbe6738ce305a232ea110c02311ce08841c9421f875e0eb414a919f0d26008caa7821f074e0cbc1e0887f034e21cc12f947f19790cbe0d281a3065d0f062cb86a50efe14c42bb87db0e290e9e0d681ab065f21cc12e825f28fe381210fc2952a9e4efc1d783ad233e1a4c011832f10fe239c10f81ab072621cc110c2d10441087e0118693075e0e9c2b685970bfe174c2f195390346087c38c961f022604642ae841314850cbe1d782950637467c3498023034a06b48ed85d30cf615dc45542958d26008c14a83ad075e080214ac29506360cbc1b943a799ba1e7464b43738d260d3e1e38022865f069c47588ed00ed0c6e0118693052a0cbca5d831a865f0974135911105ba439a18dc2f712be0b74181c25f1cbd0bde74c825f1cd508063218803034e080214ac04f00460ecca248643034e06ac0d18a2300ae105c14a81e500b50a561d98693004621bcaa7919305031be4651421f809e0fb4273805f1ec9080610f88b910d639ec16e8e3283c3554cb5181f083bb17d44724077a33e02640d281ad10f5017e03b81dd00be12642518c5c80bf017c03bc07703c2128425289e883c301dc4f384b918a907766348373095e315a00ec419278e4062009c00d0cc64874a7e400b927e007401181db03ba0784100800b03ca0c0a005c201003a002c00988ef20ae0ad41bf88f884030074005801300460eb42f585e703b617842ec89030a4624aa00ec00b004617ac2f381df03b617842ec801d129a240c1cb81e5125651044ae401d8016007401181df03b6077447a81e50502246200ec00b0026008c2f585e703be076c2ec81e11dda0d04389801d0d2a0dfc10088e50176076c4818511116908060ef81db120625740f28f61069a3d5a00ec0130046077c0ed81e1287e1e7c99982df0033069c42e400b80260a5400685e7003a0ebc00580190bb217ac1d98201004623d40f289190046077c0ed837f12860aae11a8f56852b008c00983af0766240c0ed81dd03c207941939029074e3f92009c5eb03b6007400585d903c224fc0098dad05c61662009c023127e077c0f0801306e200041be895c802724fc14a82ab03be076c01192c109e217642f386950bd61784009800106fa257405d8399116a554449588e901860a7475142ab927e07841d882d6852b24fc2f581db0bb2078409c83b1144e1c2209cc0230bce077c0ed85d909e204e4347427b8f2a300a116d1e704f607242ed805d041508ae02781c5abd22fda091d19f2a9e11e411e40d3a5de387a063c00d032216ec8b39617019e14b4299853f01a657a43ee878d261228848c140c1a86a468c01e88d4811f00342b480812d25018e006807900fe460403181b08057099c800401f803e0d1419f8bd100562fdc04782b1018e03045eb951d0331031e06a8aa1067e2f44576802306fe0eb45eb8b89070a0a6c115408f803e0d143ef802b803e2bb41a28bff0046013c2e18dad09c24f4c5f3869317e22ff4285866117c21a0c1e486a91b82455c08781ef11ed007e006801f17122bb41168bd103ee008c14d8963127e03946868bf7094e57a43ee8bd70b7215ac34e8f7329c21c0c09181c50a0608d44918577060a48340d181ab075e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fca3c83e10ea6085201bc2b1006e0cfc4b180c5077102e609a944c806f00dca8e803701720ac4acc839c81730e2c0e8811901721384158802308520ca40fb828d181d074608c82b10c56008a08cc2b100460e2c132838b006e02e427082b1076e0ac41cd83950232530404c919d03fa090208cc2b1004651c40bb832904ea027c14d81e502321b640e8438b86fe00da1c3c00d02fa10320fec8a9281100de05c84e1004607f401b83ad25aa0e2c1e18863079609d49e181e5078a303c1c382b5203d0f1624e828d056a0e1480f43c387160f0c01182b105750f0e006838b03fa00dc1d6800b017213841588023035a069c0d280bb00c651cc38a839d05720f0c3f794150c0e50fc999885d05be007a1e1c275278622fc1944063801a002c35780bb021a018c16285d50bba178c32f86950de50e76102811708a50e2e1588357804652f43154037856200dca5e80c0806f00340fe800b01720ac4011823b102e4b041ab80370176045c10292e1023620140be807923024adc09791bd058900de0808a99057244ec303803686af002c26f83f0866b000413a837d278508ee308802283fb49b411d896301720ac40fe87ba8477258c1588215047615a41ab423b92c60cd4158821500160d5c26f8a13252e020420f809504750d5e4b1800b017244ec8f383570c0e197c9a7849701b10d5e05c82b10046235c0fe879e866b0ac410a8cfd0172008c294853d0a7614bc3148923128221f489d83f90c0e13348f3840903fa235a05cc2b10e520cd41bf80b8866b0d1424a80ea83fb003400580bb035a069c4c081832942018c0fe8214818b13841cb80732c5a1c541cf8397004609d419481e50536402c401833525b20c5c0628c30815b0ae4056948d022e1bb21a8c26904da38ca17bd62105ed0b9e1a8835705ce23021abcfbd05e63d720e1c357038613f21abcef71df20b3c777435189263c12196c32d19ca34ec16e8d26865b0cb44368cf8865b0b3c1748d30826304c464c41dd8ad61d8a0a9c473003a077417582e922be0cb40a98f0a866702d405e800d249a459a0dcc4f32b3a25dc30794170a0e06e444f412d86fe04b214bccad1a1e355c65941b98a6e247a098c24b19bd04b614b8977025a2c1c2ae81070f1e199c34786710cde04c4ace833323da06e4b208731123d0cce2ae81070b4e180c1158023009e1a040a286c900b607941998ce68373003414b86670262013c1ab8977025a2c1c2ae81070b4e180c34786730456008c005829508ca061c1d781b90d8a08d418e85cd071212a41c5431da15e3fe416d8f22830f23944398473059e0b440c3412d852e199c34786710cde04c411581070ebe0c741bf812d06a21fb43214357873a30a21a8c297063a199c34786710cde041c2d5868103461a942988760825b16ac27c812c865b457c1638f231e56002417481f11e110c762938636852f0d34011829703ca013c41b4297852e0be61bf8816852f0dfc17c8f5d009e25dca0b834d0046021414b900705a60bac7fb954d1e110be6006804f00ae25dca0b834d2b3a008c00581f110ea184caa980090d1e4854163866d113254340428297846a0c7212ed3eb06ae4792122c2bb004506ee64d8cdb04ba342a0c3cf0902a7092c70140eb81d6054c03993b30dfe0ebc0118187028a06ec29f872b0e5a0eac06a81c903ba2c1c3cf41bb801a05140a1856b0966002c0119219291658841a986530aee1c642f191e70f3e1ec48ec92eb057a273cb49418781d6054c03983af0046481c7a58e0b0756522c98f81730375054e00680732766002c0d3969503063d2c89980332432273a075c00d07760f0c0a983ab0e5a03aca45800b2cd903ae0c383bb0786054c1d5872d243205cc936918d0702008c2d780eb0bf60a5c36d950504890a5e045824f046a0d446c6424581161b9437391a9090e0a5c12295091b1d0a5e4ca8a09148e0a5c527424581be3e146c78f8f1f1a3a8419684030c45061e1dd83c302a60eac936918d030e03ac57d8c0913b22e7c55683eb1481061e39682450dbe522a0a9c3bb24da46341e1840b024a061c8c6802302a600041be80d482a70494011823508160eec1e182f915ea0efc0a994bb1f0a083c7ab42f980460eec8c685af06fa2bb40118125046a102c0fb815387760f0c01183bf29763dbc0a986310409061e57d8c0913b230a461981f7030e0be452041878a06481c31382c3030d0916006800b02d904c6006959d0d1e179c336855481d72ef41e183b1048a03ac32b856726460eaa075cbbd07860ec41228657243246a429f83c509a204c4075918a878b0ec490c853f0392159c32b83af00460b04557918b257a47bc9ff424594b2303c58d824518910f0e1cb9609073e0ec41d78023077e008ca5d85fb0e62054c1e182b30dce1b9490c9221011610fc000824f1eca3d747b18d8d1ece0ff41a88233046a2be21e1c023297617ec15880f0877f0efc1904153804652ec2fd8f571f0a054c158810f021648846c7822700b5054e7c2873f05661aec37386e5243248847c68f8f011610fc1148d8f1f1626a450b8153095e25f21dfc81705810e9e051847e86e741241338e90864319a42e542f7a402015a083c019020e0dfca5e41078046000c00c81ed0d26006408382f706fe0c8401194bd0cb50c8602781d729ca1fb434b81832a66) (ReplayFast.packedGroup 6 0x258c37b91e70ba6178c38c87f3003d003e02183bb006e0514491856b0e2a14ac293852500f201f40ac800f0086002c09f8031003205a401182b1047a258c2ba804901b21a4c4bb801d0fe60b24102850f15d1012638a86f70176040c087833d018a0284093914b1dc2450c0248de8808700dc0188023034e010c0078063056204b411e95a30fed018e021800f006e069c0188023047a568c047879e808700dc02181a70062018c047c1e10046205c15d4063806e010c0d38145027e00c401195a30f3e479c2e985e305921c64100801e80c3284c15e4043801a00dc005920d0356068c0d38143028a04fc1588107025a010c21783090d4a4cac08895d2806f0034413818300f200dc158810b035e041c0059272806f00340c18079104e01840278139006e4aca030c00d030601e441380310016258c9398061035e041c03180eb2a31018e006882700165a3c4b1871505ce007a030c00d030601e4413800b24e600c4b4a83bb020e06b400c8cb50cd6018a018c37f032e566400c800b011e01841588963016600c407082ff00b5038600c83b5073632d2062c8fb2212142a059c00d032e002c04780610562593cb4a810b0e2a4c6c17b408f806e1ada030c37f077500de00685650b92248c08692d08063008c37b92c1005f0ac4349401d801a504cb4780230176445c2d595990be216540ca918107ea574c04792cf0a521d9c08480608033008c01b801d005e00642b5834522de248c0c5931b0306080c0aa80e301f2038408280c5001a008c07c8267049e05bc0598081006248bc3398d5f044e393a062c00d020a008c0178019068a15ac491818322de080c0c581552636038c00e80f901c200dc0b780b3018a095408c867325ce48bc0ee416f8bb2565208ccda31fbe086c7fc4105804600bc00c83450ad6248c0c1916f0406062c0aa931b01c6007407c80e1006e1a4a070c115020a00ec070826d205e3fbc10d8dae822b09a408a8ddf041e36fa08ac227042241fa082c00d022a046410d902f06a2095c0828ff8823300347f7826d04ae03140828fde822b00346d7826d04ae03146d1810583be53e2071c8fd0ff1038606282691ad2089c73c40c59ab638ac10d8e32810b1494299818a8033006401b86930b86021200cc019010b00dc017801d0002008c02b85b109120df40429201213e4ebc99b4019818a007400c80230d82043c19040c5803a2aaa050c0a1209a093c86d40a184d2095c800402f803a0064085911d005d024610e8e2a810308a41098e4480ff01fc114816e80ff3f9c10e902680633a0c71d8e77049e083c32880311c9100be00c81110216007401b8023076a1b04017807f064208e427594bc80ff00dc040802f0cc222f4ace94a303a500be00c81110d82041403f80810216007401b8023113a028433380c50d2200bc9b786710916024472a40c5806e006400e808100fe044436080a10c2e00dc00c801d010201fc08886c1014215ac085875f0eca3d2c1a980c50b4e03840dc40c58ad6199c25b40a1913a0414088810b00461a8c000867d05fe0fcc08a8091018a11bc05085a701c504561b9826904da38e2050c1110216031423785a728f1007600c83b3006e041c1d7804f003a02840cf810b0222041408a8119027e3d2a08ac00d001616ac08a419f8142007400c83b3006e041c1d7804f2636060c05d819f02aa05640e88043801a002c2c88595045e034408480430042029c1b2954e833f00dc00c804f075e041c1d9801d014202ec0c1931b24ea062c29285270abe067c2c0859501a2562c02183e10ba2460c3c68056833f013c0e84119845e0742050c00d001600641d98037020e15ac49180a1021602cc0aa818a814300dc08385ab0141038e998875e8143007400c83b3006e041c0508591045e03441848111101e060c1a996208143003401b8019020e0ecc00e81192b1615ac49183af001620944b1804f00464a14362822b0d6a07940cf846f0cfa10bc40680a101c60a4c1448eb6833f00641d9892312c6008c088810903160cc429985390406067c34d80a0823315ac2ed842d061211bc407891e822711c40878468818b042c236401d806e006400dc3b3025900660628037020e02ec00c8037068a03140278057001a046400c8345006e50d419f80c5020e0eb4089800b0b72006c3c587890cda14ac29892610bf200344bb9417020e013c011837f0b565a44b4385ad003a59ec20883850109006e2ca92c502fa006a08cc019018a013c1a2833f006e008c08c81fd0f3e015c208834d03ca07542c083650ede118c04282b511cd07560118019068a00dc062811903fa013c02b879f020e0eb4089878b03aa19e415c836302fa4b120fec03700320d140628119009e041c1d681ef2b465394068933703a31e2402b4119806e031405d8106822749c433040c580320d1401b81130cc2020408c80c529e2134c08e41198232006408987ed004651c401b83452aaa4e1a089c119047e003408c801900160cfc0898099044601e403f9181070e218c1b383b6826b04d481c860521f504d609a825b04d2443209ad04d04c6404a089c1190032447415c86010225046601b80c111ae1a4c060802301764b02062d1e129e219841f7846508c2533a00cc3bb001a002c45780370032008cacc933b017616ac096879f233e4efc23883090226)) (q (ReplayFast.packedGroup 6 0x57e27c832c82b33ef43198fa68273050c06c967702c104ae37e961e824b149c29c818482471ce4191411d823a411416f901e823b0bcc16d911e81db3cf478982dd1e9d038e173804a81af3dac7b18e9d1b1a12ec7b240cf89f2330465b82db199d031e7f98f0705be3f8a057c0af0095029e0d38182811b57b418f407383de0342025c04f17ee0dfc5eb804b17fe023400780a70046012c063871d068e01cca8c8817297a059a063c00f018e0e7c0af802307662bb424d8b88818f008c1a380ed018e3e12046c0a700960234550925301aa0e849118347033604ac0769644811b029c01189d517120e2411a829d018602341d7855a819b128c25a84e8814f012c0cc40738f2e2ff2025cbd7014e008c039881715da2e2411a83890536012a056c60d114501ce05680a717ae03346018023018e0e343b6818f06f60ab40c0881317a21f5c9888073147103360118b8902e6241a056c023014e2f5c5fe81070b5602b411589d510a212e4066812d019e2fc49bd885b22b24d9c5c440cf8e5a008c005855d0c061af43b28167033d03361d983ad06821fac7cd40ad815a57a2065c1ed0fda1d7a056c90d020e02ec2d5802317ae029c0c7837b17a24b741c287d1102202b4942876906aa031e11a8b88815b041c01183ad075e04b443081ef078d029e0058aa1014e003406383a10455029e0118aa117ae029c4ea8aed015a0a9c1d7812506ae08d40ff40ad8336000c9298191039604ac29f852d045609f4576819d054e02b41d986e50ec902b624d80cb1f35029e9298bd707420adc4d292f517a22bb4a218b88814b158442a404b83f63e2201bc1d50879004e2fb84010095003600680cf032203342dd8023001e0dfc1589253002602940d58123014e035c071879f006e1b8c303811d0d2a00d4afa91ac806f0dfc158819124a603340678013001e16ec01180a50246003405380d701c6198c3cf8117041646f458386f109be00dc1d68fad22ce07342d680ad070500de01182b10f3e085401b40e38562554caf086ec81af035c3cf91631185035e08b9190814f0ac4007802300160d2c09c83a1068e00d402089a5040e0472052c0cf00460dfc1589253019a004c0c8822d0362029c0529435042d032e1c88b8a814f032c47140a580460dfc929822d0562033406788150027494c1bf800b0b76069c0d6822701ae4792006c0cf001616a400681a7044e479412e92532c820b1428a85d50c710036005800d032216a40678663019a16ec0d8801301c614b40e380a70016038c2d480a5086a008c301815905621e7a0acd2170d29029e3bf80a706b6553a067c0cf01761364158811d14360644962800b02b2136405d82b1023a00d49de802303e205dc15d40d383220ccc23f404986fe16aca0283990665007663e8049231a173c63e918d0092008c0278d0d067247e46d682a5003a0c4c17a84bf266a31341808c7518be0f241fd80ab01a50bd61818c82803b4a44296918d1b5a0ce42d28049009e459c8b681e3024a00746438c83189a31b417a8c2c86070cac0ec8c4c8603297c0348c4c849b09341258247226e39f49b2903285ff0df46164201817a080217bc2df287d0bc68858f3305e64042176ccc705da09241238ce885db34741278cdc81e34b3407842e5a8b623348ee90f485af093c7c04163807606848dd92f881ef058c07b40af85ce02bc0e142bd83ca0aa60018f6884cb42cc13241c1a7d607048e74293813226e455740c1847e0302146c1a92a890a2621c8fc51ebe097c7cc426b85b60aa41358302850354343538240821304240114265866e28ea084c2810725033e0058108801b0034067422f801a5a6a113c00d170d083e00683bc81eb003407a4201801a1ed20fec00d13690786006894a83bb003447f41d5801a48fa0e8c00d0fc506e600687ee833f0034182416f801a13ba0b6c00d02d90586006969282b30034b484155801a5a3a0a9c00d2d590526006966c827f00341724139801a50b2093c00d0291044600695d2821300348bf4105801a55c2081c00d2a0503ae00692ce81c70034a7e40e1801a347a06cc00d2419031600691fc816700348c0408f801a461a03cc00d0bdd0086006802080c70ac400d4061835e554c503404380c2135c63284d700c201248c6804280c30184024804f00461a0c03180791052023c31d844b07ce4b34a55832a811f013c024806100461a0c03180791052463404794ab18e20d841f386c30895023e02780230d0601e441c918d22d252ac63740799062192c0b0406380c636b48c68c7680c701246d6879118f5018602493d306024f4c8c68c4e80934f4c9668c4d231a4b346418dad259a135c63a8049190e317c20786a117850126966918d29560f7a021c79118c100762e08783235e1f1200cc0191906190462640198c7a130a007c01d0032003c1a28b24803b006400e8d0d1635007639f801d00322c7a00fc2d705e24eb4176401d803a002c00682b101764cec030401d89c200640078345196a007400c8b15001a5aa4a8e800f00160ac44c08345067e006400f8b0f16122c9457a8a7315f617cc405876a806f008c0a98aec806333348d6401d801a157c1588023001e0d14005842312265a3c356849728e600fc282953906c61e7a007c00d006200dc09f81450286002c021800f256e460488b926d0d26) (ReplayFast.packedGroup 6 0x1a84a76414d80ea4b346d689d11a1a4974011814d1606264440c414da4ba36b496681e31a1a01d402783b727c205341cb8ba51612291c55881e71819053602783b7070201d49488d0d0b4a11ec96681e3064a49749cd802302ea0534a888171174a2c241ce82a1181905d65548a3f18362be460e806702e9053603a847b259a078c92e939b029a13b457f8b0b14de2c042cf876d031e09720a6c04f076e0e0403a8d0d259a078c192925d148e0f345584075a73649746d692cd03c611ec68693e123f212444fb89a913c627b432084ed132a27d44ce806d00ea05343a0882c8407184c34a41d391ee1d2c1a88e7904ce40ba0e3c8f728ae1d2c4b341998332393c12b8e788333066412b874b1d2506663a58e5682cb393c1278e32829f453c89387452259035633e954f23ae08f2052c595013f0b04b438320805700ac72b405580962aac02a80d5273616d4052804b013e463423d85a51a1a47e41af83470776053c45894ba813f012c011829b00aa497404f832100aa1b9c8fc409f81ca012c3e9842702ee027cb23847481ab0154052804b01a9049e33b8a7681ab463468683470769015602a812701aa008c025812a82bb4f242d58253237a0b1c09ec017001202fa095c483019b0334130825b04923d5c9b28e12819b3e0412a824f1c2a4d947ac4055819a0354025805506e204ac380827e8257012c06680d500aa0dc4052915f2a5901768d191a5001246fa02ac0d50046012c02a9435027901561d880cd0736029402a812b29660824101820500ba17442ee863115da09d4645843d0a2d04ae1d880d50046012c2fd86e503a62bb202ac3b11712035402a80a500460a6c02594a10bf60b0436d86e50dba074c0cc8e9f018629aa093c04b0001033602a80a5024e0eac0958023024e03545fb829b17120a741c0805500962a845eb80cd0186063c1f49154825750d40954127825650d4025812702ba0002093c055014a049a0aec0d50096008c0e390f5171204ac36d80a502ca099c0ae41c7849a096c7fe41658256035405280230536012c5c4829d05ca1b9c36d86e502ba093c86690cf02ca41741098aec82cb528454c8dc701de3b220aecffd20860a2c1428ebd15323fa209fc13f04ae093c820413f9ffa09a4868412b82560354011804b026f07ac2fd412b81aa008c0258238824f2e240b28a9d071e2f3206ac0d5024e0d1409587d504e904ae011823f0256012c190412b8256049ca1a867307624e1c09b412b809604ac36d83b6826f008c02581fe825719cc8f3950d01aa049c1a28274824f04ac0118127047e02941ca867d00960c84a4280230536012c37386db0dca122c0e981c710e22b9a095c1270cfa035414d80e50096002ca60809929764e1c14085d30bc604ac09b951b0b5604fc100871900fa0f8423486e90ebe09d209bc0330076060a095c0992976029414d80e5009604ac0048197083504ae9c385e32976546c32a85ab0a8d049e02583ba81f7183c232812a81ab008c33e829b01ca0154052804b01aa530404c919d2976462412082810ba6178c9b1828919a20e541af8197031a1dfc4dc829303521c6405f881d2aa218e4004841b076209d4576875f0dd2035c08a800081af035c7b440d58046012c06a80fb02ee001c00b828e81f7008c11f832081ab52f440b832080ab012c093802301aa0574000827515da2aac02a94bb077d0156025802305362e2414e82bf01aa0d7c05280e5001617ec16086e70dca03ec1f18055084204dc6c7824f1b1903ee2dd855d0b52552c11783b103a5029692980fb1a1a029407d925d0536039423d82b6829f008c02586e70bf504de033851a81f72fdc052814f05362a8405282af1712030c169832504ea0e949bb95b715da28e434c806701f604dc5e942d3814a242c13a40a5954246345c4921b08aa2fdc14d802317c228e40a6829d0186029497185208537012c4ea92cd00020ac40118aed17120a6c15fc0c105a60a247ac94c105ad0a7e15f93a8824f4fb49298191024e0e6414f8307083505760c8800b24460e84984815d045e4e72174c0b303650b6e06a8aa085a706bcad181fe856f28e44ea8aa1080e2ffa157c5510a9e28da156c1b3036a00eca8d40cd819a12bc5f3429589be483a0facaaf257906660fa8198849b092412642918aba208a141c5d3052909ce396845c80a708641574029807a014a00cc0190875004e014801284df1a7c021426386224eba12fc44d04dd097624c884c809b0ecc026413f801604fa064c93d13e6266c06489c284a7160447941e38b4a4e6c027969703c508b607289550e4a3282115c04f0bf5076650b8a7303b22c42113c621044e3fe413490ba844f093c12b902e842b085466e8cf504c633a210ac21504b609a469142159a9a097c68e420b8f52331c6a6825319d1081e1058215040e369210ac25f04c636aa105cdd51b5e096c6f5420784d237320ffc1ff0c4a09844b741ff8c4a3e641338f5883f702cc8d641f18562041a0f7c1ef05d20b3c69941ef99f60b4c67141cd83de07347b681ef85d20b3c7d841cd85a63d6a0e5cd3d05ba339a0e3cfc11c42099c7b2419d99da34b41678d34833717342bc419986920a0c1488f92830b3c9c86982f31ff9060618b854882cf187c08ec11d1e5a0b7479b411d85b623c2076c11d01d9058613994c91e09))) (q (q (ReplayFast.packedGroup 6 0x50d48de83b306fe012c009954d05cd01ee3f3807a8113099c75b407b801a059202fc14f02ea099c1eb87470e96413a018c25b02521c2402a402f9c52383c16e8e168027012c1d98011839a0562006c00d005e038c00683b326ca008c00880130a4a15f42c79291055a0762008c023155e0044071800d07660ec414c93650a4e15ec2dd85b50a6a161c2c485b700020ab4a4b805f04fe1b6c37286e700aa0a5c212837d172a2e5c5cd89bb151e153407e4013804604f4b2480e3001a0ecc1d89365002600ec0d081a90206546c98691ad0d261a5436d86e70c1e12348fc800100aa08b40f182ef1d39004e071800d07660ec4a60952d01c600341d98693237a04f45579365002601541648f3a8023038c00683b326ca042c0198aaf2c9204f4a8d81f501660cfc0be815d239e06cc2bd857d006203b4349400d801a4d94008807180760b8c09e8053a59a0822008c00d034e008c00094c101990036a6080e3001a00443078053020e06b48ec850500160a0c08b91bd0eae1d6420e816e80a7008c071936505da302c008800d0063183c34a801305062abc03d930e8023038c9b28053035a46f43498011001e0cfc09e848100a900463498055001a038c02984470d2646f40d6857f00664d9479d8031058e0d1c1628011027a480c0448295098e01c4336862c80a700340719365064a008c9e491bd0d26041402583ad02360b24162813d067e0c3c0728101021a097409181851eb23d9c7aa8e9d00a63d920c2c1e505e62b6c77e8ef504e23bca091c023024607ec0f28185220e42b4768828715b506160f28247030a417c13b8ada83f740648278ff300a63b02091d04b05e2091c86c411ba6ca46f43498261020b06cc6e780ed9e760152018c30d076d004e8de800b0c1e505c58387590d2a16a4a0381fa801b008c01380e326ca004c01891bd06fe04141628107001a0eb40d681a50096003c192825d073a0ae45088a0f02360ad40768d2d1a5646b48ec411b9422283c1c28a04820b038c9b280130062041c1d6804f001e002c1928341020a097408d830f0572285a08dc00f0ade56dc09186d9291a046a018c12b0045004e011801326ca23740d281ad0f1e00c48ec401382d2038c19280230492012c083837f035a4d9435d91bd0a1a0f8c12e8223004e237c0b080e505e60b141878f011de236240098efe84470dfc025802311be56f40b08f6704460b143a2834116250926011936511b9038e3499365237a0924071827584b608fc1da41d983b2000202fc5b70b1216142da805f151a351c197824f1a21092630780e3004646f434986950ce619c43378275007606840d48713231e49b4352824925f20eec29b84ab0ec9092629285310002331c3b28249049e1b949b28cdc84eb183c34a866f0d2646f407194170e3215dc14185a90aba501c98792190a6e49b497c40e3820e06940d381ad01c61e3c8ec95390c1e0a0c8d6930f04db14dc90c40e3a6ca069c071426182c2012a12ec1a5034e06b41bf86070d2a46f4025825d04c20b141a3875702c109863038695237a012c1a0871302c20984011425d86fe19bc338802304ba098627c803084bb012c18e88730c86091c6738a7884b71d2402a424d80aa1d2438481a902c61c04b32423f80aa5994384412b82561aca114c02b152608fc114824f01e108fe11f825501b208cc6ad423f81e208cc6d1414d829a3f0a0b2c2c1004503660b28e7480fb01f406c422d845a1c944ce42278472008a10ec5ab08fe506c0ca823c84372fdc25c89d4812301040f940819f1a3f041278f6480ff01fc040826704aa03c410e8fde8103059404080908083010450542139eca3f541348fc0827f3d747dd82691f65046609f8a86822b3b2c3fa8269042503e611380f9022a08ac08c821b04ae3fba115cda304ae36ba109c6851d9503a607481f883c73e541278f6c83b3331c1278cc0833316ac10081d8829b0c2c7c78e23049e4d947b34075842605340358023009e01d411580430b4a078c0cc82268457008c02787d50d26089a03ac21300ea01ac1d8822b0566043c117c5c90b8e14ac9e2422b80ea01ac02182b28427008c02781e30641079e3c6878b0a561f62015c59b005609540f340f19ff2393c13390b880eb01ac011804f01e2109c3e986730d22181c30780748413013c1378693047503c6027820904de03c411d4209809e16940118199004d074e86e9151049e41420ccd4bb032e0ab20a6c32500d61cfc011804f03a64f4c02184490cc21a4c192814d297606620e9c1e303a507e66fd8df9049e37fa0f3c24f1c75078e035869283b302cc0da41d3864a05c405541c78cfa17f406a4171809e16949488171076902ae115802280d7008c027939b00d60ed41dd82b10b4a4a448fc86e90dce02ac0b8822703331d2c050c0a1137d05c6156836b02e102ae027806b07764a4401185a523f21ba437380ab2a6207e2055d41b035e05340b88b9d015505d60ba8e950e8e39da0bac74509f505360e981c68157053c0cc826d04aa53d203ac8e10e8a51aa035c04f259a078c23d8d0d23f2274403a80ab029a1ba406f81d9045a01ac3208d82829b008c0ec82a700d619046e68dd30dc63754103826d29723582055c07523f21244948852b08f64b340f1925d2736008c0a6829907621b843c68c53188630f45588ba50156) (ReplayFast.packedGroup 6 0xe8c1bf91e70ad601dc003801280fb077400340658ad6011400893230c12002c0b6872d243215dc36b81490b72012c03e843700ca273c43980330212008a03ec56b2646002c0088609033e05b436b8149014e00440f687e506b205ca022c0110ad60114083812d03da062c042853900fa480c2d582b301aa029c3f2407d8ad600440838077831614e4042931b0306002c1bf85ab163a04e49c6842f0221019601a8179002216e4396948b0c1215dc2d04045820e04b40058045034e069401980b5244e04bc0288020808b16ac0058045244e04c40d88051007202ca022c0110b56043c2b5800b009e05e401a8145008a12dc30a95d1269601f2022c5a128f22562008c04b068a1d7c3f68011068a5884395928b0f9a457c913402f805e008c0329285008a07acad18e0a808b008c4d2802f008a0ecc06b4045a5fe4a143b780450046002c06281b90b1a16e42c080d5134a1aac017875f0c2a01dc04987e503e2004a049c9a5250a1dbc02286ab00164bfc0dc80c50ebe185403b81a72a3204f405740778b2216040f086e10771019609b92850b2a16040324045805e4a142ca85810046011409b806583d6568c0db4045a50a1dbc2c089a50cea041c0228065012602ec159928525fe008c4d2867500ed024e2c880d11c16024c30a871880ef476c45140458016041c97f8023250a1dbc2c6872d134a16e4022929f24961d741d994150fda0384305807701a10116942876f134a002c08385910b0201141dc875f01c2182c08982b2808b15742b392850016074497f80230b1a16042dc8341076650540228e0b03d601da022d5a3034e4ef412f87e4805f008c4d28045250a16542c685810e5a4bfca70800b01de04743af83a907660d04a1a9415005e382c9de8216823b001c9428595231a50d423f811d029b1a2c0dc4137934a4bfca2485fa823b047494285950b024bfc2c695230bf50476942859525fe26940008693008a047423f846123ba0204367814c823b0bfc08d405980b25542063cdcf036604a49ce40a982ce02a40638219026d02a608e8225041a053a017c0a9005d045e08b889904b2075a0a7cf1d20e60b7c84e4137a09e3c5416f902081eb03d404540b98b5205542af8897163900be0258161034e00ba03bc1a7009601dc05c82f710b904c62d595ab08e102e605c80772665049e0af804a822f045c17e412383de072c694411b80aa2ff2084c22104d6042208bc1171ce60b4473d411785d60b7c736410f8b1615dc3c795cc821b144465a4079998e0a8c123824b192d00de005870d0e1e00dc1fb80788203013c08081ae8217042c6d58db105b2369a085c10b1bb20bbc6eb410b85aa0b746f7410388c21a4a07bc4b300f103ce24b81451226083c22240f1840215c40cc40bd817a11fa077c5b90c1e06e444f40d7914646741e3406d81e601b44f280671491014e0e9805304ae09a4802404781ae09a47ed8f7d1fa2011c75740919b1a36541348d9c80e72a5c1158269049e372a036c0f3129201b44ca406f8062147402a404781de0ffc23b8211008d01ae22d803f2a35014e54081d2807b1ba43af40259b1a08cc7b3401380060092006c00d007a0ec40f3806b0dc201bc02995a3002501ae006803d076208ba01ec0532b46004c02995a300e6076c035803d26c6174c055804f004609bc04840ab809e2abc2d282e880a701cc0358023231a013c03a80ab084e014c0198207019209bc11d40c99a1a0ce407b40ab80d6003402783b103ce02ac37b80f10a561cdc2e486e1194a132c159405380e601ac027842711ae014ca8d40ab80d6008c02787d50bf501ce05584cf0b4601ac0278073084e23540de8df1089e11c2039c5a300d6003402783b103ce1714a8094490a561bdc0398788815701ac011804f0faa04da048d1db090501ae003939b0046168c006804f0b8a54042e385250a561184081861300d61e34a2482c080d716e41d881c70fa500361ee800d0ae601ac08791f880d701ac006804f09ae001c2e98091044d003603585d301220034055800d009e01ac2e980910046032411c410185c6064c35b40c99a1a00f42b98dad009e169406480bf027a06549ce40c9a7360aca048d20123cd0036900881700d6181c309800727ba008c8c6804f23f212fc230800c80d7040403582b10ae501ae080939b000e561c035920127ba008c8c6804f0192037c04894bb26c60452048d3dd2b0e037c8c6806b01924e6c0038023009e02440934101809e0eec08084d70565040e34791af0ee21e1a080c0e9000e013c07886f700de47e2078d2012ce103a6027809081cb19e433688d681c7307c4a389d881b31dec3c8806b00390336121818681130d142b5814512262c747a5803924324d0a009c04f035d003601580df001a03a406484ff0e9625a2006c0df001a1d2c06481f904aa0222006c0d904aa03c2003c693002619cc066881706fe001c00691bd0d2a183c072400d8026205c003837f0769001e0098177002e001c40b819706fe038c00683b1035e06d439a91bd0b52457c07ec33f0295038e00982f901c5039611f825a81c7008c066800d03fd033600986730405004ea1a800d0026091203dc1bb026209441238c9e802701ec083837f07661b948de94350026183c8ec878f0a0a2c1c338866f0aba1d9429b8a790d02064c057401380f6)) (q (ReplayFast.packedGroup 6 0x2d41d8924b08360b0a009c0130ebd00c6018803780060c82018c003006e006402a800b0dc200c401e875d250e054c29885370082116c2d580b508a2130430d818d03aa014c33f8001011e0df45cf8c330d42308a020c0030eba1cac02a87310052249404e80bf2a364c3404d8115091e462c116403d806200dc04e86e10ac6159c01e80b5012a026c53f403d8a4e149401e80030b0606342fd403d800615ac2b385630a4e149401b803d00aa00c4492809d0dc2010441f80bf027a1394977803b01da010c9c3801b0d7e10c2021c0030ac601cc000804307620dda021c37d0ad6159c0714041a31200ba01bc003051100c600b812126b5009e0018000802f004ca5c80170dbe195c37486530c9e1d6c1588026805f000c2fd40278006492c1d883452442002c0dc808b0002009c029811900e61df40364027800601540458205013252ec9c3867d03fa178c4b28029005a0f84012c091008e084a00dc30d06ce0b2c2f18242802f000ca5c82888027000c00994b9002e47d4220873100dd005e00180132972096c01d8017000600c412d806f0676052a00bc00304b600ec01887cd0295004e00187ed064100461da8003800650d40118011002e02b2008c003002e012c01183b3002650d40f581ed2b46242c00840138766000c065837f0766000c01194e5002e013c9e183292b46258c11a816b0add004602e81168007000c01180171146004401780bb000d000e1d9800280230094001834106fe0ecc0118037002e012c0088013057633340b081a5058a1c0401391bb11450046008878f000e0dfc00183b30046009401b801b002e0aec66681a508ca46ec39d938c8023000c1d98011004500e62d48041028e00e2020c195268d00e62799337096204942af80eb0a8100de0d3802e806b00d40be808b01061f3c08f803707a100be00183b3002e0912012c04f0036325400183b300460434025401b8046000c1d980171146006c00183ad000e002c0a68977282e5674012837f0766012c027883723c200bc49b80bb0a221422017c003075a0ecc00d85b9009614c439c9415068e02a40bd9336804b069c00180170cb1006e00183ad005d000e011801700060aec02581a705ce006c0018017000e228a00dc1a7035a012c00d80fb0385006e0018011802e228a001c04b0006017c1d7801b005e00440018025002e012c28090b5039a0b4416782fb043e00e448582648037000c00d92530022005c1d7837f04fa25e2012c017009620340d3819a80370dfc008801700960af41d78011002e21041ba400386fe0ebc00880170096070400d8003055218bc7e5401b875e242ca0a4011875e018c00d86e5000e002c0a686890d160dfc020804b03ca005c027802500220ca415593c28023002c00880f4804b012c0f280251eb90106025804f196a1d7c02084b7008654f41c1813a808750640209602802f005c0114039828a004438a401786fe00e4025919f07660ebca5e804323ce08f4aa780170ba6178c051831914f21be40ce405f834e070a021c043002f479c11e85e3002e0d72021c039076652f4093804b0c86048c8cf954f0d0100e617c80388083002c220855d01ed00e601c837f297500e61bf94bd078d0076121953b233e475a00cd18d001a00642de8bff01b2300a00ccd0d003a008c00c837d009e0d7c0208347001a010c4e8804f06be0ce42d28dad004600e4028805f072e4f240cb93bd053e4e7202fc0e3012100e62d2804f0b6a00e2020d2910a5a14ac8fc85a5003a008c00c837d009e16d41dd8f7f0ab2019402f941b1861007602080e88033010402780190c3236b438a80191b5a0034021804f003a001c2d1939b099e147c2e384bf00c23cec9de8c072b02501406d80e70b9d0186027801d000e4e6c4bb85a30a3e36b4063401d809e008c190801980824d8c028801d00c24e6c00c406580824d8c02787090e9200ec2a54061801a010c011804f00ea03244e880728033013c01184cf0cc20064050401da70e178c6d680990e2a01049b1801d001a010c1598045801a010c027939b017e00ec2d28104803b010402791a5008a014446b80990482176c072801d0dda1bbc26d865e803b013c072800d004616f400e95550cca04d2028c00708c2168c2e340458082013c1dd91a5076e109c3e980070ce6147c44d834680830114ad18045001601440068043009e010405581ae80a3013c02281eb00c1011602280651b5a16942ea804f24c6031c2e3918d0e2a186c028939b12521ba403880ec80cb36b42d293050b8e013c99a83d908b60402028d3050cc1011602785d50ba2008c00585b500fa001c2d185c70b8a040c2928039836a506c0524013819e012a008c013008a57040ad8343254a1cc4008856b001645bc05c8913082a00e40c494ff01190116008801306fe5902009c345001e019402280110ad6008c1bf808903da0e8c9c6801300a2050c0d381ab034601dc0bc80790482467cb23826d078101e600881ed0ad601e43f2807b0c1e168425b407786fe002c03b8111000e467c3f240518026004402280890746008c0f6837f0096060ca6581e900a2195c043964700660332009c01103da012c0e180230022011404483a306fe479c0f680650ad6050c0d38013010a12dc33387f6810b18243a886e5010e15dc34682788027069c01180110112) (ReplayFast.packedGroup 6 0x45003200040018011010e0e5c00f80148007001400c8001001e20f4002800300320004acc80070046015c02d86c5068200540f283d303ee00bc1ca8f548007001400c80012b32001c01182b10006011c00480b1001601040418d55002e19f48c48367051a01fa005c005001202dc00c80012a3a0ac4acc800703e652e44624009800a0ac400c80012b32001c014834e800b00140068001032e00240098027008a008c1598438800b003400081970012002c02280230026001400bc0170132017c01f85a9277a0d1438a4017832e004c011867d048246242f183a3283a05043bf9539009a3552009c00729820172006c0091b5a47e494883391a1a274429280130b4a463400685b5008a008c9cd800700da00140cb93f30039004e8c68045004600ac00981030101004e2d285b5008a008c35b805f0b2a01da004c0450046004c00b8013000e16ac022800912ee002c00081972792017c02584570b0e1dcc3bb92e700ae191c1a28341006a006c00a95eb0109006e02d80670d91005e02880248013004c00580450046005c1d88008802f001c9cd8001032e017405a807b0b564f24345804f0aa600e4031812904c61b6c372808f236218d40104013808a00c2005c00b008a005c00d80010046004c38b802d07360182016c31b192a14641948cb50186010c36e805900dd005e00880450016008c01b8045003619f40438013270e00b42bd857d0b52005c02b402d808a002c00d8001270e178c2e9836d032e077c009802300da1c4c01680052aa900ae00680688037002c022803102e2168c2c985b50f5e071a005c019000200441cb80870066004c0058007008a008c00d86e5196a01ac0158079294201ca005c01100a2004c0008007008a53042308197001600ec2c68587007a0f5403e400b800e119c00093c90066004400580132cca0da42ee8687005900f60448000805b000402480b50b56065c00980450046014c008839700ae00cc9e4802d00aa00f401d818119ae32d201ec045004653049c39539000900b60098045004613cc27b802d270e4fcc01e402d804e01d466384610db6146464a8329049e00b40618caa80ab16ac0cb9193237600ec9d680048027004c00dc2b30065004e0198001008a008c0098071000e199c34486e5001601542bb81d529161d94293855d2c062c1c0e186fb277a006c120806480e3009c022802300e2015401182e1059a0aa47ad92d90021014e1cd805281131dcc02b40698b9e022403482a4811316f462780d918a5021e006839b0001004e3af86e500250196032805e8007000c93640858006042a041c00304290206001809080ff000c076407d8006093203dc003017901e600182288057000c01540778006027a03ac003041501ce001807e80e3000c09f406f800603e2036c003055901ae001821c80cb000c1294063800609fa030c0032a7d017e001941a80bb000c23f405380064d02027c0032b3d012e0019540808f000c6da404380060452020c00311ad00fe00181ae8077000c1bc403980060eda014c0030181005602a81c48003000c011801500022fdc1be8c28802b00a400a8bd7148200e45568003001e276457d81cf064a0d1419f8133186100e60018029002a29045eb802324a60c540c8809702fe055c60481c915f62a640fb83270ffe0d1419a4015805200e401d82db00060054011403b8006008c00a8a38807300a40118039001e010451c40398006063c014800b0046009c1be811b043628e43ca8c030b7216c45e8838502a206fc5f884f30b5203cc0a282730abe00e413c80f0805300a402a95e9000600fc0148bd7008605a41af85b9000616ac5eb811b004603545c489070fce00ec025821a8087046c5f39421095a21e45c440298006000400180430fce000c003802306fa012c4ec8029008e04aa025c003000e008c05d8047058100a6001837d008e00ec16084a3097212d422b8c23183e00a417f4047800647741d3844c8087010c022c003155500fe0018aab007d01061be8026807f008c01f80408087008c020c003064252ec2fd403f800605a400580070b5601045eb8aad0b76494c0c8940501a60e8401f87e706be08c48dd953b273d0106001800700460054001800b02362a8406983a104f500fe00180070b5616ec0c8835f235900ee00187e705821184040403380060eea018c00309c500a636d8236804b000c160401f8006007a00dc16308ce1a5200bc0030cf64fcc146825a8013000c46e400580060c84001802f013200145538215001226e4a8d400980060014017803b01da096c00180990012006c1db4005800600bc04c8029002e1ba48ce94bb270e19f48c485e322764cf401e92470062001401f8033079e03740008003004900c600183b12a36469c2d583d12792031c19f915e805b00b421580de8053000c2fd8031233a1bac00194bb013219f48c493870bc601ac01e83b1008203b41b78045002e0154014845f036500a600187d52a362074014833f012232d464a80670add0106001803b034206a48d386a522be04a4a1180fc807b000c13a4031a33a1bb200bc0030512004c0018055273e000c01b8031007a005c20286ea802f195c32980170eb6144c01f8290807b000c1a2803b0342098c094814b075215749ad865701fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29709 : (runProg 6 (evenMask 217) (s29709,get4 s29709 0) p29709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h86 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7418,(R u1 Z3 1)⟩,⟨Z982,Z4902,Z982,Z982⟩,⟨Z1853,(R Z5651 u90 90),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6897,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3825,Z7528,Z185⟩,⟨Z1159,(R Z5216 u86 86),Z1159,Z1159⟩,⟨Z2022,(R (R Z5868 u62 62) u126 126),Z2022,Z2022⟩,⟨Z2734,Z7003,Z2734,Z2734⟩⟩,⟨⟨Z380,(R Z4300 u84 84),Z7658,Z380⟩,⟨Z1366,(R Z5383 u84 84),Z1366,Z1366⟩,⟨Z2177,Z6366,Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z611,Z4696,Z611,Z611⟩,⟨Z1572,(R (R (R Z5508 u62 62) u86 86) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z6742,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,(R (R Z7320 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7439,(R u65 Z34 65)⟩,⟨Z1000,(R Z4957 u86 86),Z1000,Z1000⟩,⟨Z1886,(R (R Z5730 u62 62) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R (R Z6926 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3976,Z7568,(R u65 Z233 65)⟩,⟨Z1207,(R (R (R Z5245 u62 62) u90 90) u126 126),Z1207,Z1207⟩,⟨Z2057,Z6068,Z2057,Z2057⟩,⟨Z2807,(R (R Z7055 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R u1 Z414 1),(R Z4388 u87 87),Z7719,(R u1 Z414 1)⟩,⟨Z1411,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2224 43),Z6476,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z7216,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4790 u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1608 96),(R Z5541 u87 87),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2356 109),Z6779,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3324,(R (R Z7339 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,Z7464,(R u65 Z69 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5010 u62 62) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1959,Z5798,Z1959,Z1959⟩,⟨Z2648,Z6944,Z2648,Z2648⟩⟩,⟨⟨Z300,(R Z4068 u87 87),Z7598,Z300⟩,⟨Z1293,Z5306,Z1293,Z1293⟩,⟨Z2078,(R (R Z6234 u16 16) u80 80),Z2078,Z2078⟩,⟨Z2843,Z7080,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4464 u62 62) u90 90) u126 126),Z7779,(R u78 Z492 78)⟩,⟨(R u96 Z1446 96),(R Z5446 u86 86),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 Z2241 107),Z6572,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3053 64),Z7246,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4822 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5581 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),Z6806,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3420,(R (R Z7364 u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7501,Z139⟩,⟨Z1109,Z5053,Z1109,Z1109⟩,⟨Z1985,(R (R Z5835 u62 62) u126 126),Z1985,Z1985⟩,⟨(R Z2679 u84 84),Z6972,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z351 u87 87),Z4220,Z7633,(R Z351 u87 87)⟩,⟨Z1318,(R (R Z5344 u84 84) u90 90),Z1318,Z1318⟩,⟨Z2095,Z6306,Z2095,Z2095⟩,⟨Z2876,Z7140,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z556 107),Z4552,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1499,(R Z5485 u86 86),Z1499,Z1499⟩,⟨(R u107 Z2273 107),Z6719,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3101 u128 128),(R (R Z7299 u16 16) u80 80),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4873,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R (R (R Z5623 u62 62) u90 90) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6845,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7399,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7423,(R u65 Z21 65)⟩,⟨(R Z986 u84 84),(R (R Z4935 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1862,(R (R Z5661 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6907,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3848,Z7534,(R Z191 u84 84)⟩,⟨Z1163,(R Z5221 u86 86),Z1163,Z1163⟩,⟨Z2044,(R (R Z5872 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2763,Z7007,Z2763,Z2763⟩⟩,⟨⟨Z389,(R Z4328 u86 86),Z7671,Z389⟩,⟨Z1383,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1383,Z1383⟩,⟨Z2199,Z6384,Z2199,Z2199⟩,⟨Z2970,Z7189,Z2970,Z2970⟩⟩,⟨⟨Z615,Z4720,Z615,Z615⟩,⟨Z1586,(R (R (R (R Z5519 u62 62) u87 87) u90 90) u126 126),Z1586,Z1586⟩,⟨(R u109 Z2321 109),(R (R Z6748 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),(R (R Z7324 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z7445,(R u1 Z39 1)⟩,⟨Z1004,(R (R (R Z4964 u62 62) u86 86) u126 126),Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R (R Z5745 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R Z4000 u90 90),Z7573,Z247⟩,⟨Z1214,Z5259,Z1214,Z1214⟩,⟨Z2061,(R (R Z6108 u16 16) u80 80),Z2061,Z2061⟩,⟨Z2816,(R (R Z7059 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z440 65),(R Z4408 u87 87),Z7737,(R u65 Z440 65)⟩,⟨Z1416,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1416,Z1416⟩,⟨(R u107 Z2228 107),Z6496,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3019 43),Z7223,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1617,(R Z5561 u87 87),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6783,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3357,(R (R Z7344 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,Z7475,(R u1 Z89 1)⟩,⟨Z1097,Z5028,Z1097,Z1097⟩,⟨Z1965,(R (R Z5809 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2652,Z6954,Z2652,Z2652⟩⟩,⟨⟨Z320,Z4088,Z7602,Z320⟩,⟨(R Z1305 u90 90),(R (R Z5324 u84 84) u86 86),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2083,(R (R Z6244 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u64 Z2851 64),Z7099,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4484,Z7785,(R u78 Z503 78)⟩,⟨Z1466,(R Z5451 u86 86),Z1466,Z1466⟩,⟨(R u43 Z2245 43),Z6582,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,Z7255,Z3067,Z3067⟩⟩,⟨⟨(R Z772 u80 80),(R Z4829 u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1742,(R Z5585 u87 87),Z1742,Z1742⟩,⟨(R (R Z2486 u80 80) u128 128),Z6812,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3436,(R (R Z7368 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3769,Z7506,Z159⟩,⟨Z1113,(R (R Z5194 u84 84) u87 87),Z1113,Z1113⟩,⟨Z1990,Z5843,Z1990,Z1990⟩,⟨(R u49 Z2688 49),Z6978,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z356,(R (R Z4246 u62 62) u126 126),Z7641,Z356⟩,⟨Z1322,(R (R Z5348 u84 84) u90 90),Z1322,Z1322⟩,⟨Z2100,Z6314,Z2100,Z2100⟩,⟨Z2885,Z7155,Z2885,Z2885⟩⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨Z1505,(R Z5491 u86 86),Z1505,Z1505⟩,⟨(R u107 Z2277 107),Z6727,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3105,(R (R Z7303 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z908,Z4878,Z908,Z908⟩,⟨(R u43 Z1804 43),(R Z5631 u90 90),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2518 113),Z6851,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,Z7403,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7428,(R u65 Z25 65)⟩,⟨Z992,(R Z4941 u84 84),Z992,Z992⟩,⟨Z1875,Z5701,Z1875,Z1875⟩,⟨(R u113 Z2554 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,Z7540,(R u1 Z200 1)⟩,⟨Z1167,(R Z5227 u87 87),Z1167,Z1167⟩,⟨Z2049,Z5994,Z2049,Z2049⟩,⟨(R Z2783 u86 86),Z7023,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z398,(R (R (R Z4364 u62 62) u86 86) u126 126),Z7683,Z398⟩,⟨Z1390,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1390,Z1390⟩,⟨Z2204,Z6428,Z2204,Z2204⟩,⟨(R Z2993 u126 126),Z7193,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4745,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1590,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2325 109),(R (R Z6767 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3269 64),(R (R Z7328 u16 16) u80 80),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7451,(R u1 Z45 1)⟩,⟨Z1008,(R Z4982 u90 90),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R (R Z5750 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z6935,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4032,Z7579,(R u78 Z275 78)⟩,⟨(R u96 Z1247 96),(R (R Z5283 u62 62) u126 126),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2065,Z6136,Z2065,Z2065⟩,⟨(R Z2835 u87 87),(R (R Z7065 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z459,(R Z4434 u90 90),Z7764,Z459⟩,⟨Z1423,(R (R Z5431 u86 86) u90 90),Z1423,Z1423⟩,⟨(R u107 Z2233 107),Z6526,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3035 107),Z7229,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4802 u86 86),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 Z1656 96),(R Z5569 u87 87),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6791,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3392,(R (R Z7351 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,Z7483,(R u65 Z116 65)⟩,⟨Z1101,Z5044,Z1101,Z1101⟩,⟨Z1973,Z5815,Z1973,Z1973⟩,⟨Z2662,Z6962,Z2662,Z2662⟩⟩,⟨⟨Z333,(R (R Z4116 u62 62) u126 126),Z7608,Z333⟩,⟨Z1310,(R (R Z5331 u84 84) u87 87),Z1310,Z1310⟩,⟨Z2087,(R (R Z6260 u16 16) u80 80),Z2087,Z2087⟩,⟨(R u64 Z2858 64),Z7116,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4512,Z7791,(R u43 Z531 43)⟩,⟨Z1487,(R Z5459 u86 86),Z1487,Z1487⟩,⟨(R u43 Z2249 43),Z6590,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3080,Z7279,Z3080,Z3080⟩⟩,⟨⟨Z776,(R Z4834 u90 90),Z776,Z776⟩,⟨Z1768,(R (R (R Z5596 u62 62) u90 90) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z6823,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,(R (R Z7379 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,Z3799,Z7514,Z164⟩,⟨Z1150,(R Z5201 u84 84),Z1150,Z1150⟩,⟨Z1994,Z5851,Z1994,Z1994⟩,⟨(R u113 Z2713 113),Z6988,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R (R Z4260 u84 84) u87 87),Z7648,Z363⟩,⟨Z1326,(R Z5352 u84 84),Z1326,Z1326⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6328,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2891 u128 128),(R (R Z7174 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4624,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1513,(R Z5496 u86 86),Z1513,Z1513⟩,⟨(R u45 Z2305 45),Z6734,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 Z3145 109),(R (R Z7308 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4885,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u107 Z1819 107),(R (R (R Z5641 u62 62) u90 90) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z6863,Z2522,Z2522⟩,⟨Z3521,Z7408,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,Z7432,(R u65 Z29 65)⟩,⟨Z996,(R Z4951 u84 84),Z996,Z996⟩,⟨Z1882,(R (R Z5707 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,Z7554,(R u65 Z226 65)⟩,⟨Z1201,(R Z5234 u87 87),Z1201,Z1201⟩,⟨Z2053,Z6044,Z2053,Z2053⟩,⟨Z2787,Z7032,Z2787,Z2787⟩⟩,⟨⟨(R Z403 u80 80),(R Z4374 u87 87),Z7693,(R Z403 u80 80)⟩,⟨Z1407,(R Z5409 u84 84),Z1407,Z1407⟩,⟨(R u43 Z2212 43),Z6452,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7200,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4775,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u96 Z1601 96),(R Z5535 u87 87),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,(R (R Z6773 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3317,(R (R Z7334 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7456,(R u65 Z65 65)⟩,⟨Z1051,(R (R (R Z4989 u62 62) u90 90) u126 126),Z1051,Z1051⟩,⟨Z1943,Z5791,Z1943,Z1943⟩,⟨Z2636,Z6940,Z2636,Z2636⟩⟩,⟨⟨Z286,Z4048,Z7588,Z286⟩,⟨Z1275,Z5295,Z1275,Z1275⟩,⟨Z2069,Z6174,Z2069,Z2069⟩,⟨(R Z2839 u87 87),Z7070,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z483,(R Z4452 u90 90),Z7773,Z483⟩,⟨Z1433,(R (R Z5440 u86 86) u90 90),Z1433,Z1433⟩,⟨(R u107 Z2237 107),Z6556,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3044 107),Z7238,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z4812 u86 86),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R (R u96 (R Z1676 u80 80) 96) u128 128),(R Z5577 u87 87),(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (R u96 (R Z1676 u80 80) 96) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6797,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3401,(R (R Z7357 u16 16) u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7491,(R u65 Z126 65)⟩,⟨Z1105,(R (R Z5049 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1981,(R (R Z5821 u62 62) u126 126),Z1981,Z1981⟩,⟨Z2675,Z6967,Z2675,Z2675⟩⟩,⟨⟨(R Z347 u87 87),(R Z4204 u90 90),Z7621,(R Z347 u87 87)⟩,⟨Z1314,(R (R Z5337 u84 84) u87 87),Z1314,Z1314⟩,⟨Z2091,Z6298,Z2091,Z2091⟩,⟨Z2869,Z7133,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),Z4536,Z7833,(R u107 Z547 107)⟩,⟨Z1494,(R Z5474 u86 86),Z1494,Z1494⟩,⟨(R u107 Z2269 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3094,(R (R Z7295 u16 16) u80 80),Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4857 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1776,(R Z5617 u90 90),Z1776,Z1776⟩,⟨(R u113 Z2510 113),Z6837,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,(R (R Z7390 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,Z3818,Z7523,Z172⟩,⟨Z1154,(R Z5210 u86 86),Z1154,Z1154⟩,⟨Z2017,Z5861,Z2017,Z2017⟩,⟨(R u113 Z2720 113),Z6997,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,(R Z4270 u84 84),Z7654,Z372⟩,⟨Z1360,(R Z5364 u84 84),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6342,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2916,(R (R Z7178 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z593,Z4656,Z593,Z593⟩,⟨Z1517,(R Z5503 u86 86),Z1517,Z1517⟩,⟨(R u45 Z2312 45),Z6738,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u126 126),(R (R Z7312 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z956,Z4894,Z956,Z956⟩,⟨Z1833,(R Z5646 u90 90),Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z6886,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3553,Z7413,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7419,(R u1 Z18 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4903 u62 62) u126 126),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1856,(R (R (R Z5652 u62 62) u90 90) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6902,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3830,Z7531,(R Z188 u84 84)⟩,⟨Z1160,(R Z5218 u86 86),Z1160,Z1160⟩,⟨Z2032,(R (R Z5869 u62 62) u126 126),Z2032,Z2032⟩,⟨Z2750,Z7004,Z2750,Z2750⟩⟩,⟨⟨Z382,(R (R (R Z4306 u62 62) u84 84) u126 126),Z7663,Z382⟩,⟨Z1371,(R Z5384 u84 84),Z1371,Z1371⟩,⟨Z2178,Z6368,Z2178,Z2178⟩,⟨Z2942,(R (R Z7184 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),Z4700,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1583,(R (R Z5509 u87 87) u90 90),Z1583,Z1583⟩,⟨(R u109 Z2317 109),Z6743,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3248,(R (R Z7321 u16 16) u80 80),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7440,Z35⟩,⟨Z1001,(R Z4959 u86 86),Z1001,Z1001⟩,⟨Z1887,(R (R Z5736 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R (R Z6927 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3984,Z7569,(R u65 Z237 65)⟩,⟨Z1208,Z5247,Z1208,Z1208⟩,⟨Z2058,Z6070,Z2058,Z2058⟩,⟨Z2809,(R (R Z7056 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z429,(R Z4392 u87 87),Z7725,Z429⟩,⟨Z1412,(R Z5414 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z6478,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),Z7217,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4792 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1610,(R Z5551 u87 87),Z1610,Z1610⟩,⟨(R u109 Z2357 109),Z6780,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,(R (R Z7340 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7465,(R u65 Z70 65)⟩,⟨(R Z1093 u86 86),Z5023,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1960,(R (R Z5800 u62 62) u126 126),Z1960,Z1960⟩,⟨Z2649,Z6947,Z2649,Z2649⟩⟩,⟨⟨Z308,(R Z4072 u90 90),Z7599,Z308⟩,⟨(R Z1301 u90 90),(R (R Z5308 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2079,(R (R Z6235 u16 16) u80 80),Z2079,Z2079⟩,⟨(R u64 Z2845 64),Z7086,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4470,Z7782,(R u78 Z496 78)⟩,⟨Z1449,(R Z5447 u86 86),Z1449,Z1449⟩,⟨Z2242,Z6574,Z2242,Z2242⟩,⟨(R u64 Z3057 64),Z7248,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4823 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2483 u80 80),Z6808,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3432,(R (R Z7365 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7502,Z141⟩,⟨Z1110,(R (R Z5054 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1986,Z5836,Z1986,Z1986⟩,⟨(R Z2680 u84 84),Z6973,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z352 u87 87),Z4224,Z7634,(R Z352 u87 87)⟩,⟨Z1319,(R (R Z5345 u84 84) u90 90),Z1319,Z1319⟩,⟨Z2096,Z6308,Z2096,Z2096⟩,⟨Z2878,Z7141,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z557 107),Z4592,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1500,(R (R (R Z5486 u62 62) u86 86) u126 126),Z1500,Z1500⟩,⟨(R u107 Z2274 107),Z6722,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3102,(R (R Z7300 u16 16) u80 80),Z3102,Z3102⟩⟩,⟨⟨Z883,(R (R Z4874 u62 62) u126 126),Z883,Z883⟩,⟨Z1782,(R Z5625 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6848,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7400,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7424,(R u65 Z22 65)⟩,⟨(R Z988 u87 87),(R (R Z4938 u84 84) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,Z5662,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6913,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3849,Z7535,(R Z192 u84 84)⟩,⟨Z1164,(R (R Z5222 u87 87) u90 90),Z1164,Z1164⟩,⟨Z2046,Z5972,Z2046,Z2046⟩,⟨Z2772,Z7012,Z2772,Z2772⟩⟩,⟨⟨Z391,(R Z4344 u86 86),Z7676,Z391⟩,⟨Z1385,(R Z5389 u84 84),Z1385,Z1385⟩,⟨Z2201,Z6404,Z2201,Z2201⟩,⟨(R Z2971 u62 62),Z7190,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4724 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1587,(R (R Z5520 u87 87) u90 90),Z1587,Z1587⟩,⟨(R u109 Z2322 109),Z6758,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),(R (R Z7325 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,Z7447,(R u1 Z41 1)⟩,⟨Z1005,(R Z4965 u86 86),Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z5746,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),Z6932,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z4004,Z7574,Z263⟩,⟨Z1217,Z5263,Z1217,Z1217⟩,⟨Z2062,Z6110,Z2062,Z2062⟩,⟨Z2818,(R (R Z7060 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4414 u62 62) u87 87) u126 126),Z7738,(R u65 Z446 65)⟩,⟨Z1417,(R (R Z5424 u86 86) u87 87),Z1417,Z1417⟩,⟨(R u107 Z2229 107),Z6502,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3028 107),Z7225,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4798 u84 84),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1624 u87 87),(R Z5563 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6784,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3359,(R (R Z7345 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7477,(R u1 Z91 1)⟩,⟨Z1098,Z5030,Z1098,Z1098⟩,⟨Z1966,Z5811,Z1966,Z1966⟩,⟨Z2653,Z6959,Z2653,Z2653⟩⟩,⟨⟨Z328,Z4092,Z7603,Z328⟩,⟨Z1306,(R (R (R (R Z5325 u62 62) u84 84) u86 86) u126 126),Z1306,Z1306⟩,⟨Z2084,(R (R Z6246 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2852,Z7103,Z2852,Z2852⟩⟩,⟨⟨(R Z509 u90 90),Z4496,Z7787,(R Z509 u90 90)⟩,⟨Z1471,(R (R (R Z5452 u62 62) u86 86) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z6584,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3070 64),Z7257,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4830 u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6814,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3437,(R (R Z7373 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,Z3773,Z7507,Z160⟩,⟨Z1114,(R (R Z5195 u84 84) u90 90),Z1114,Z1114⟩,⟨Z1991,Z5847,Z1991,Z1991⟩,⟨(R u49 Z2694 49),Z6980,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z357,(R (R Z4248 u62 62) u126 126),Z7643,Z357⟩,⟨Z1323,(R (R Z5349 u84 84) u90 90),Z1323,Z1323⟩,⟨Z2101,Z6316,Z2101,Z2101⟩,⟨(R Z2887 u128 128),Z7158,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,Z4612,Z579,Z579⟩,⟨Z1506,(R (R (R Z5492 u62 62) u86 86) u126 126),Z1506,Z1506⟩,⟨(R u107 Z2278 107),Z6731,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3117 45),(R (R Z7304 u16 16) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),Z4879,(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1807,(R Z5633 u90 90),Z1807,Z1807⟩,⟨(R u113 Z2519 113),Z6852,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7405,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7429,(R u65 Z26 65)⟩,⟨Z993,(R Z4946 u84 84),Z993,Z993⟩,⟨Z1876,(R (R Z5703 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2555 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3866,Z7543,(R u1 Z206 1)⟩,⟨Z1168,(R Z5230 u87 87),Z1168,Z1168⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨(R (R Z2784 u86 86) u126 126),Z7027,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4368 u86 86),Z7688,(R Z400 u80 80)⟩,⟨Z1391,(R Z5405 u84 84),Z1391,Z1391⟩,⟨Z2205,Z6434,Z2205,Z2205⟩,⟨(R (R Z2994 u90 90) u126 126),Z7194,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4748,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,(R Z5531 u87 87),Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R (R Z6769 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3270 64),(R (R Z7329 u16 16) u80 80),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7453,(R u65 Z62 65)⟩,⟨Z1009,(R Z4983 u90 90),Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R (R Z5752 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),Z6936,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z4036,Z7580,Z277⟩,⟨(R (R (R Z1250 u84 84) u86 86) u87 87),Z5285,(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R (R Z1250 u84 84) u86 86) u87 87)⟩,⟨Z2066,Z6140,Z2066,Z2066⟩,⟨(R Z2836 u87 87),(R (R Z7066 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z463,(R Z4436 u90 90),Z7769,Z463⟩,⟨Z1427,(R (R Z5432 u86 86) u90 90),Z1427,Z1427⟩,⟨(R u107 Z2234 107),Z6528,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3037 107),Z7232,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4806 u86 86),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u96 Z1662 96),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6793,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3394,(R (R Z7353 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7484,(R u65 Z117 65)⟩,⟨Z1102,(R (R Z5045 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1975,(R (R Z5816 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2665,Z6963,Z2665,Z2665⟩⟩,⟨⟨Z335,(R Z4192 u84 84),Z7610,Z335⟩,⟨Z1311,(R (R Z5333 u84 84) u87 87),Z1311,Z1311⟩,⟨Z2088,(R (R Z6278 u16 16) u80 80),Z2088,Z2088⟩,⟨Z2859,Z7128,Z2859,Z2859⟩⟩,⟨⟨(R u43 Z532 43),Z4520,Z7792,(R u43 Z532 43)⟩,⟨Z1488,(R Z5460 u86 86),Z1488,Z1488⟩,⟨(R u43 Z2250 43),Z6592,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3087,Z7288,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4835 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,(R Z5601 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z6824,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,(R (R Z7381 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z165,Z3800,Z7517,Z165⟩,⟨Z1151,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1151,Z1151⟩,⟨Z1995,(R (R Z5852 u62 62) u126 126),Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z6990,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,(R (R Z4264 u84 84) u90 90),Z7650,Z365⟩,⟨Z1327,(R Z5360 u84 84),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6332,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u128 128),(R (R Z7175 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z589,Z4636,Z589,Z589⟩,⟨Z1514,(R (R (R Z5497 u62 62) u86 86) u126 126),Z1514,Z1514⟩,⟨(R u45 Z2306 45),Z6735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3147 109),(R (R Z7309 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4886,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u107 Z1827 107),(R Z5643 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),Z6870,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,Z7409,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,Z7434,(R u65 Z30 65)⟩,⟨Z997,(R (R Z4953 u86 86) u90 90),Z997,Z997⟩,⟨Z1883,Z5717,Z1883,Z1883⟩,⟨Z2574,(R (R Z6923 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7558,(R u65 Z227 65)⟩,⟨Z1202,(R Z5235 u90 90),Z1202,Z1202⟩,⟨Z2054,Z6052,Z2054,Z2054⟩,⟨Z2795,Z7044,Z2795,Z2795⟩⟩,⟨⟨(R Z404 u80 80),(R Z4376 u87 87),Z7695,(R Z404 u80 80)⟩,⟨Z1408,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2214 43),Z6456,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7206,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4781,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u96 Z1602 96),(R Z5537 u87 87),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u45 Z2330 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R (R Z7335 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,Z7457,(R u65 Z66 65)⟩,⟨Z1068,Z4999,Z1068,Z1068⟩,⟨Z1949,Z5792,Z1949,Z1949⟩,⟨Z2645,Z6941,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z288 78),(R Z4060 u84 84),Z7593,(R u78 Z288 78)⟩,⟨Z1278,(R (R Z5296 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2072,Z6176,Z2072,Z2072⟩,⟨Z2840,Z7073,Z2840,Z2840⟩⟩,⟨⟨(R Z484 u14 14),(R Z4456 u90 90),Z7774,(R Z484 u14 14)⟩,⟨(R Z1434 u32 32),(R (R (R (R Z5441 u62 62) u86 86) u90 90) u126 126),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2238 107),Z6562,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),Z7239,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,(R Z4815 u87 87),Z724,Z724⟩,⟨(R (R u96 (R Z1677 u80 80) 96) u128 128),(R Z5578 u87 87),(R (R u96 (R Z1677 u80 80) 96) u128 128),(R (R u96 (R Z1677 u80 80) 96) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6798,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3412,(R (R Z7358 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7492,(R u65 Z127 65)⟩,⟨Z1106,Z5050,Z1106,Z1106⟩,⟨Z1982,(R (R Z5826 u62 62) u126 126),Z1982,Z1982⟩,⟨(R Z2676 u84 84),Z6968,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z348,Z4206,Z7623,Z348⟩,⟨Z1315,(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),Z1315,Z1315⟩,⟨Z2092,Z6300,Z2092,Z2092⟩,⟨Z2870,Z7135,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z548 107),Z4540,Z7838,(R u107 Z548 107)⟩,⟨Z1496,(R Z5477 u86 86),Z1496,Z1496⟩,⟨(R u107 Z2270 107),Z6716,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3098,(R (R Z7296 u16 16) u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4868,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R Z5619 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R (R Z7392 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z174,Z3820,Z7525,Z174⟩,⟨Z1155,(R Z5213 u86 86),Z1155,Z1155⟩,⟨Z2018,(R (R Z5862 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u113 Z2725 113),Z6999,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4272 u84 84),Z7655,(R Z377 u16 16)⟩,⟨Z1361,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1361,Z1361⟩,⟨Z2155,Z6344,Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R (R Z7179 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z599,(R (R Z4668 u62 62) u126 126),Z599,Z599⟩,⟨Z1519,(R (R (R Z5504 u62 62) u86 86) u126 126),Z1519,Z1519⟩,⟨(R u109 Z2313 109),Z6739,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R (R Z7315 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z959,(R (R Z4896 u62 62) u126 126),Z959,Z959⟩,⟨Z1837,(R Z5647 u90 90),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6888,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3557,Z7414,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7420,(R u65 Z19 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4921 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1858,Z5658,Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z6905,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,Z3837,Z7532,Z189⟩,⟨Z1161,(R Z5219 u86 86),Z1161,Z1161⟩,⟨Z2041,Z5870,Z2041,Z2041⟩,⟨(R Z2755 u62 62),Z7005,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z385,(R (R (R Z4308 u62 62) u84 84) u126 126),Z7664,Z385⟩,⟨Z1381,(R Z5385 u84 84),Z1381,Z1381⟩,⟨Z2195,Z6378,Z2195,Z2195⟩,⟨Z2946,(R (R Z7186 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4704 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1584,(R (R Z5510 u87 87) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6745,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3252,(R (R Z7322 u16 16) u80 80),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7442,(R u1 Z36 1)⟩,⟨Z1002,(R Z4962 u86 86),Z1002,Z1002⟩,⟨Z1888,Z5737,Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3996 u87 87),Z7570,(R u65 Z239 65)⟩,⟨Z1211,Z5253,Z1211,Z1211⟩,⟨Z2059,Z6072,Z2059,Z2059⟩,⟨Z2810,(R (R Z7057 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),(R Z4394 u87 87),Z7728,(R u65 Z434 65)⟩,⟨Z1413,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1413,Z1413⟩,⟨(R u107 Z2226 107),Z6480,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3015 43),Z7218,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4793 u84 84),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1611,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6781,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3328,(R (R Z7341 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7466,(R u65 Z71 65)⟩,⟨(R Z1094 u87 87),Z5026,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,(R (R Z5805 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2650,Z6949,Z2650,Z2650⟩⟩,⟨⟨Z309,Z4076,Z7600,Z309⟩,⟨(R Z1302 u90 90),(R (R Z5310 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(R (R Z6236 u16 16) u80 80),Z2081,Z2081⟩,⟨(R u64 Z2848 64),Z7087,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4472,Z7783,(R u78 Z498 78)⟩,⟨(R u96 Z1458 96),(R Z5448 u86 86),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u43 Z2243 43),Z6576,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3063 64),Z7249,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z750,(R (R (R Z4824 u62 62) u87 87) u126 126),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5583 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6809,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3433,(R (R Z7366 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z148,Z3764,Z7503,Z148⟩,⟨Z1111,Z5055,Z1111,Z1111⟩,⟨Z1988,(R (R Z5837 u62 62) u126 126),Z1988,Z1988⟩,⟨Z2681,Z6974,Z2681,Z2681⟩⟩,⟨⟨Z353,Z4236,Z7635,Z353⟩,⟨Z1320,(R (R Z5346 u84 84) u90 90),Z1320,Z1320⟩,⟨Z2097,Z6310,Z2097,Z2097⟩,⟨Z2879,Z7142,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z558 107),Z4596,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1501,(R Z5487 u86 86),Z1501,Z1501⟩,⟨(R u107 Z2275 107),Z6725,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3103 u128 128),(R (R Z7301 u16 16) u80 80),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z894,Z4875,Z894,Z894⟩,⟨Z1784,(R Z5629 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z6849,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7401,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,Z7425,(R u65 Z23 65)⟩,⟨Z990,(R (R Z4939 u84 84) u90 90),Z990,Z990⟩,⟨Z1869,(R (R Z5678 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z6915,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3854,Z7536,(R Z193 u84 84)⟩,⟨Z1165,(R Z5223 u87 87),Z1165,Z1165⟩,⟨Z2047,Z5984,Z2047,Z2047⟩,⟨(R Z2781 u126 126),Z7017,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z392,(R Z4356 u86 86),Z7678,Z392⟩,⟨Z1387,(R Z5391 u84 84),Z1387,Z1387⟩,⟨Z2202,Z6416,Z2202,Z2202⟩,⟨Z2975,Z7191,Z2975,Z2975⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4732 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1588,(R Z5521 u87 87),Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3262 u128 128),(R (R Z7326 u16 16) u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7448,(R u1 Z43 1)⟩,⟨Z1006,(R Z4970 u87 87),Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R (R Z5748 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),Z6933,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4008,Z7576,(R Z268 u14 14)⟩,⟨(R Z1223 u32 32),(R (R Z5266 u62 62) u126 126),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2063,Z6120,Z2063,Z2063⟩,⟨Z2821,(R (R Z7061 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4416 u62 62) u87 87) u126 126),Z7739,(R u65 Z449 65)⟩,⟨Z1421,(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2230 107),Z6504,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3031 107),Z7227,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z717 78),(R (R Z4799 u86 86) u87 87),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u96 Z1652 96),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3375,(R (R Z7348 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,Z7479,(R u1 Z100 1)⟩,⟨Z1099,(R (R Z5034 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1969,(R (R Z5812 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2654,Z6960,Z2654,Z2654⟩⟩,⟨⟨Z330,Z4104,Z7606,Z330⟩,⟨Z1308,(R (R Z5328 u84 84) u87 87),Z1308,Z1308⟩,⟨Z2085,(R (R Z6248 u16 16) u80 80),Z2085,Z2085⟩,⟨(R u64 Z2854 64),Z7109,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4506 u62 62) u126 126),Z7788,(R u43 Z519 43)⟩,⟨Z1477,(R Z5457 u86 86),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z6586,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3071 64),Z7263,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4831 u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,(R Z5587 u90 90),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6820,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3439,(R (R Z7374 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3793,Z7508,Z161⟩,⟨Z1115,(R Z5197 u84 84),Z1115,Z1115⟩,⟨Z1992,(R (R Z5848 u62 62) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2708 113),Z6982,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,Z4252,Z7646,Z359⟩,⟨Z1324,(R (R (R (R Z5350 u62 62) u84 84) u90 90) u126 126),Z1324,Z1324⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6320,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u128 128),Z7164,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4616 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,(R Z5493 u86 86),Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R (R Z6732 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),(R (R Z7305 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R Z4881 u62 62) u126 126),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨(R u107 Z1815 107),(R (R (R Z5636 u62 62) u90 90) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),Z6853,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3517,Z7406,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7430,(R u65 Z27 65)⟩,⟨Z994,(R Z4949 u84 84),Z994,Z994⟩,⟨Z1879,(R (R Z5705 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7552,(R u65 Z221 65)⟩,⟨Z1170,(R Z5232 u87 87),Z1170,Z1170⟩,⟨Z2051,Z6012,Z2051,Z2051⟩,⟨(R (R Z2785 u86 86) u126 126),Z7029,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4370 u87 87) u90 90),Z7689,(R Z401 u80 80)⟩,⟨Z1394,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1394,Z1394⟩,⟨Z2206,Z6436,Z2206,Z2206⟩,⟨(R (R Z2995 u90 90) u126 126),Z7197,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4749 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1592,(R Z5533 u87 87),Z1592,Z1592⟩,⟨(R u109 Z2327 109),(R (R Z6770 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3272 64),(R (R Z7330 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z7454,(R u65 Z63 65)⟩,⟨Z1044,(R Z4985 u90 90),Z1044,Z1044⟩,⟨(R u109 Z1936 109),Z5789,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2626,Z6937,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4042 u62 62) u126 126),Z7584,(R u78 Z282 78)⟩,⟨Z1255,Z5289,Z1255,Z1255⟩,⟨Z2067,Z6160,Z2067,Z2067⟩,⟨(R Z2837 u87 87),Z7068,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z475,(R Z4448 u90 90),Z7771,Z475⟩,⟨Z1428,(R (R Z5434 u86 86) u90 90),Z1428,Z1428⟩,⟨(R u107 Z2235 107),Z6540,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),Z7234,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z4810 u86 86),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R (R u96 (R Z1674 u80 80) 96) u128 128),(R Z5571 u87 87),(R (R u96 (R Z1674 u80 80) 96) u128 128),(R (R u96 (R Z1674 u80 80) 96) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6794,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3395,(R (R Z7354 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7489,(R u65 Z118 65)⟩,⟨Z1103,Z5047,Z1103,Z1103⟩,⟨Z1976,Z5818,Z1976,Z1976⟩,⟨Z2668,Z6965,Z2668,Z2668⟩⟩,⟨⟨Z341,(R Z4196 u86 86),Z7613,Z341⟩,⟨Z1312,(R (R Z5335 u84 84) u87 87),Z1312,Z1312⟩,⟨Z2089,(R (R Z6280 u16 16) u80 80),Z2089,Z2089⟩,⟨(R u64 Z2860 64),Z7129,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4524,Z7819,(R u107 Z542 107)⟩,⟨Z1490,(R Z5461 u86 86),Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z6616,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3092,(R (R Z7293 u16 16) u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4836 u62 62) u90 90) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,(R Z5603 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6825,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,(R (R Z7384 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z166,Z3813,Z7519,Z166⟩,⟨Z1152,(R Z5207 u84 84),Z1152,Z1152⟩,⟨Z1996,(R (R Z5858 u62 62) u126 126),Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z6992,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,(R Z4266 u84 84),Z7652,Z366⟩,⟨Z1328,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1328,Z1328⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6334,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R (R Z7176 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4644 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1515,(R Z5498 u86 86),Z1515,Z1515⟩,⟨(R u45 Z2310 45),Z6736,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),(R (R Z7310 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z936,(R (R Z4887 u62 62) u126 126),Z936,Z936⟩,⟨(R u107 Z1828 107),(R Z5644 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,Z7411,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,Z7435,(R u65 Z31 65)⟩,⟨Z998,(R Z4954 u86 86),Z998,Z998⟩,⟨Z1884,Z5718,Z1884,Z1884⟩,⟨Z2575,(R (R Z6924 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z231 65),Z3883,Z7559,(R u65 Z231 65)⟩,⟨Z1204,(R Z5236 u90 90),Z1204,Z1204⟩,⟨Z2055,Z6054,Z2055,Z2055⟩,⟨Z2796,(R (R Z7053 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z405 u80 80),(R Z4378 u87 87),Z7703,(R Z405 u80 80)⟩,⟨Z1409,(R Z5411 u84 84),Z1409,Z1409⟩,⟨(R u43 Z2216 43),Z6458,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,Z7210,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4782 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u96 Z1604 96),(R Z5539 u87 87),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u45 Z2331 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,(R (R Z7336 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,Z7458,(R u65 Z67 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R Z5000 u62 62) u126 126),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1955,(R (R Z5794 u62 62) u126 126),Z1955,Z1955⟩,⟨Z2646,Z6942,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z291 78),(R Z4062 u86 86),Z7595,(R u78 Z291 78)⟩,⟨Z1279,(R (R Z5301 u62 62) u126 126),Z1279,Z1279⟩,⟨Z2076,Z6220,Z2076,Z2076⟩,⟨Z2841,Z7074,Z2841,Z2841⟩⟩,⟨⟨(R Z485 u14 14),(R Z4458 u90 90),Z7776,(R Z485 u14 14)⟩,⟨(R Z1435 u32 32),(R (R Z5442 u86 86) u90 90),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2239 107),Z6564,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3047,Z7240,Z3047,Z3047⟩⟩,⟨⟨(R Z746 u16 16),(R Z4817 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,⟨Z3417,(R (R Z7360 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7493,(R u65 Z128 65)⟩,⟨Z1107,Z5051,Z1107,Z1107⟩,⟨Z1983,Z5828,Z1983,Z1983⟩,⟨(R Z2677 u84 84),Z6969,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z349 u87 87),Z4208,Z7627,(R Z349 u87 87)⟩,⟨Z1316,(R (R Z5339 u84 84) u87 87),Z1316,Z1316⟩,⟨Z2093,Z6302,Z2093,Z2093⟩,⟨Z2872,Z7138,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4546 u62 62) u126 126),Z7844,(R u107 Z551 107)⟩,⟨Z1497,(R Z5478 u86 86),Z1497,Z1497⟩,⟨(R u107 Z2271 107),Z6717,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3099 u128 128),(R (R Z7297 u16 16) u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4869,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R Z5621 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z6843,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R (R Z7393 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z176,Z3821,Z7526,Z176⟩,⟨Z1156,(R Z5214 u86 86),Z1156,Z1156⟩,⟨Z2020,(R (R Z5864 u62 62) u126 126),Z2020,Z2020⟩,⟨(R u113 Z2726 113),Z7001,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4280 u84 84),Z7656,(R Z378 u16 16)⟩,⟨Z1362,(R Z5372 u84 84),Z1362,Z1362⟩,⟨Z2175,Z6356,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨Z1524,(R Z5505 u86 86),Z1524,Z1524⟩,⟨(R u109 Z2314 109),Z6740,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3220 64),(R (R Z7316 u16 16) u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z960,(R (R Z4899 u62 62) u126 126),Z960,Z960⟩,⟨Z1849,(R (R (R Z5648 u62 62) u90 90) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6891,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z7415,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7421,(R u65 Z20 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4922 u86 86),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1859,Z5660,Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z6906,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3847,Z7533,(R Z190 u84 84)⟩,⟨Z1162,(R (R (R Z5220 u62 62) u86 86) u126 126),Z1162,Z1162⟩,⟨Z2043,(R (R Z5871 u62 62) u126 126),Z2043,Z2043⟩,⟨(R Z2756 u62 62),Z7006,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z386,(R Z4326 u86 86),Z7665,Z386⟩,⟨Z1382,(R Z5387 u84 84),Z1382,Z1382⟩,⟨Z2197,Z6380,Z2197,Z2197⟩,⟨Z2962,Z7188,Z2962,Z2962⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4716 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1585,(R (R Z5516 u87 87) u90 90),Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6746,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3258 u128 128),(R (R Z7323 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,Z7444,(R u1 Z38 1)⟩,⟨Z1003,(R Z4963 u86 86),Z1003,Z1003⟩,⟨Z1889,(R (R Z5741 u62 62) u126 126),Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,(R Z3998 u90 90),Z7572,Z244⟩,⟨Z1213,Z5257,Z1213,Z1213⟩,⟨Z2060,Z6088,Z2060,Z2060⟩,⟨Z2815,(R (R Z7058 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),(R Z4404 u87 87),Z7736,(R u65 Z437 65)⟩,⟨Z1415,(R Z5416 u84 84),Z1415,Z1415⟩,⟨(R u107 Z2227 107),Z6494,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),Z7219,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4796 u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1614,(R Z5559 u87 87),Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z6782,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R (R Z7343 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z7469,Z88⟩,⟨Z1096,(R (R Z5027 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1964,Z5807,Z1964,Z1964⟩,⟨Z2651,Z6950,Z2651,Z2651⟩⟩,⟨⟨Z310,Z4080,Z7601,Z310⟩,⟨(R Z1304 u90 90),(R (R Z5312 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,(R (R Z6242 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u64 Z2849 64),Z7098,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z500,Z4480,Z7784,Z500⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z5449 u86 86),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R u43 Z2244 43),Z6580,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3065 64),Z7253,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z767,(R Z4825 u87 87),Z767,Z767⟩,⟨Z1731,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1731,Z1731⟩,⟨(R (R Z2485 u80 80) u128 128),Z6810,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3434,(R (R Z7367 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z7504,Z158⟩,⟨Z1112,(R (R Z5056 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1989,(R (R Z5841 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u49 Z2682 49),Z6977,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z4240,Z7639,Z354⟩,⟨Z1321,(R (R Z5347 u84 84) u90 90),Z1321,Z1321⟩,⟨Z2099,Z6312,Z2099,Z2099⟩,⟨Z2882,Z7152,Z2882,Z2882⟩⟩,⟨⟨Z559,Z4604,Z559,Z559⟩,⟨Z1503,(R Z5490 u86 86),Z1503,Z1503⟩,⟨(R u107 Z2276 107),Z6726,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3104 u128 128),(R (R Z7302 u16 16) u80 80),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z907,Z4876,Z907,Z907⟩,⟨(R u43 Z1789 43),(R (R (R Z5630 u62 62) u90 90) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z6850,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7402,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,Z7426,(R u65 Z24 65)⟩,⟨Z991,(R Z4940 u84 84),Z991,Z991⟩,⟨Z1873,(R (R Z5700 u62 62) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2553 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3858,Z7537,Z194⟩,⟨Z1166,(R Z5224 u87 87),Z1166,Z1166⟩,⟨Z2048,Z5992,Z2048,Z2048⟩,⟨(R (R Z2782 u86 86) u126 126),Z7020,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z395,(R (R (R Z4362 u62 62) u86 86) u126 126),Z7680,Z395⟩,⟨Z1388,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1388,Z1388⟩,⟨Z2203,Z6420,Z2203,Z2203⟩,⟨Z2986,Z7192,Z2986,Z2986⟩⟩,⟨⟨(R u45 Z634 45),(R Z4737 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1589,(R Z5529 u87 87),Z1589,Z1589⟩,⟨(R u109 Z2324 109),(R (R Z6766 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R (R Z7327 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,Z7449,(R u1 Z44 1)⟩,⟨Z1007,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1007,Z1007⟩,⟨(R u109 Z1925 109),Z5749,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z6934,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4016,Z7578,(R Z272 u14 14)⟩,⟨(R Z1226 u32 32),Z5267,(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2064,Z6134,Z2064,Z2064⟩,⟨Z2830,(R (R Z7064 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z455,(R Z4420 u87 87),Z7749,Z455⟩,⟨Z1422,(R (R Z5430 u86 86) u87 87),Z1422,Z1422⟩,⟨(R u107 Z2232 107),Z6520,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3033 107),Z7228,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z4801 u86 86),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u96 Z1653 96),(R Z5565 u87 87),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6789,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3378,(R (R Z7349 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z7481,(R u65 Z115 65)⟩,⟨Z1100,(R (R Z5040 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1972,(R (R Z5814 u62 62) u126 126),Z1972,Z1972⟩,⟨Z2659,Z6961,Z2659,Z2659⟩⟩,⟨⟨Z331,Z4108,Z7607,Z331⟩,⟨Z1309,(R (R Z5329 u84 84) u87 87),Z1309,Z1309⟩,⟨Z2086,(R (R Z6250 u16 16) u80 80),Z2086,Z2086⟩,⟨(R u64 Z2857 64),Z7110,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4508 u62 62) u126 126),Z7789,(R u43 Z522 43)⟩,⟨Z1480,(R Z5458 u86 86),Z1480,Z1480⟩,⟨(R u43 Z2248 43),Z6588,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3076,Z7270,Z3076,Z3076⟩⟩,⟨⟨(R Z775 u80 80),(R Z4833 u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1756,(R Z5593 u90 90),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6821,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,(R (R Z7378 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z163,Z3794,Z7512,Z163⟩,⟨Z1149,(R Z5199 u84 84),Z1149,Z1149⟩,⟨Z1993,(R (R Z5850 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2712 113),Z6983,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,(R (R Z4258 u84 84) u87 87),Z7647,Z360⟩,⟨Z1325,(R (R Z5351 u84 84) u90 90),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6326,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2890 u128 128),(R (R Z7173 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4620,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,(R Z5495 u86 86),Z1509,Z1509⟩,⟨(R u45 Z2301 45),Z6733,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3143 109),(R (R Z7307 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4884,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u107 Z1818 107),(R Z5640 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z6854,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3519,Z7407,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7431,(R u65 Z28 65)⟩,⟨Z995,(R (R (R Z4950 u62 62) u84 84) u126 126),Z995,Z995⟩,⟨Z1880,Z5706,Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R (R Z6921 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,Z7553,(R u65 Z225 65)⟩,⟨Z1173,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1173,Z1173⟩,⟨Z2052,Z6042,Z2052,Z2052⟩,⟨(R (R Z2786 u86 86) u126 126),Z7031,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z402,(R (R Z4372 u87 87) u90 90),Z7692,Z402⟩,⟨Z1397,(R Z5408 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z6440,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2996 u90 90),Z7198,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4769 u86 86),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u96 Z1599 96),(R Z5534 u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u109 Z2328 109),(R (R Z6772 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3281 64),(R (R Z7333 u16 16) u80 80),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z7455,(R u65 Z64 65)⟩,⟨Z1045,(R Z4988 u90 90),Z1045,Z1045⟩,⟨Z1939,Z5790,Z1939,Z1939⟩,⟨Z2628,Z6938,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4044 u62 62) u126 126),Z7586,(R u78 Z284 78)⟩,⟨Z1270,(R (R Z5290 u62 62) u126 126),Z1270,Z1270⟩,⟨Z2068,(R (R Z6170 u16 16) u80 80),Z2068,Z2068⟩,⟨(R Z2838 u87 87),Z7069,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4450 u90 90),Z7772,(R Z480 u14 14)⟩,⟨Z1429,(R (R Z5438 u86 86) u90 90),Z1429,Z1429⟩,⟨(R u107 Z2236 107),Z6552,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),Z7236,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z722 78),(R (R (R Z4811 u62 62) u86 86) u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R (R Z5575 u62 62) u87 87) u126 126),(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6796,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3399,(R (R Z7355 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,Z7490,(R u65 Z125 65)⟩,⟨Z1104,Z5048,Z1104,Z1104⟩,⟨Z1979,Z5819,Z1979,Z1979⟩,⟨Z2671,Z6966,Z2671,Z2671⟩⟩,⟨⟨Z344,(R Z4200 u87 87),Z7619,Z344⟩,⟨Z1313,(R (R Z5336 u84 84) u87 87),Z1313,Z1313⟩,⟨Z2090,Z6296,Z2090,Z2090⟩,⟨Z2867,Z7131,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z545 107),Z4532,Z7823,(R u107 Z545 107)⟩,⟨Z1493,(R (R (R Z5462 u62 62) u86 86) u126 126),Z1493,Z1493⟩,⟨(R u43 Z2252 43),Z6620,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3093,(R (R Z7294 u16 16) u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4847 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,(R (R (R Z5606 u62 62) u90 90) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6830,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,(R (R Z7388 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z167,Z3816,Z7522,Z167⟩,⟨Z1153,(R (R Z5209 u86 86) u90 90),Z1153,Z1153⟩,⟨Z2006,(R (R Z5860 u62 62) u126 126),Z2006,Z2006⟩,⟨(R u113 Z2719 113),Z6996,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z369,(R Z4268 u84 84),Z7653,Z369⟩,⟨Z1333,(R Z5362 u84 84),Z1333,Z1333⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6336,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4648,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1516,(R (R (R Z5501 u62 62) u86 86) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2311 45),Z6737,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),(R (R Z7311 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z941,(R (R Z4892 u62 62) u126 126),Z941,Z941⟩,⟨(R u107 Z1830 107),(R (R (R Z5645 u62 62) u90 90) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),(R (R Z6885 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,Z7412,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,Z7436,(R u65 Z32 65)⟩,⟨Z999,(R Z4955 u86 86),Z999,Z999⟩,⟨Z1885,(R (R Z5723 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R (R Z6925 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,Z7567,(R u65 Z232 65)⟩,⟨Z1205,(R Z5239 u90 90),Z1205,Z1205⟩,⟨Z2056,Z6056,Z2056,Z2056⟩,⟨Z2797,(R (R Z7054 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z406,(R Z4380 u87 87),Z7710,Z406⟩,⟨Z1410,(R Z5412 u84 84),Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z6460,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3002 43),Z7215,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4785 u84 84) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u96 Z1605 96),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u45 Z2334 45),(R (R Z6777 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,(R (R Z7338 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7459,(R u65 Z68 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5003,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1956,Z5797,Z1956,Z1956⟩,⟨Z2647,Z6943,Z2647,Z2647⟩⟩,⟨⟨(R Z296 u86 86),(R Z4064 u86 86),Z7597,(R Z296 u86 86)⟩,⟨Z1292,(R (R Z5305 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2077,(R (R Z6233 u16 16) u80 80),Z2077,Z2077⟩,⟨(R u64 Z2842 64),Z7078,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4462 u62 62) u90 90) u126 126),Z7778,(R u78 Z486 78)⟩,⟨(R u96 Z1445 96),(R Z5445 u86 86),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u107 Z2240 107),Z6570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,Z7244,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),(R Z4818 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5580 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),Z6802,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3418,(R (R Z7363 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7499,(R u65 Z130 65)⟩,⟨Z1108,(R (R Z5052 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1984,(R (R Z5833 u62 62) u126 126),Z1984,Z1984⟩,⟨(R Z2678 u84 84),Z6971,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z350 u87 87),Z4212,Z7628,(R Z350 u87 87)⟩,⟨Z1317,(R (R Z5343 u84 84) u90 90),Z1317,Z1317⟩,⟨Z2094,Z6304,Z2094,Z2094⟩,⟨Z2873,Z7139,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4548 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1498,(R (R (R Z5479 u62 62) u86 86) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2272 107),Z6718,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3100 u128 128),(R (R Z7298 u16 16) u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4870,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,(R Z5622 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z6844,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,Z7398,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z178,Z3823,Z7527,Z178⟩,⟨Z1158,(R Z5215 u86 86),Z1158,Z1158⟩,⟨Z2021,(R (R Z5866 u62 62) u126 126),Z2021,Z2021⟩,⟨Z2731,Z7002,Z2731,Z2731⟩⟩,⟨⟨(R Z379 u16 16),(R Z4296 u84 84),Z7657,(R Z379 u16 16)⟩,⟨Z1365,(R Z5382 u84 84),Z1365,Z1365⟩,⟨Z2176,Z6364,Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R (R Z7181 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z607,(R (R Z4688 u62 62) u126 126),Z607,Z607⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R (R Z5506 u62 62) u86 86) u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u109 Z2315 109),Z6741,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3229,(R (R Z7317 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨Z962,(R (R Z4901 u62 62) u126 126),Z962,Z962⟩,⟨Z1850,(R (R (R Z5650 u62 62) u90 90) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6892,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,Z7417,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29709 ok29709)
