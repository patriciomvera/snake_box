import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 13422362664) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323589) (lf 14966734898) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1153055658179723332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900803497552822404) (lf 12885426211) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12685058197) (lf 112163608428616) (lf 12685058197) (lf 12685058197)) (node (lf 1080978823360086160) (lf 140747420631052) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141303419347153)) (node (node (lf 1220629) (lf 927853686511222860) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 918821193455861790) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 1153035863748902932) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 6509813777) (lf 9371873810140984098832) (lf 6509813777) (lf 6509813777)) (node (lf 8412670172895966150788) (lf 900825485033406528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 114361155321906) (lf 16443613413) (lf 16443613413)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 116559775957036) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1062965522482430002) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298226494919463764140)) (node (node (lf 43432789811215) (lf 786499) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292339) (lf 13825212494) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406084) (lf 15838576652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093)) (node (node (lf 954862087049461892) (lf 1144052856904466556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216607263) (lf 927841584031383592) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389402717) (lf 129753378816036) (lf 8389402717) (lf 8389402717)) (lf 141304224522429)) (node (node (lf 88255274378863047984037892) (lf 131951596797976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 8855355999663247949896) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 127556100358206) (lf 16577781927) (lf 16577781927)) (lf 3457327))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 1071952929991475342) (lf 138550143057966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 9126903816) (lf 62127843434573) (lf 62127843434573)) (lf 140203907735759)) (node (node (lf 113811198697607) (lf 1080971123556745246) (lf 113811198697607) (lf 113811198697607)) (node (lf 12215287960) (lf 139654083887216) (lf 12215287960) (lf 12215287960)) (node (lf 1728711) (lf 103363622961166) (lf 1728711) (lf 1728711)) (lf 1103514964915290292)) (node (node (lf 1253401) (lf 9664659472) (lf 1253401) (lf 1253401)) (node (lf 140200551833775) (lf 810742497369554988) (lf 140200551833775) (lf 140200551833775)) (node (lf 876645) (lf 1153049058962374692) (lf 876645) (lf 876645)) (lf 141304358887615)) (node (node (lf 127005875298439) (lf 7527136356769936703512) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 14161084424) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 134155988795496) (lf 128108541542600) (lf 128108541542600)) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 1135014318145765392) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299827) (lf 113261912113206) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843385361) (lf 1153019370268934152) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946281)) (node (node (lf 44531361882121) (lf 954870335466537012) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004373065187498) (lf 783713203023888414) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288921) (lf 103364025614356) (lf 6510288921) (lf 6510288921)) (lf 13872496543863466164312)) (node (node (lf 1302559) (lf 9371765723749927010320) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 900818889574252596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 9003074048749571244070) (lf 1597603) (lf 1597603)) (lf 141304157569216)) (node (node (lf 11745468587) (lf 100066161770526) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 14161182740) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 1153055656971763762) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 786472) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280989769924) (lf 14161576004) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507057823917) (lf 1153055658985029712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 13423108168) (lf 2885787659) (lf 2885787659)) (node (lf 16443154581) (lf 131954818023496) (lf 16443154581) (lf 16443154581)) (node (lf 1728707) (lf 1062939679260966924) (lf 1728707) (lf 1728707)) (lf 1153054011731837136)) (node (node (lf 83418980840614172431630340) (lf 1135019269370642508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139101174472877) (lf 9298113863140357341214) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056415) (lf 1153055654958497812) (lf 2056415) (lf 2056415)) (lf 14020088513050675216444)) (node (node (lf 6510092313) (lf 86871619387416) (lf 6510092313) (lf 6510092313)) (node (lf 6912860231) (lf 8855355995265201438784) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 134152364916786) (lf 16443547813) (lf 16443547813)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 138550008840236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405666967695) (lf 1004410481660166204) (lf 131405666967695) (lf 131405666967695)) (lf 69826572574767)) (node (node (lf 96216999387275) (lf 1335416) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292327) (lf 139651802185806) (lf 12819292327) (lf 12819292327)) (node (lf 9003002017000365523092) (lf 1062947375842476044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528305913909)) (node (node (lf 3691192343) (lf 9664004112) (lf 3691192343) (lf 3691192343)) (node (lf 17114341567) (lf 900825483422728232) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 6936777502612443775012) (lf 14832804045) (lf 14832804045)) (lf 9445872513900345131196)) (node (node (lf 125906229502117) (lf 711652306692849688) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 927853679867445324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 17181425726) (lf 66527500754985) (lf 66527500754985)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 11289920812058490978322) (lf 109963242962996) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 44535523123217) (lf 8707601867903835865096) (lf 44535523123217) (lf 44535523123217)) (lf 140203773485231)) (node (node (lf 7600842263877932630150) (lf 107214061027368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819341483) (lf 783713199668396062) (lf 12819341483) (lf 12819341483)) (node (lf 1826967) (lf 8781505941087655018510) (lf 1826967) (lf 1826967)) (lf 8523817079)) (node (node (lf 10268893333) (lf 7379409277394614468624) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 918828890037256236) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 97867675353126) (lf 1990885) (lf 1990885)) (lf 9445881521099197104318)) (node (node (lf 1035927981061849222) (lf 8855355973274968883224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769540) (lf 116008409006092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 17181802604) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 79791760605869320014209030) (lf 10940039198) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538661720085) (lf 12214796342) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595533) (lf 1153024867827154952) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662171752)) (node (node (lf 9731948680) (lf 954870335600754742) (lf 9731948680) (lf 9731948680)) (node (lf 1126004372394033306) (lf 9297969747952281223198) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 14564368537) (lf 129752305074196) (lf 14564368537) (lf 14564368537)) (lf 8523849851)) (node (node (lf 86441664369572064459407374) (lf 864770299735310352) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 1080962874669400116) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 107763548586026) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 15772016811) (lf 113260301500446) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 140751649538068) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 1153029269363392572) (lf 68727060930637) (lf 68727060930637)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (node (lf 129754989961386) (lf 17046683688) (lf 129754989961386) (lf 129754989961386)) (node (lf 1062970472298815684) (lf 15839420524) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590605) (lf 1153055660864077932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624500363) (lf 13825064995) (lf 13624500363) (lf 13624500363)) (node (lf 9002857884217955877012) (lf 113263388508236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 882798990016725004) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 117110136283283) (lf 1144030864524427348) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356211743) (lf 1134993975838441502) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 6936741473815424745508) (lf 1728667) (lf 1728667)) (lf 141304224768237)) (node (node (lf 352291) (lf 98966247473176) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 954868680561950784) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 114361826410556) (lf 7449927719) (lf 7449927719)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 105015105904783) (lf 105564793733166) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 1098994320709419076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 110620845065368920025317422)) (node (node (lf 113809185431687) (lf 16912449603) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 1062952873400696844) (lf 581655) (lf 581655)) (lf 139104664576181)) (node (node (lf 10268893319) (lf 100065222246416) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117039) (lf 105561169854504) (lf 140200686117039) (lf 140200686117039)) (node (lf 794719) (lf 1153019372147982372) (lf 794719) (lf 794719)) (lf 9445872510601273245884)) (node (node (lf 1026915284114751620) (lf 9297870665461944008728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 954876377143345230) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 17181474884) (lf 62129453998121) (lf 62129453998121)) (lf 3178813))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 12080382004) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 103363220307976) (lf 53331750395977) (lf 53331750395977)) (lf 140203773255855)) (node (node (lf 1187857) (lf 131954482479144) (lf 1187857) (lf 1187857)) (node (lf 12684976283) (lf 918821190502776862) (lf 12684976283) (lf 12684976283)) (node (lf 9076798002143725928598) (lf 6936714443421567451156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577880247)) (node (node (lf 14563877001) (lf 8855148803294062952464) (lf 14563877001) (lf 14563877001)) (node (lf 17248559295) (lf 864786794020339758) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 141304359002305)) (node (node (lf 57727112241161) (lf 954846691940007960) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 116010422517772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 9002857882564526833714) (lf 16846266603) (lf 16846266603)) (lf 3424585))) (node (node (node (lf 110511187370119) (lf 11544059948) (lf 110511187370119) (lf 110511187370119)) (node (lf 12685058227) (lf 112163071557696) (lf 12685058227) (lf 12685058227)) (node (lf 132505178595473) (lf 1153035862943596552) (lf 132505178595473) (lf 132505178595473)) (lf 132507192107241)) (node (node (lf 13959831688) (lf 927847087293972544) (lf 13959831688) (lf 13959831688)) (node (lf 68723839311917) (lf 7600923336363444011038) (lf 68723839311917) (lf 68723839311917)) (node (lf 761931) (lf 7674647256766074994708) (lf 761931) (lf 761931)) (lf 16980599027)) (node (node (lf 999903581552459926) (lf 8855337954478412857360) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 7527172402059630149686) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 130853293113386) (lf 7315693605) (lf 7315693605)) (lf 3227913)) (node (node (lf 24741897609229) (lf 10604183582) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 1062965521542905892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 9003074060844199149628) (lf 68726792233005) (lf 68726792233005)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 34637770743847) (lf 105564659515436) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197523471) (lf 16376389748) (lf 61028197523471) (lf 61028197523471)) (lf 9298240007368016167116)) (node (node (lf 9887797121270128132100) (lf 14228414548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512784544503578662) (lf 13691191372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704738771093) (lf 12751192076) (lf 134704738771093) (lf 134704738771093)) (lf 16846315699)) (node (node (lf 117110136283269) (lf 1135039060579942512) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956063) (lf 900818886352863272) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 104464611000356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719069)) (node (node (lf 1400995) (lf 112160387203096) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 9372026958916594040896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 134153036005436) (lf 15638257831) (lf 15638257831)) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 140753327874156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192090799)) (node (node (lf 96217938911371) (lf 878307491057238046) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953493657) (lf 16912449632) (lf 12953493657) (lf 12953493657)) (node (lf 1827033) (lf 140753058463756) (lf 1827033) (lf 1827033)) (lf 134705544077493)) (node (node (lf 10671546503) (lf 113259361976336) (lf 10671546503) (lf 10671546503)) (node (lf 17114325175) (lf 8053850152) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 1153025969217847332) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 30239724216359) (lf 783709906099617816) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013061) (lf 138546787582048) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 134154378182736) (lf 132506789404873) (lf 132506789404873)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 878307490117713936) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 139650057355316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 127552476479496) (lf 53331750395921) (lf 53331750395921)) (lf 9372026984762365821102)) (node (node (lf 1140973577) (lf 1144008874291871788) (lf 1140973577) (lf 1140973577)) (node (lf 16845889707) (lf 86869471985694) (lf 16845889707) (lf 16845889707)) (node (lf 8120901717) (lf 1153011674492731412) (lf 8120901717) (lf 8120901717)) (lf 1144050111280365750)) (node (node (lf 10671579275) (lf 8855220860888101011472) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 7822284277342989189172) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 7010609516003201613862) (lf 1925315) (lf 1925315)) (lf 1157564759124345024)) (node (node (lf 10994466657705893576714) (lf 10603528222) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 127557509644300) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 1153035865762168882) (lf 16040943819) (lf 16040943819)) (lf 3457357))) (node (node (node (lf 110511187435657) (lf 12080930868) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517816152213) (lf 131954281152576) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178546321) (lf 1153055654153191432) (lf 132505178546321) (lf 132505178546321)) (lf 132507192074449)) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656064065580) (lf 900806793335734302) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1007691) (lf 9002857866071852417044) (lf 1007691) (lf 1007691)) (lf 17114816747)) (node (node (lf 2080579601) (lf 927820694518611984) (lf 2080579601) (lf 2080579601)) (node (lf 125908377182341) (lf 9372080996614564446262) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 8560172049193664806954) (lf 15906709733) (lf 15906709733)) (lf 3178773)) (node (node (lf 59926403964941) (lf 11677319208) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 14966636582) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091627) (lf 1153055657777070142) (lf 139104396091627) (lf 139104396091627)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 103915460059301) (lf 13690830888) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 14161510460) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 9003056057440805912656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900803498022609030) (lf 12886237248) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16443220149) (lf 113263120072776) (lf 16443220149) (lf 16443220149)) (node (lf 1080978823225868432) (lf 765702099425329164) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 141303419314385)) (node (node (lf 46730922074117) (lf 954875284275494988) (lf 46730922074117) (lf 46730922074117)) (node (lf 16980091061) (lf 927828391100006430) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 8707908119275567382548) (lf 2056413) (lf 2056413)) (lf 68727329366077)) (node (node (lf 6510092319) (lf 1080943082923098128) (lf 6510092319) (lf 6510092319)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 127555295051826) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585039) (lf 11543511084) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644899552838074382) (lf 140751649783858) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9298240007367613317292)) (node (node (lf 43433863553039) (lf 1597536) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282388647) (lf 131955220676686) (lf 12282388647) (lf 12282388647)) (node (lf 8117540287063797563540) (lf 15972810764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867061)) (node (node (lf 954862087250813060) (lf 83572547584016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575607) (lf 100062001020968) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 130852890460196) (lf 6241820749) (lf 6241820749)) (lf 139104664527069)) (node (node (lf 88255274414891845003001860) (lf 10201530392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 927851480844189768) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 129755123646526) (lf 15503777959) (lf 15503777959)) (lf 3162419))) (node (node (node (lf 882795696851320965) (lf 3359103) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1071961176664260750) (lf 139649654702126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523155985) (lf 140746615259144) (lf 44535523155985) (lf 44535523155985)) (lf 140203907735727)) (node (node (lf 113811198828687) (lf 107212987891742) (lf 113811198828687) (lf 113811198828687)) (node (lf 12886392984) (lf 16912449656) (lf 12886392984) (lf 12886392984)) (node (lf 2023635) (lf 114358739402766) (lf 2023635) (lf 2023635)) (lf 9298262528114529304756)) (node (node (lf 1677910037) (lf 138548129792016) (lf 1677910037) (lf 1677910037)) (node (lf 140200551833759) (lf 810742498980167724) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 9003074047650059616292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204310388927)) (node (node (lf 819750800901554310) (lf 7600923333064909127704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668971721) (lf 14966390792) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957033582792) (lf 17181769832) (lf 131957033582792) (lf 131957033582792)) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 10939990040) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 116560447045686) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 7231970428395444469768) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946257)) (node (node (lf 5435957261) (lf 107214464286772) (lf 5435957261) (lf 5435957261)) (node (lf 1126004373065187482) (lf 783713204634501150) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8120901705) (lf 104463537258516) (lf 8120901705) (lf 8120901705)) (lf 1693419988264484952)) (node (node (lf 2080563215) (lf 7379562399781945344016) (lf 2080563215) (lf 2080563215)) (node (lf 97926681079912863791333380) (lf 954862083492184116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 97867943788586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371)) (node (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 8634004080183119200394) (lf 14966489108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 9002866895261339729980) (lf 1941613) (lf 1941613)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 103365704237220) (lf 16107044904) (lf 103365704237220) (lf 103365704237220)) (node (lf 1062963875027697860) (lf 14161674320) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104396091597) (lf 9003074085033454960744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 13422755912) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990867) (lf 11140382732) (lf 1990867) (lf 1990867)) (lf 1153054011731804368)) (node (node (lf 10182981059645083369476) (lf 1144026468625399884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1135012671898681516) (lf 1080950779504492574) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826971) (lf 91270471270436) (lf 1826971) (lf 1826971)) (lf 14020088513050138345532)) (node (node (lf 6510092305) (lf 10200875032) (lf 6510092305) (lf 6510092305)) (node (lf 5302181895) (lf 927847082797678656) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 17181327410) (lf 15369543845) (lf 15369543845)) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 105015105904807) (lf 139649520484396) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717255) (lf 1044951124644003900) (lf 131405532717255) (lf 131405532717255)) (lf 62129856700463)) (node (node (lf 113809185431691) (lf 1597560) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577454263) (lf 14227865684) (lf 16577454263) (lf 16577454263)) (node (lf 729159) (lf 140749434142732) (lf 729159) (lf 729159)) (lf 68727329169461)) (node (node (lf 3691241495) (lf 94567664025616) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372703) (lf 954868679756480552) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353237) (lf 7674647265562168016932) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345000124)) (node (node (lf 125905692565637) (lf 6420178589958019465240) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527523827993837576) (lf 8855365009061525962828) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642341) (lf 114362363281476) (lf 66528037642341) (lf 66528037642341)) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 112162266251316) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 91268592222216) (lf 62128917192783) (lf 62128917192783)) (lf 140203773452495)) (node (node (lf 7600842271574581174410) (lf 105564055535656) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12685041835) (lf 819741997224230942) (lf 12685041835) (lf 12685041835)) (node (lf 2023623) (lf 1153035863346249742) (lf 2023623) (lf 2023623)) (lf 8121147447)) (node (node (lf 10268893321) (lf 7526983229984559317008) (lf 10268893321) (lf 10268893321)) (node (lf 4362592317) (lf 94566053838892) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 103365233573926) (lf 1876163) (lf 1876163)) (lf 9445881518900173848766)) (node (node (lf 8486322024707295297670) (lf 918817894920978456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 116009617113100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 134156391448686) (lf 7315742763) (lf 7315742763)) (lf 3227973))) (node (node (node (lf 79791760605869320014209028) (lf 13087522846) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64325524299813) (lf 138550679928886) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858316945) (lf 1153025967338799112) (lf 114912858316945) (lf 114912858316945)) (lf 1657386792662171728)) (node (node (lf 114358941237384) (lf 100066497855542) (lf 114358941237384) (lf 114358941237384)) (node (lf 1548349) (lf 7084369466302363254814) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 134150351650836) (lf 14564270233) (lf 14564270233)) (lf 8523833459)) (node (node (lf 87421577519247) (lf 8855301925681393827856) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840344261) (lf 864791190456238134) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 114360618450986) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 8633859947400709554314) (lf 116558836432926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 140752454844436) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 8560226102284798001212) (lf 68727060930605) (lf 68727060930605)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 95669054717996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 15839518828) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1153055660998295662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 909820593553129611) (lf 13825761358) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1062942977795899404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332147)) (node (node (lf 99516071190661) (lf 1144030866671910996) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956087) (lf 819750793317302312) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 8707628904894762926116) (lf 2056395) (lf 2056395)) (lf 141304224768189)) (node (node (lf 417827) (lf 100065759117336) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 954868682172563520) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 127555966140476) (lf 16040927463) (lf 16040927463)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 109962840309806) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 140751649931332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 110621361574202983892762670)) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953510069) (lf 139652204838996) (lf 12953510069) (lf 12953510069)) (node (lf 974871) (lf 1062957271447273484) (lf 974871) (lf 974871)) (lf 139104664461525)) (node (node (lf 12282175639) (lf 105562780467216) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117023) (lf 109957605818408) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 8707709969688055742500) (lf 778319) (lf 778319)) (lf 2089087)) (node (node (lf 1026919682161262724) (lf 83569326489624) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 1080977167783559246) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 127557308317776) (lf 66527500509225) (lf 66527500509225)) (lf 3244349))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 104462731952136) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762366017742)) (node (node (lf 9346855575561) (lf 138551552344104) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845873323) (lf 927828389891735582) (lf 16845873323) (lf 16845873323)) (node (lf 1777753) (lf 7674584206371291693076) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 972861642219094152) (lf 9371657637358869921808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17248559293) (lf 8855364992568851546158) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 134151559610406) (lf 1892547) (lf 1892547)) (lf 141304358904001)) (node (node (lf 57727112224777) (lf 83570937561112) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 116011227922444) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 1153024870645727282) (lf 15906726091) (lf 15906726091)) (lf 3457353))) (node (node (node (lf 84122371432581) (lf 13087637548) (lf 84122371432581) (lf 84122371432581)) (node (lf 12148170917) (lf 113262583201856) (lf 12148170917) (lf 12148170917)) (node (lf 132505178579145) (lf 9003056017858387312648) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363565)) (node (node (lf 3422724115) (lf 107215269396544) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810925) (lf 864777996316704798) (lf 68723570810925) (lf 68723570810925)) (node (lf 1007709) (lf 8707664924895688933396) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 999903581552459918) (lf 7600977371862391160848) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 7600977392753112088630) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 134151828045866) (lf 7852564549) (lf 7852564549)) (lf 3293449)) (node (node (lf 59926403964965) (lf 138549069316126) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827885064449117683724) (lf 1062972118612672548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630630956) (lf 1153055657642852412) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 109962706092076) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 2097363) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298240007368016167084)) (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437512784544503578646) (lf 138552156323916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 13153894412) (lf 121510330671253) (lf 121510330671253)) (lf 9224480056519836713138)) (node (node (lf 810731505810817156) (lf 1144046259834699888) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307647519) (lf 1080962874132037672) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 107763145932836) (lf 1810525) (lf 1810525)) (lf 141304224719037)) (node (node (lf 1466531) (lf 113259898847256) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1135012667536113728) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 17181409340) (lf 16577847527) (lf 16577847527)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 131404458745999) (lf 11677728814) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 140753462091886) (lf 1712209) (lf 1712209)) (lf 140203907735783)) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 113810124955787) (lf 113810124955787)) (node (lf 105565331554456) (lf 17046683744) (lf 105565331554456) (lf 105565331554456)) (node (lf 1777863) (lf 1099008059235991564) (lf 1777863) (lf 1777863)) (lf 1135041812513980628)) (node (node (lf 12282224791) (lf 116557896908816) (lf 12282224791) (lf 12282224791)) (node (lf 12819226783) (lf 6715425585324827770924) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 9002947946860493013028) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 88859811084653856798556166) (lf 819738703118647320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1144052852273938552) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 17181573200) (lf 132506789388489) (lf 132506789388489)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 129751499767816) (lf 62127843418129) (lf 62127843418129)) (lf 9372026984762097385646)) (node (node (lf 44531361898505) (lf 900827139535339566) (lf 44531361898505) (lf 44531361898505)) (node (lf 12013887643) (lf 1144001175226744862) (lf 12013887643) (lf 12013887643)) (node (lf 5973385241) (lf 8707610881700160389140) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164312)) (node (node (lf 1302683) (lf 9297942718657935556624) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 864790092555223092) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8781505954281794551846) (lf 1925283) (lf 1925283)) (lf 141304291885248)) (node (node (lf 10994736874783114616866) (lf 94568603549726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15772262603) (lf 134154579509260) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 8707908135768241799218) (lf 16040943787) (lf 16040943787)) (lf 3359055))) (node (node (node (lf 684626317392527492) (lf 13087703092) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 134702322573477) (lf 12885884992) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080978823360118984) (lf 9529573388) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419363537)) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 8855337962174994251806) (lf 12953559221) (lf 12953559221)) (node (lf 1007643) (lf 1153024868632461332) (lf 1007643) (lf 1007643)) (lf 2089211)) (node (node (lf 4362330137) (lf 8855364976076177129488) (lf 4362330137) (lf 4362330137)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9003056036550084984874) (lf 16443580645) (lf 16443580645)) (lf 3227925)) (node (node (lf 33538124849165) (lf 12080021544) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 14161362986) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 1153035866970128452) (lf 132507057873101) (lf 132507057873101)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3228003) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 13825065000) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 14966816828) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1153051260938453072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900803498022609028) (lf 12885450816) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12148056213) (lf 116561655005256) (lf 12148056213) (lf 12148056213)) (node (lf 696403) (lf 11006148620) (lf 696403) (lf 696403)) (lf 1153054011731837160)) (node (node (lf 46732801155093) (lf 1080976073842098252) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 8855364983772758523934) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 1153049057888632852) (lf 1810587) (lf 1810587)) (lf 14020088513050675347548)) (node (node (lf 4362280977) (lf 9372026932528314974224) (lf 4362280977) (lf 4362280977)) (node (lf 5302198343) (lf 7600977398250670227520) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 129754318340146) (lf 15906676901) (lf 15906676901)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 11142328842320922066958) (lf 131952938975276) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912858300559) (lf 140752455090226) (lf 114912858300559) (lf 114912858300559)) (lf 1957999)) (node (node (lf 43433863667727) (lf 16107462768) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388631) (lf 13825409102) (lf 12282388631) (lf 12282388631)) (node (lf 9003002018649834406036) (lf 16375513100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306045013)) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 1080963973643681832) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 134151425392676) (lf 8389369941) (lf 8389369941)) (lf 139104664527037)) (node (node (lf 88255274414894044026257412) (lf 138548666662936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 8855365006862502707272) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 130854635290686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309875))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 100067638165556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 78074452492296) (lf 53331750412361) (lf 53331750412361)) (lf 132507191861423)) (node (node (lf 6420178585566483398790) (lf 1134996726899245086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12886376600) (lf 17046683768) (lf 12886376600) (lf 12886376600)) (node (lf 1728663) (lf 127552879132686) (lf 1728663) (lf 1728663)) (lf 1135041811574325428)) (node (node (lf 1677893641) (lf 139647641436176) (lf 1677893641) (lf 1677893641)) (node (lf 140200551768223) (lf 819749698234925100) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892581) (lf 1153055656032239652) (lf 1892581) (lf 1892581)) (lf 9445881521099734106334)) (node (node (lf 1035927981531652258) (lf 8855301930079440338968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035209) (lf 950362884595482632) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033566408) (lf 130857722298476) (lf 131957033566408) (lf 131957033566408)) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 13087473688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64324987412517) (lf 12214599734) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901283135817486237712) (lf 7674692286165279014920) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129856913489)) (node (node (lf 5435957257) (lf 1135014320561684532) (lf 5435957257) (lf 5435957257)) (node (lf 1126004373065121946) (lf 7822230222052832739358) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8120901657) (lf 114359142055956) (lf 8120901657) (lf 8120901657)) (lf 1693419988130267224)) (node (node (lf 4228112407) (lf 7527136352371890192400) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 98964100350004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 103365502009386) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 950367283447365652) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 7674728343549600366652) (lf 62129722712141) (lf 62129722712141)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 983080) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815690) (lf 15570985064) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091565) (lf 1153051262549065832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 13691543628) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 138551887888456) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728659) (lf 11408850956) (lf 1728659) (lf 1728659)) (lf 1153054011597586640)) (node (node (lf 99516071190675) (lf 116561319755860) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 86869472444446) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 8707610890496253411364) (lf 1728715) (lf 1728715)) (lf 14020088509751603462204)) (node (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 8855365002464456196160) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 104466221613116) (lf 7449944167) (lf 7449944167)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 98967723868206) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 1044957721713770556) (lf 131405532717199) (lf 131405532717199)) (lf 69826438291503)) (node (node (lf 87420906365063) (lf 16912449571) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282290327) (lf 131955623329876) (lf 12282290327) (lf 12282290327)) (node (lf 974937) (lf 882808885621522444) (lf 974937) (lf 974937)) (lf 112434676543674628493180980)) (node (node (lf 10268893331) (lf 95667175669776) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117047) (lf 105559559241768) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353229) (lf 8707664933691781955620) (lf 16980353229) (lf 16980353229)) (lf 9445872513899808129212)) (node (node (lf 810742502000967812) (lf 7600770210677578252312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485877768) (lf 1080976068271931468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 127556503011396) (lf 66528037642313) (lf 66528037642313)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 100617462112403) (lf 113261777895476) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412305) (lf 8707610875103090622472) (lf 53331750412305) (lf 53331750412305)) (lf 140203773452463)) (node (node (lf 7600842271574581174406) (lf 107215269134376) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685041819) (lf 864777994169024542) (lf 12685041819) (lf 12685041819)) (node (lf 1630359) (lf 90169885884436) (lf 1630359) (lf 1630359)) (lf 8523800631)) (node (node (lf 10268876937) (lf 7600770206279531741200) (lf 10268876937) (lf 10268876937)) (node (lf 175926223028284) (lf 1144008871808794668) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 104464745218086) (lf 1876131) (lf 1876131)) (lf 9408965512754617893054)) (node (node (lf 22542605918217) (lf 9298077831044803428376) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 1728524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 17181818990) (lf 7449960491) (lf 7449960491)) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 1335336) (lf 84122371432583) (lf 84122371432583)) (node (lf 64325524299797) (lf 139650191573046) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595529) (lf 8560172030501967134728) (lf 132505178595529) (lf 132505178595529)) (lf 1657386792662138960)) (node (node (lf 13959831694) (lf 1135007172595253302) (lf 13959831694) (lf 13959831694)) (node (lf 35738221977645) (lf 819742001653530654) (lf 35738221977645) (lf 35738221977645)) (node (lf 119311240331416) (lf 17181081620) (lf 119311240331416) (lf 119311240331416)) (lf 8523833451)) (node (node (lf 105014032031887) (lf 9371810759746200797200) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 864791192066850870) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 127554758180906) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 1417261) (lf 10603986974) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 14161313828) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1153035866433257532) (lf 62129722466349) (lf 62129722466349)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 129754989961380) (lf 98967589650476) (lf 129754989961380) (lf 129754989961380)) (node (lf 61028331806791) (lf 15973736558) (lf 61028331806791) (lf 61028331806791)) (lf 130307497500845)) (node (node (lf 42334217707533) (lf 13825065027) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 13690994764) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 11945787404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 117108257235077) (lf 139651063988320) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356146207) (lf 1144009971319816232) (lf 35738356146207) (lf 35738356146207)) (node (lf 1663131) (lf 97867541135396) (lf 1663131) (lf 1663131)) (lf 139105067245805)) (node (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 9298113881832055013440) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 129754989428796) (lf 16577798375) (lf 16577798375)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 112161863598126) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 140751650029648) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735787)) (node (node (lf 113810124972175) (lf 17046986878) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282405017) (lf 16107044960) (lf 12282405017) (lf 12282405017)) (node (lf 103367511432038938879508502) (lf 140750642249740) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664461493)) (node (node (lf 10671546515) (lf 109960827043856) (lf 10671546515) (lf 10671546515)) (node (lf 12819292335) (lf 113256140750888) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 9002857874867945439268) (lf 1040479) (lf 1040479)) (lf 14093884496544902529118)) (node (node (lf 8412526040113556504708) (lf 83570937102360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 116556286394452) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 129756331606096) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309885))) (node (node (node (lf 13355835527) (lf 878288798419763216) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 12080578612) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 107761266884616) (lf 44535388905489) (lf 44535388905489)) (lf 9372026984762366017710)) (node (node (lf 1140973581) (lf 139651063988264) (lf 1140973581) (lf 1140973581)) (node (lf 12819259563) (lf 86867861372958) (lf 12819259563) (lf 12819259563)) (node (lf 6510288981) (lf 8707601874500905631764) (lf 6510288981) (lf 6510288981)) (lf 17114783927)) (node (node (lf 1269787) (lf 1143993478645350416) (lf 1269787) (lf 1269787)) (node (lf 140750441922748) (lf 95665565466670) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 17181229094) (lf 1892515) (lf 1892515)) (lf 141304224686273)) (node (node (lf 1333122667058085896) (lf 9298239960631389061144) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1663051) (lf 122608297689100) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1153025970157371442) (lf 15906726059) (lf 15906726059)) (lf 3490121))) (node (node (node (lf 110510650499205) (lf 11678277678) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148170901) (lf 116561118134336) (lf 12148170901) (lf 12148170901)) (node (lf 114912724066449) (lf 1153049057083326472) (lf 114912724066449) (lf 114912724066449)) (lf 132507192107217)) (node (node (lf 10134659219) (lf 1080969474624847936) (lf 10134659219) (lf 10134659219)) (node (lf 1423172670715232300) (lf 8855301933377975222302) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 680011) (lf 9002812830075578630164) (lf 680011) (lf 680011)) (lf 2072827)) (node (node (lf 999903581552427150) (lf 918813495263854608) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111747289221) (lf 100063611977782) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 17181261866) (lf 7852564517) (lf 7852564517)) (lf 3244301)) (node (node (lf 33538124898317) (lf 139648580960286) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947084) (lf 140751649669156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 1153029269497610302) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 112161729380396) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 2097375) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8855504637150434525356)) (node (node (lf 1171471) (lf 786467) (lf 1171471) (lf 1171471)) (node (lf 11437512780695877238806) (lf 139651667968076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134705007206549) (lf 13959299084) (lf 134705007206549) (lf 134705007206549)) (lf 2007157)) (node (node (lf 954846693886673028) (lf 138551552344184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672815) (lf 98964099989544) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 114360215797796) (lf 6510321749) (lf 6510321749)) (lf 141304224653533)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 7600977402648716738632) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 107764890763326) (lf 16040911047) (lf 16040911047)) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 131953073193006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523156041) (lf 140753864646772) (lf 44535523156041) (lf 44535523156041)) (lf 132507192058063)) (node (node (lf 96217938911367) (lf 954870333990141982) (lf 96217938911367) (lf 96217938911367)) (node (lf 12886393012) (lf 16107110512) (lf 12886393012) (lf 12886393012)) (node (lf 2023641) (lf 140753326931980) (lf 2023641) (lf 2023641)) (lf 1135041812513980596)) (node (node (lf 12282159239) (lf 9664462864) (lf 12282159239) (lf 12282159239)) (node (lf 17114325167) (lf 7379508371979579588652) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 1153035864822644772) (lf 1826975) (lf 1826975)) (lf 141304358985967)) (node (node (lf 100617059360903) (lf 9371765728147973521432) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455598217) (lf 116007603634184) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 129757942218856) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408193))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 109963377180726) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192777) (lf 134149546344456) (lf 62128917192777) (lf 62128917192777)) (lf 9372022478413690945710)) (node (node (lf 5435957263) (lf 1080971124630487086) (lf 5435957263) (lf 5435957263)) (node (lf 16845791403) (lf 774706005379743774) (lf 16845791403) (lf 16845791403)) (node (lf 6510288969) (lf 93468420816916) (lf 6510288969) (lf 6510288969)) (lf 1693419988264583272)) (node (node (lf 1269907) (lf 9371729694952907980816) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 8707745999584586399782) (lf 1990851) (lf 1990851)) (lf 1157564759124345024)) (node (node (lf 90068884478223274941366282) (lf 95668115193886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 14966439950) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 1153049059901898802) (lf 16846250155) (lf 16846250155)) (lf 3440975))) (node (node (node (lf 7379382255801213173892) (lf 12215148598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702322573461) (lf 138551351017536) (lf 134702322573461) (lf 134702322573461)) (node (lf 941365585509941392) (lf 1098956382188716044) (lf 941365585509941392) (lf 941365585509941392)) (lf 141303419347177)) (node (node (lf 12013756563) (lf 109964249989192) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 900806794946347038) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 1153025968144105492) (lf 1827037) (lf 1827037)) (lf 2056435)) (node (node (lf 6509813785) (lf 927820696129224720) (lf 6509813785) (lf 6509813785)) (node (lf 8412634141899923931268) (lf 7600959383852160712768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 103366038880306) (lf 15638241477) (lf 15638241477)) (lf 3277077)) (node (node (lf 59927477723173) (lf 12214255656) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 14966669354) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 8707908145663846449220) (lf 132507057873069) (lf 132507057873069)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884139) (lf 14227767336) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898132676) (lf 14966833214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 1153052360450097232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (node (lf 16443154597) (lf 13422559304) (lf 16443154597) (lf 16443154597)) (node (lf 1745107) (lf 846766893925957644) (lf 1745107) (lf 1745107)) (lf 1085498367919587536)) (node (node (lf 10182836929063844724740) (lf 112163273244748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139101174472885) (lf 954849990474891294) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827019) (lf 9003074038853966594068) (lf 1827019) (lf 1827019)) (lf 14020088513050675347516)) (node (node (lf 6509764625) (lf 1143993478646005776) (lf 6509764625) (lf 6509764625)) (node (lf 6912811079) (lf 918839883542921280) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 130853829984306) (lf 16443547845) (lf 16443547845)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 11543707692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405666967751) (lf 950367286131720252) (lf 131405666967751) (lf 131405666967751)) (lf 69826572574799)) (node (node (lf 87420906365067) (lf 16107724912) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577388723) (lf 138552290541646) (lf 16577388723) (lf 16577388723)) (node (lf 9002984002601856041108) (lf 2097164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306044981)) (node (node (lf 2080579607) (lf 86871082516496) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 1144014369366392872) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 17181212708) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345131228)) (node (node (lf 99517413499013) (lf 139648178307096) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1080973869248675912) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 134153170223166) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 90169080578056) (lf 62127843434569) (lf 62127843434569)) (lf 140203773485263)) (node (node (lf 7600770206283894702214) (lf 1135014319085289502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819341491) (lf 139654889193596) (lf 12819341491) (lf 12819341491)) (node (lf 2023647) (lf 17181032462) (lf 2023647) (lf 2023647)) (lf 2023543)) (node (node (lf 10330573011789929414664) (lf 711647908646338576) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9371810785588483047582) (lf 900814491527741484) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 93469628776486) (lf 1925349) (lf 1925349)) (lf 9445881521099733975230)) (node (node (lf 1035923583015338118) (lf 864774699392434200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 1004406080123928584) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 134156257230956) (lf 1925227) (lf 1925227)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 107212584583192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412501) (lf 131953610063926) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858317001) (lf 8560136001704948105224) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695761)) (node (node (lf 114908697059465) (lf 900827140072210486) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126003272882405530) (lf 810734802398773278) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 14564368585) (lf 127553281785876) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 4228112399) (lf 7600923328666862616592) (lf 4228112399) (lf 4228112399)) (node (lf 97926681115943859833552900) (lf 1135006070466150452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 104465013653546) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 11745452171) (lf 112160789856286) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1062965520469164052) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662989) (lf 8560172059089269456956) (lf 62129722662989) (lf 62129722662989)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 129753983303844) (lf 16912449576) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472097464516) (lf 15571083368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 1153055660595642472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476885643) (lf 13691805772) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 139651399532616) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 846770192460890124) (lf 1744981) (lf 1744981)) (lf 7852679219)) (node (node (lf 117108257235091) (lf 1135023667417153620) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356211759) (lf 1080950780041494558) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 93469494558756) (lf 2056403) (lf 2056403)) (lf 141304224768245)) (node (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 927847084408291392) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 107764756545596) (lf 7047274535) (lf 7047274535)) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 140752455172156) (lf 131405532684431) (lf 131405532684431)) (lf 69826438094895)) (node (node (lf 96216999387271) (lf 16912769148) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577388711) (lf 14228062292) (lf 16577388711) (lf 16577388711)) (node (lf 974919) (lf 1044938474622779404) (lf 974919) (lf 974919)) (lf 139104664576213)) (node (node (lf 10671562903) (lf 98965710602256) (lf 10671562903) (lf 10671562903)) (node (lf 106115691307167) (lf 1080969471201902632) (lf 106115691307167) (lf 106115691307167)) (node (lf 138553297895628) (lf 9002812838871671652388) (lf 138553297895628) (lf 138553297895628)) (lf 9335178535360133824700)) (node (node (lf 1026919682631049378) (lf 8855148807692109463576) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485861384) (lf 112158239883340) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 129755526299716) (lf 66528037642281) (lf 66528037642281)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434513) (lf 93467615510536) (lf 62127843434513) (lf 62127843434513)) (lf 131407143362735)) (node (node (lf 7600842271574514024582) (lf 13087014952) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16845873331) (lf 900806791724859422) (lf 16845873331) (lf 16845873331)) (node (lf 2023575) (lf 6567779561946705330196) (lf 2023575) (lf 2023575)) (lf 17114783987)) (node (node (lf 14563877013) (lf 711647912404434960) (lf 14563877013) (lf 14563877013)) (node (lf 12953575613) (lf 864786792409727022) (lf 12953575613) (lf 12953575613)) (node (lf 1925351) (lf 114360350015526) (lf 1925351) (lf 1925351)) (lf 141304359002353)) (node (node (lf 57727112241189) (lf 954846690329395224) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 1826828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 17181868148) (lf 16040960235) (lf 16040960235)) (lf 3342661))) (node (node (node (lf 110510650499207) (lf 1597480) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987297813) (lf 109964048269376) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858284177) (lf 8707745983091911983112) (lf 114912858284177) (lf 114912858284177)) (lf 1657386792527921232)) (node (node (lf 114358941237384) (lf 1144021519950659638) (lf 114358941237384) (lf 114358941237384)) (node (lf 68723839311925) (lf 7527136360068471586846) (lf 68723839311925) (lf 68723839311925)) (node (lf 761939) (lf 6936777493816350752788) (lf 761939) (lf 761939)) (lf 17114833147)) (node (node (lf 999886538786652302) (lf 7527172381168909221904) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 9371810780636921724982) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 129753781469226) (lf 7315693637) (lf 7315693637)) (lf 3178761)) (node (node (lf 33538124898341) (lf 131951999451166) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 14966620196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429613) (lf 1153049060572987452) (lf 68726792429613) (lf 68726792429613)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 16376291444) (lf 44535523106831) (lf 44535523106831)) (lf 139104127393965)) (node (node (lf 9887797121270329483274) (lf 13826023502) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11437260579116744491030) (lf 131955086458956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 12616957964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 117110136316053) (lf 131954482544752) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956079) (lf 864790088797028392) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056347) (lf 103365099356196) (lf 2056347) (lf 2056347)) (lf 141304224719085)) (node (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 1080969471202164800) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 130854501072956) (lf 15638257863) (lf 15638257863)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746023) (lf 113261375242286) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 1099008065611399276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192090831)) (node (node (lf 113811198713999) (lf 17047249022) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953510041) (lf 983136) (lf 12953510041) (lf 12953510041)) (node (lf 1777875) (lf 140751447654412) (lf 1777875) (lf 1777875)) (lf 139104664330421)) (node (node (lf 12282159251) (lf 112159850332176) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 131948912312360) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 1153024869706203172) (lf 778271) (lf 778271)) (lf 14093884496544902398014)) (node (node (lf 1368103) (lf 6715398552731947221016) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1135023662652194900) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 130855843250256) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326269))) (node (node (node (lf 11208417415) (lf 107212047712272) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 138550545711156) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 114358336749576) (lf 62128917192781) (lf 62128917192781)) (lf 8855513644349823500462)) (node (node (lf 44531361898509) (lf 783720904101576748) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819194011) (lf 1080950779504033822) (lf 12819194011) (lf 12819194011)) (node (lf 5973385289) (lf 9002749779680795328532) (lf 5973385289) (lf 5973385289)) (lf 16577781943)) (node (node (lf 10671579283) (lf 6715398548333900709904) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 7379562419573154644020) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1153019372282200102) (lf 1990891) (lf 1990891)) (lf 141304291885296)) (node (node (lf 1400875) (lf 1143997876692516888) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 116011630624780) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 9002947954557074407474) (lf 16846282987) (lf 16846282987)) (lf 3391821))) (node (node (node (lf 110511187370117) (lf 13087653934) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443154611) (lf 12885688384) (lf 16443154611) (lf 16443154611)) (node (lf 132505178579089) (lf 1153051256106614792) (lf 132505178579089) (lf 132505178579089)) (lf 141303419363561)) (node (node (lf 10403094675) (lf 1135014321366990912) (lf 10403094675) (lf 10403094675)) (node (lf 1423205656265465900) (lf 7600959365160463040542) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1007699) (lf 1153019371074240532) (lf 1007699) (lf 1007699)) (lf 17114816755)) (node (node (lf 8191210140077751713934) (lf 8855355968876922372112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840311429) (lf 1144014369366736950) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 8707709972986590625834) (lf 6778560549) (lf 6778560549)) (lf 3293453)) (node (node (lf 59927477723179) (lf 11543085096) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114897932) (lf 140752454975524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 1153035866567475262) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 61027123585063) (lf 113261241024556) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 950367285460631602) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298240007368015970476)) (node (node (lf 25840603766799) (lf 1335392) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544503480342) (lf 116562057658446) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 15570108428) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159701)) (node (node (lf 954862087250813074) (lf 139651063988344) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823216672799) (lf 918834384642424872) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 127554355527716) (lf 6510321741) (lf 6510321741)) (lf 141304224653501)) (node (node (lf 29140078370853) (lf 10201333784) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 918844281589432392) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 114361960628286) (lf 16040911015) (lf 16040911015)) (lf 3359023))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 11677925422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 140753864745076) (lf 53331750412365) (lf 53331750412365)) (lf 132507192058031)) (node (node (lf 113810124955783) (lf 107212987695134) (lf 113810124955783) (lf 113810124955783)) (node (lf 105565331554456) (lf 138554572243056) (lf 105565331554456) (lf 105565331554456)) (node (lf 1777815) (lf 140753863868428) (lf 1777815) (lf 1777815)) (lf 1135041812513849524)) (node (node (lf 6715326495144419672198) (lf 131951059927056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325151) (lf 7527082324569524437036) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 8707908128071660404772) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358953199)) (node (node (lf 127005875364007) (lf 7379562404179991855128) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 122604673400840) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033582820) (lf 130857453863016) (lf 131957033582820) (lf 131957033582820)) (lf 3440961))) (node (node (node (lf 40134925950981) (lf 107212048367632) (lf 40134925950981) (lf 40134925950981)) (node (lf 33538661834773) (lf 112162400469046) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750363153) (lf 17180983304) (lf 53331750363153) (lf 53331750363153)) (lf 1974385)) (node (node (lf 1140957193) (lf 1144021519413788718) (lf 1140957193) (lf 1140957193)) (node (lf 855787295240175770) (lf 7084333437505344225310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8120967257) (lf 97866467393556) (lf 8120967257) (lf 8120967257)) (lf 1693419988264583256)) (node (node (lf 1269899) (lf 9371756716550672252944) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 8855337974269622157364) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1153035864956862502) (lf 1990819) (lf 1990819)) (lf 141304291786944)) (node (node (lf 10994736873683535806474) (lf 98966650126366) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772278987) (lf 1004407180038225934) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 9003074055346641010738) (lf 15772246187) (lf 15772246187)) (lf 3457359))) (node (node (node (lf 900799099506311300) (lf 13087719478) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12685058213) (lf 139650862661696) (lf 12685058213) (lf 12685058213)) (node (lf 1080978823360118928) (lf 9932275724) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507057856721)) (node (node (lf 7748434236364146507923) (lf 1144024269602144328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 8855355976573503766558) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 9002947938064399990804) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 4362330129) (lf 9298086833846011674640) (lf 4362330129) (lf 4362330129)) (node (lf 8412670170696942895236) (lf 7822320312737077985344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 104465550524466) (lf 15638241445) (lf 15638241445)) (lf 3293461)) (node (node (lf 59926403915789) (lf 12885426216) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 14161428530) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 1153051260133146692) (lf 139104127639757) (lf 139104127639757)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p32294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d1a77bc6b71ded1296243852b09493d760af83dd0a313d6e03c8f5988f203ba7a3c33d1e8d3a5e29d8e969eaf054c09982bc9eab01e40784f5387963d4626681529e9f1b8c3138f459e8a20ba3edc8450fb53b0637a83031d813d2e29a86c91e953af60cc8ebc9e9b0c7479b4f4b8c5219b439d8eb910293d1e29d8f469e9311cc2054ecd890e3b323b7c4870edd11262d984e300c20e1422483ac9e8f1d3c32187489e8b19b440dc81d10353d0e296860b0e4d3d061b784a09e7f0ddc021480b890e14ac35b880a8cb71b5432d8ed48f230cfc29d87909e7b314c6a681cd1a313cee29e87909c3b14f470e4ef7890e14ac77b4f398a5a1cb279bc1b9053d3cd642587a1903a1e82799c60b0a5a1cba791c4871ded20ee36f87bd9e4620ea3c3ceab0f79196e37d833902b63cbc172865b0f0d3cc678d86de8223046408880229e5f14f409d815b02ed3cb6295872e9e570f6428c4f298a2a103a793c10f00453c9632187609e4720f44144f058daa14ec3a88f049e43140c28282e29e3f121435084969d5314f47544e9786723a5a78ec28105893c6e3f088289e3301cc03680229e2f1aa436f4f158d923a9a789c48506c2124a788c6e91d613c3e72f829a8f4f21143d346498c921f1272fce5f0f4d3c3675c88269e170e143f5c8450fd612d23e2c6cf0da6158a252c4e909491f0e3e287c29e13212c3efc81d0fbd3c1e305847708193c1637787469e071adc295872a9e031a8c36f4eff86523bf617f83549df704bc7724ef98a7a0cfc70e4ef7822e129277ac4e31de716b43714ef189ba117429f4eef816a38ca776c48b0a313bae23884369dd312bc1d64edd85fe3b72773c57f035d3b9629e8ee4898f131c2678ee5864e3872771c5170e553b861358d309dbf0a6c3d4c82d0f511e0e41687829dbb1bd43954edb908a3b6a74fce9f10853b6e3dd834c9db31be437b85629daf122c37b869a9dab14ec37d833f0e993b4e05a84329da3121c29484a49d9f121c2524ecd86d21282765c5790c353b2624384a08ffb1ffc3fe408587221342041c08300120212763c6250cd93b16324864d0ac53b0e12582de9d83092c1714ebf8c6a18ec2b1432b8a7a0cac09d81709d470564053816e8f5f1f143d747e79d461f9a75ec5d503d53aee3fa8eb9908a210a75bc52d0c161cb275ac5350d9a0c4c39b4eb382b614f470e82e3026a04ec12c4eb18a6a1b3418f87369d5f06fc1584ead8d9a0c4c7534eab907a20ea754c33702763872753c5350dd23a7439b8ea590763a8e41e88469d431ff43ff88309d3f21143dd4e9d8dd21c223c8c12f1c39068601a81a08edf14a41b484a280cf019c3c888350edd3a6e2d185a109a13a662ed86549d2f1bec74ac6d50e8d3a4e73e86950042158a732c1970b463992741c197057a0abc26885a31d053a463c287889d1f161c24f86c49d1b15ec2df4e8b8e4a16043104e898b0e1af2743c05109a13a162c986549d0701640e34e8186ae0fb41b34e7f88221e2273ec19b04ee1a5412c4e7b8af218742a785be9cf30e3c1e84e778e4a0c2a73ac9df132205f45284e738b2a158a2c6c6610b1939c61c880229cdf022404c436586ae12441b24e6d8cbe16fa735c4e709a139a62bc85be9ccf00fc24f81209ccb01640e44e39807e38e2731c5cf0c3539860af815d0045397e42288268ec7155c32a40078ec6001a72ec15d05c5396e2c2861a8bbb177428c4823832a09fc0da480b89ce12923d1c40507fa14623c2c8350f451db63b687849003144c206410b8d5a042c398c767104516362e4858d0be6150c405883510011ca639485030e6139662cc85be87030d641c04e5780b21342410c35706ce1ab43e688131041395602981c69ca716240ca8287035d203e2a18793106e200a3b4c769101d188e41a879083bf02241f6862303bd39460ca80410b1606ca727c5930b7d201e2a18769100d39362e885d30a31392e34a86bc901b1c6c35e47b1811207d417a81d908221ec23cdc3590082162c1be477f86b201042c5837e8ecf1d9c3bf4411906a1e6a205c4110a02102a2fbc5f7013220343bbc7f30eed1f2e41287ca900b0654020858b03611e2e412878a834b15c401881a48ecb1d9440285428f0f022c2ed81ea8c4717d43cd88351015187e30f85470c45033642287868197032c00980cc9c931a5413d86c09c8b39147074e47808a163c0dd4e459c2219847094e4381221462720c5630c7a1872587c08d0a312bf62cf85cf0cb92b3e415882d0f7d17162e28acf15fa16bc57d4ad9905e1f4e40e87d28b8b171456c85ad15ad17162d885b3161d170e2e285450b8538fe29c8e2c845f08bc5eac5db0cad2f4e5e98bd509a138f62ee81ea9c771bfc37e85629c47388c0bb83d382b2008a1e6c3d309760f3271cc359093e161c1c045d98bb2175c28c4e378d221d5435e4e358fee1f8641e87e687e30f5c1f8476b8ed61f82719c539071a0f6423384329c6307841214e2f8dea078418282e49c5b0e3421b4e2b8df61d22714c6f50e5d389e1ec84068cb714ec36a86fb0e9a08cc17246598cb6153c32c4e258dae158a3f1c5df0a310b863e488370fc50b7e170851705bd388e09a815702ed388611c81ca8c2317fc30885629c3f180430985629c3b056c0b84e1b89ca1b7a70cc55b0a8e00f40da4e1781f2096270ac18d0341) (ReplayFast.packedGroup 6 0x18a439d50698116008a833c5790e5141960618438a0c7022c71e4e5b8baa396a830c6950d81417e1ae8518a0bb0ca43218e2aa0b719042185059899e05da82bc08b03d541560ad8ec0a0a71b2436f50518b9e158a827c6fb05c5413611c8656a0971ba436487050db6198439a47cf8f9e1e3a325cdb1092233b2323c64b0c8e158a824cecf1d921c9c08a90478b060df2822c159017605ba821c39909a11b863708492a0831fc441844b582563c4436684b5109140fe2a886bca07b0f74207503b8d261af281cc6fb0e9940de26583d0a06b11bc819c38d086140c62d786e4a05f13e41fa502d84662f527ccc6051f3140ae25e84cf02a540a630584770d19409e28a840ca04b0e147754fcb8a3a135422883611f95408e0588022817b05dc05cc0b9017a008a124c053049140862d98f6aa03f3ff4397501d8dea0c0c3974e2788d2389a80dc5e30e4d406612a869aa02f1b347e150158b160e02809c7df0ff5404621f8eeaa01f0e3423f500d87960d7c24a500b8b9e1872804c35f0d3a3b22803c34302e140163058473080e144c39750038fbe212c39d50019e62125a7ffc4cf02e13ff6289840e9ff71b541a1874c9ff31ba47f6c6c91fd93fde19f8ff58df61d1a042c05101093fce7be85189fe313840828fb69fdf18a439c4fed8c4e1cd27f5c03b08153fa627c87349fcf079c1724fe587be18dc2184fcf8d921ba425a87f1109220fc4188fce9fc71ba47f0c6c90e693f7e16e85189fbb3ac47868e1a8fdb12141e883cd07060d7c3f687e10925093600d811a826f04dc1264f939f26124a7edc6c90e6d10b62ec842d07c53f661c684329faf0f742044fd5870a10727e9c5810c353f461ed8518905b04f44164fcf8e6a1b6c38286250b4e3f362f186869c6b38d42494fb78a3a1aa47db4fcb892a1f847e4c7f70a611dae3b5881e9f8f04d40114fc58d923f0e37487369f83056c0b7424d849a03fa7dfc58706f93ef678d84929f770f6421846c5870a108235fc6c50a921afa7dcc51d0d423ede2988e35092d3ed609a80fe9f67176432b4fb18daa1d1a7c4cf890db53e6e020858b03693e2625783a89ed316b43724f4d8dde1d1277fcf9b0e893bae1eb841a9d271f6c20d4e8189f21c2a723c03f06f939061ec84329c4718a418e873a9c430fec28c482b90561a2a027c049009e10ca422c0370076128a41ec13d106f013c2684835807a129a416c1370045128624384a09057173c72041df8ade077a410c57310411ec60c887b0904b14f4711481d89d63e22409c4d71ed120263668f4c9007066c74947ff8a723baa3f9c7511dfd06862bb81a08a7f15bc740436383a2391a0d2c18d034909260cb8e208327064c12441bb831e06ea0eec19103b907660c881d883b706440ed435786ae0d8a1b3c35706cd1076299841c892f121424b4493890a124a298c5310a7d1cde29a873682d314dc0b447398a6a1ce239ac5350e69108e2998422884314cc210441b8a66106a20fc533083d068e0c681a28fe31ffc3f847d58ffe1f523bdc8250ef51dc641287708a8720dc2a147c9906e1f223ecc81d0fb11e6640e8798896b20b425a47ef905a20aa3ebc83d0fad1e7e422879e8f731ee440447cf8f721f3a3b9c7f30ee51df6409877c800f20d400345439006150a25ac7ef09691fc63f884b48fdb1fb425a4ef18a623bc2406c57b10193ebe13b869501f60a9412c4ecd89ce14a47664fad825e05c239dc5350e75386e3658e1a9e8314ac7a04f7589d63dd276dc46d1db539560cb8e549c931624724422f8b3e08ba71ec1991c7938ae29d8e2a836b06540da41b3832a06ca1bdc35906f50dfe1ac837e8d37122c34d40ff891a03fa0d7c195035d06c60ca81b0835b06540d641c9832e07220e5c1970395071e0cb81c6838b065c0e241c3832e070a254c4870951128e24384a2894f121c25343e386ba0f8a1bec35906f910ce29c843287330d6c1cc41eb833207aa21ac539086910c629c8430886f14e421b44398a7210e23a6c53b0e991d1629d87448e9314ec3a442598336096270bc19b1c2d05d629e817482df14f40b741718a7a05c23a3c53b0e8d1d2e29d874a9e5f0cdc7974f05865a3c1276bc6cf1dad3eae09681529ed311547b441778a7a05da7d4c38f09a13e9e22b85e91c093e961c6846f07a13e8e0598fa182b60cec0b9c53d02e53e7e78686de9f3b15442df4f858a421ba43648f849e83121c3598f409f371acc3578ebe9f3317e43e24f978b2a17027cac539071a1342751c53d1d453e4e1af83ca9f23124460b4f8f86be178c20546e19e361b827c6c0a7015a008a7c5c3cd079615ec2cb85be9f1311e403c8153099a0f427c2c4df1f093e1e36586de9f0b20ec3844f83888a3d82567cacf06993e0622e866c9dcf06547734f7f89c616cc3714f7d8de61bc42b14f7b8a0a145c39747d1905a1f427bcc6050bf2158a7bbc4791ea93dd6097807902a53b6e3228e2c90873b6c4214f738dc6209c7b8c8450a6a210c39b4f6f9d421b8a7b6c12f0a7a02cc077816f00da01cc0ab83d29da714f41c6846f1da53dae36586e29ed316cc0308361075d3bde2748ef69d2b14f41a18e949c5b14f47164f6787b21032716c0c31c59125624284949ecb0f5c1fa44a189423b341b7861c9ec716bc6e14f61870a0eb27afc66f105620b440c4f478dea)) (q (ReplayFast.packedGroup 6 0x2fe45e181cd17dd08768e5850b0a120b948e591d1235e1ee45fc821d180d47468e58c07191f14f464751cf931e05f44ee51cb8e0214ec8e591cd8eb630728e5c3511839467602681c6987301340e14c2f809a16640e34afd987230ba3cbcafd041a1e5c3dc91c895fb14e429d919d15fa47265f78c0f039e2fe28e3d1c715b60c6c59351c786420c745655195a32a46d28e2c39b08f5470e0f0820aa35f30548d78c06a38314f44f151bf93da062c49351bd82fe060c49e51bb93d218bc4ee51b98a16142417151b7838e00642b151b593fe14f48d9c9d92363060c504518f845a463a8d7c2170446087c5ee918f17f146b62cf81c6a35714ec3af51a98a7214f48d3c049019d469611a80cea347127c85151a186921d7a8cfc53b0ead46762c985390a76173c3388652a337180c2b15195857246523dcc5390a76176c2cf865c8f2f14e429d85db0b2619722dbc5b70f721e5a8cad19b232a28228cdc53d13b14666504919793b246560be898aa32709cc17351918b3e39528c7c5390a7a022c02980ce8967276c14cc98d02fa288a14bc29909660a5a8c6c08b045a07aa826c5cf0b3e19d4214904ca31700b470a5189846607aa862c32f2189461e3178738a30b0e14222841ca307112c20f51818d2a09625d2cba5174211145d54b9d88ae2e725cfc441088e2e7a5cec44b08ba2e725d2c43f08a22e928bfc5cf0c3145f6218843901ce120a31ec63d072610c28bdc52907b211a43038373080d3fce2968ff2a2f30f042be803b06fd0ede26683b702a545de26e84450a6145d61108d4ea2e713742c6c5210a61159e2b3858ca2e3014c895516f909621343ef87fd083612ac298516d89d201cc08a8152a2d7325c68b81ff1b2945a601d857d07820df28b3c5d50b0a081430e5165914e16b44455163956e45244f851178d92445a467c5af10cf06e46a8485790ae233c0c38866a2c3206c3fd515f8a5614b41c0514b951216bc50043f188a20fc258dca0b0b5a280258ccb1b0b5a2c62625d14b03a6073c625514ba296311a8aec1fb039e322a6bbcd2703f6329a699cd2503f63292689c589050e1b02688cd93193e07ec68f4cb1806e0202647c16713b9321e6588d11191e07cc6434d1183f23442658ccb11a6607c46bb4c93992607d40fd8d129927324c0f78c88a2b7161439451598016006c08e51578012005408e515589be115c8455153839e345a8a8c6711cd1453e2c481aea29b419c2df4d1183fe3442684c2651a11422684486e2a2970744685514982fa268a8a3c01b0241451664a81f11a29427e2c281ae8493167c12445958b2a1b624dec733137a427a8a1c52b0c0a1acc39351418a3e14c289fc3331f1944f628f84570a6144ee28f84510a6102ee05f80bb004544e634e8ecca26f1a342148684a26b3b345255133807a12a283cc50520f2129a898c5a721f944be01e8041094544b62a38656a257072c369859f0e9913d627a841aa0c7418c17151298d2a449e2c086bca2433b248908ecea24b1af42c384a2a2473b3c76480f9224300fc08d511f8a061414172511d83c2083288dc4790f35446637491178dbe3c3439a51159d36072a889c437086a133428a81768edf139c3b751118ba60f8a887c54f0b7944363a9833306a93e368748f8d07a743a40ba817302720f4a885c7c50e95442605480af0045441e76c86498e8e19243a451058e0a025481751038f721e3a7e4c2ff21850fc61b0851d07e21f5c7e45101864e056c17150ff82b605ca87ec4bf099a0f3a87dc475079943e620385131e8543de1ca80b1086543d63a88efca1e705f44ef50f194ce112c53050ef8302248a876c5570d8142463649090a1d71d5475b50e982ae04d40b850e78d9a0a6a872c47901e1438e19483549f6b055c7da50e1864e05ca86fc1351dc9437636f87bd0e19436e0f08210a1b314b430b872ca1af055c28c50d5885211fa869c43f21a30f5c20f50cf8c1a1cb2866c1e105bd432e37a82e2a193057412c4fc782723f1a863c2fd06a943160598172a1870c9c1aa50c18252049c4f050bf8d961b2453650bd865e02cc0ba5041a0821b8a785c5331e1542ee3068728a173030c0b950b78aae187285ac6cb20f51e2e3c58774a16717c43854b798d961b245bc4b638d461a845b150b18c1a0852857d0af216235940fd8c8ca16307bc0f88c96a15f345c64281f51a1d42b62a886c0a157366465281f51ae542a601e90a78b1206d2852c5ad1e95273e26f89cea14700fc1c050a1816e03ba84fc6cd1375427639d8f0d0dc5426e39d90999d7614c24e7c4d909ca273a1dac3c3076a134284bc5970b2a134284ac51d092d27464e884e11769420678d8496a0cf15ec8334ee183de35d26f9cdf321023b846e9508184c2099469b4df39a8a42046f950938d9a3dc67b88530a1231474800508f8d52148c8004c3998721c0c61f508d8d463e7e3748f9f0e6d422e36f90899d4214c24dec6c90d9626f2843c6c90d962dda842c00b03d537c617985f11be1420e5fb8c2f04ba3092840c25d1bc141fe192907d83c20b92427c1e50ac51ebe3d7884ea0f713643508525200141e625f81709dbf1b3476f8848a0ef1ad439445f58ed217d283ac6430e9541ce3058e26a0e3190c3a44f719ee21fd2091c52d0c16101a08fc123001a047a837d013084141b635086dea0d7) (ReplayFast.packedGroup 6 0x13a40878faaa48b10f42288aa0a487227c0c188689f7b13647de51bfa37a46fa920d2411b8619fc6e452418d061a046de523f872a11ea91ec0af037a482291dc24f2465423e3218f930e9e423a91cc4b7098a054a91bcca5092231fa91acdaf03f235a2919c12d01fd48c6098805aa45f13ac03c8f56a45b427c0d785890e4d33866c78d99092233827a8c4bb1ea148261c8805aa3f701e490491faa43f0f441e5857d0701423e34586890af23e5a386c33d0e1a3c9481c4f938dde190c3a787449e2f136478b497988b6115c22089789e9f226444d80229d2721fc43e802282c7189c0b1866d09563a4c40a41638d923d3a035c6c90fb6058c90f406989b21aa484786df020220a40a987e1099a3e4a000c069000201aa36ec6dd095a1b92915c64520653a9e36485270d460bbc75352298d92489e31392258e763c2486851318a46136489850318d5213642d78f45206144c62d683611f7b3ef437248c789b21a8424986e506be44c2462c8c5118e008a911c13100e2054a798c4e30a460d843548f30a4430cec70e4fd98d920c64753480f8d42136436483191f3d10762378fd882c7058c20e46cf8daa1b3c12c45ab8a4e0d84906438b816e194421b438987ae189c39d884910961fbc3d487df1036106c336866b096212ac1c4838b0b5e16ac2f2829b053e1b7c347880f0375487e29a8eb90fd613dc7ed521d830a062449e51b7832e46da88cc6c92231424626f9090a43713948184ef389ba3bca802c52d20093ede26f8fb69ed313747b44ba5973a2e925cfc44b173d388e3668e22a43304d40b743b789760eda4e8c9cf13a141fe17e907ea42f13947b551e38a3a478a8eec58723b945463748eb4a0ab164c8a850078276401a0d0c33720a906360c681a08a7f00bc29f52158d2e155c2a886570d321d32854c28f21513d062738f40a427094476b52119de211743fd881b0cdd483e36986cf1db23afc3a44e6b890e39aa906c6a11e633cc4249442d888a0e1420d408d8a320234216483b8d9220ec74e520b82b614f437a852d0a31481e21c847aa4070d641ad85530a96139c90148e58b5e382a470d20711c21a8447252098aa6152c2e092010b7d481e35486a3121d48164238eab0e09480e2df83c899670d842f88cb2a3df11d48f7491b86b215742a584e909463b2408b86bc91bf195421c48dd91be246c31788dc91bf18ac31388dea3ff228c8fc91f723fe01e490187550ea2229c455888b116e1b2422e84df1dea209c4188eb90ffa14c42798eb1056e21fa901d1f723f247fc437854b0aa601e42e080110aba12241ad8019057206cc17f8355056e05440a581c92392134419486d8a2ab147c8aa51ffa3f247dc00885530a96006443791ff057206cc90085c118960adc0e4520188f247ba8ffc86f23ee00442a9854b003216fc15b81c9057247f60d98c4aa3f70d641ad84eb079d47e6451818110a547de451817d10c947d60ce8c8703fa324a16bc2d70a3147ce37a872ca3e314ec244835b23d31b548f4490188d2048a47dc901087e114447d49019202111447c412386b20d7409151ef86b20d6c03c84eb079547b623891eb86ba0d6c82d4c4b9896316468f81cd1aa147a609984d0a3cf041444d51e5864a0d521f0c0ab07c210ca2e8d17f0c3217443a251e389aa14c28eec49f06fd1c3619e8ff48baf164c2eb85628e0f1c1c279870c9f73137c7dc51898116176c8c44ebb8a623aec39c50ef89ca1b2c0948f6b104e1e9c14e4c1380560ae48e981a50a7a12ca0c9cc0517de07f4609402b834a00ac50c819323a5323e22a8b80980f18fc31c856295fb10043cd4193834a00ac50c853b050e301c0d88585032629f43ad8afc980f0a140158039099212e40a98c06983324fc3138938981f05f44e14c018012002c0674be382fa43ba1b1c19b03320b9a0c7c18f06c51e9626484b902a51d9e2a781ea8327301428484fd18261cbc0fe8c8e8057478c12d853d23ba2f3c8e88273050a0a1c5f18c01183200ac079868f03261e943b38c0f020d478e0d291e18a7a276c8efc183144547761a4853b04fe2f3c5f781ff1826307438f875aa3b716640e251d98d1e064a8ebd1c923ab27dc8e9cbcf23a32fbc0fd8c0487e3138c1f851cd8afe472e01c81b080cb1dcc03251c18a9e18728d4c17b13b5467e0c08a76845708ac1aa91958b3230528c9c23d0b3e194a60ac67d1cd1303e0c4817b13d9301e8e08bdd94ee2f0e0be89948f632fbc5e181d3181d06962858509060206940f091928f2f09cc105478f8b3207223b4c5990be701340e441a5860206922b8c17d134108764d289f302fa2ae20d2c7b1043a46540f6825b0a1214ec27e8c1d0ebe1d6c32f860d0e5e304c14382890f2e2fbc5f18c150ae206942e4878f0ed217ca3d8cbdd232a142c2848c150f2e09cc3d88c1c97f3167c0e24bdda32a142c2848c0717ba472c5fc8c1d06a20b8c172827301162fbc8d481cd1785323e1438bee980f30741a88c070446323a10ecc05043a1c048cf8c1ca35f014c0e15193a326082a3d8c35105c508768ca821d235e472c5ee8bf90f6247345e181cd17de0a1c60e8c190cfa1c0c60951cd843a2f748d4808b042219f460e47b197f20d2412d8c0f03a22f0c8d48c1d179e022c1a88bfd180e08643d851cb97ba014c15981c2a35f1c0429d91cc8f73))) (q (q (ReplayFast.packedGroup 6 0x8a792c6d506823c929a0c3d908d610327dec35f1f794cfe19e9336a0db1364836533d8bd61c1a99dca85087a2a7a99cc05301894cde18090cc8c670d843199332a66b0dc4422912f00854cce21e9024972b3b1497f406980d22e52957c525255d01a6034931c959f16cc36e4069a66201a43518183159e4c0499988490fde1b742d391bd09c613645558a95150e43ee1b4807921f52b3e0c18acf15754cce18c908c959f2e540c18acf15714c3e223866c959f2b3c8de4f8f89821462567d335266611dc567930f05de1a8c0c18aab14ca136429286cb241a3e3c86e5333830601a454a4acfa37a01a40c1817b152a4cd423b930f0d4629944cf8311159e3e1c36e84e30b4e4cca567c2ef159d4cd698782ef0d46060c5328ab506222b3c98491b0a643138c2d68385090a4102987c6a303064c8435f8733261d4c863519320a6672a1c1b4807907994c860c1873326414cc60bd8183133d4cbe1ec9288a65b398428c532b8d7e144c281903b06e6160420353298a42422e26f908aa62b3a5c98a8760a64b1aa436e476b8cda1dac21052b58daa4ad27ecc1e705d13a2621384d09bab128c7448ece80d301a45cac18314a11e1e2f88095172a3752034d31d0a4e1a8c1778fd900d2060c55d406983064c7417785270d463f64034816102f646fc4cf932114ca0c443c38ab5264a3ddc543532788f2190471f838d015602c41e5837100454c9618882ef0d46138c991cacf1f0d1e1e17786a30bd21e1a990c17b133e13a40b091bf0a76121c1a483390daa3a5c09990390e1a1d848b691b1261e28ec33b928b062a34646d08e83039e353298fc1e1041d4c760c18ab8a63716b427187ef0dca12bc77a406983062aac034931b0d422a1c93c91b0a6372a3452b86a924f2283a034c06902f6267a407c35f079901a655586bf157229440b0880f05de1a8429184d909d646fc53280790d9601a486e84790bd22ad2407c80f0d424c3e1a48abb0df60ce436a8f25261e28ea98cc0f905d14c5e3399038902319049894633a5da4c5a2f3c361262d17962f285e7102218ca98bc4d90a46124a5dbc13125752d9e6538c5f01a6331a5b1cbb716c62d9a7d4c6d71f514c563ad867b26271b5419c9038a623160c1bd4f8989c63e22987c3151b4d487e36590dca1670e34237921e9bab149c17890b299fb375467e82631a712ede12d8b630d522eda35ac6b50d62158a986cf35044d1b8626c86e08fb31f641f7530b989627da7c4c4930fd21f843e988291f114c262d786dca60f1bec721930585ca4c0e2ef83e2a6030c647e252ef8b5a485a738c35b1ce13df67be92eea013160c2bc83c88dcb1fbc3e886e520120ea297fc6d506821d3297ec5790b792dde18c831116ed019e0c7804500cd499e369874c9f271bbc3a792671f253c963a38f250e994bee36a870ca5f31acc309872ea5ef1d3c74b52f588de38fa979c5ad08a619b2978c441014a493a977c72d0e561abc70f52ed8fbe1fa2944c64125114bae2af86bca5d303c421480e8a07f151481f52e78a96157435e52e59d360722971c54b0aa616fa952c54525494b862a9855d0db2493296fd0970b79237e2a9835b0ab20d7446f52dd879e19fc1e552db8a9a15542df52d9816e11ea96bc4d920014b5602480c497d72fdc5f58263184940560209014a5a719d43a252d1850a4b3e01e81b2a59b17b433743c5878a170a850c46f21414b2e01e9292a5931b5c3688e1ea58f114c7af52c5a12e39a2961c6910d7a151436c52c18386071402b8e9a876b16541da52bf8bda02546505229864248a295ec75706a94aee1c88e6aa16f152485b43f7832a066410543f387e613c41fb52b99d723f6a941c75125054ade32f85af16314ad60de82b0a56703e413a8258a56303e417152af89b23c7a956c4250a314aae2c281b2a4b714642ec925aa553175430c52a78af640fc2df52a58a9e1862951c7031c194a862a385570d794a7e94b9126a40b012403d4fb18dd24812196c32d1f614a7636586c9164d4a6e36a874aa40b48147e252998972146294bc5490aae18628b7c3d7087e18bc8b7873aa52b10fc8a052938b0a06d282ec75320b94a4621d80f0a04702ac811528f816e03b2946c1e305c94a2e2c481b2a11b1b24846528988e210d2943c5810d754a161ca8438a5071bbc39652818c8a02dc21a527f8a720e34735527d8ea60d5293dc1e1047d49e62d9852306c23ef293bc3291c5549d63129118a4e7137c28f86a91c6949c63a98e968c6320443184f038eaa3c0a937c1a7042949b62fe8562a4d71a8471a526986523fd2933cf990e5948ae236922aa01f0f3c80783cca4cb1ba47b852638b06428a930c38d07c138d622883611c6a14c292fc2df054608fa92ec43508720e34241525b8ca20f8a721c53b0df6390c17251059d561f5c29385f12209496681d86bd04aa0b8a876c54721d925c62288970892f1aa424b5257866243d292ac72f0943139c2505253908a054a898c6a922611c2617786a30e111e1e1a687870e0d4946315924f0ed619aa927c62b21a140be004800b01893d7e7af86e2972b13cc81745e78bce17942a14b6f8db61ef43824b5d8d961b245b74b5996ba1a8c3508b5896bb2d743548b94a49b0d6c24484d0a49717b4335514ba48a10fc5414b1ba29616cc58d524990d6491e0c188a29f57) (ReplayFast.packedGroup 6 0x4bdc19c86d50bb228245288ab520722aac312929120614ad60f0823c9cd713ac08a93348bb304cc19c86d5251240e427591f125ee14ec37a84871e8214ac73592bb22da3e541c78e610bb23ee412a8562885704cc36a8339251240e429d86f5090e14ac27491f109a239842ce839908561462944c19b032e0ac291ec183150d45ee8b0866ca1031abc80c507b94a20bb4511413d827a4ad2825c09d1c653da62d7866c9e5b0e341c54f1f827a48f278dc19b03320b7a701c6af1729231e23a80f0901f1adc79647eb9e860a0c75b46e18e9e1bbc7a145e5816e19143ff436b8b5e420436e41658fa61fea034c06914fa4c9c46386a10a4a01a4963816514f20dac5378ef107c31fe43f78f6886d71a8403c836b20f6296a1b5c4eb09b21a84292813302a627fc08093091e363c7a0b2c3e1264e4b1c463848f00d20dac53786e10d7e291c2f28a5b0f5611dc26c86a10a4a14dc3f586b90db6209c4188eb90ffa45dc0b28a731f8a204453f47eb8d8e1b2453f86fb06723a5c3a686410cee29cc2228e028dc31a842928537056a296c09586cb0f561ae626c84850db61b8441388310fd61ff41ce853086d70f8423b9327258e01a44438883118e13643508525091e01e4275904b14b604cc15a81530d7e040435c8f1f21221b1c3f08a7f10521b742d383cd0df640641b5880ea0971a8483d48c780d24c9c53a83e12096231c03492c714f2137c290917b0ff21fbc9448a5b0d963bcc537504b88ea412a944c2b5148e27fc3519308a2f714c4778843b209629ba463c3e108ee412c8bd85291236121c03492c71106296c26f85210d9629bc9758a470d463e1c8458827088a3ae453988c70a720f6432086fb0a324a247dd815f02ba0154266916d00454bae52d86cb0a42137c9a289ff104e20c43d38eb90ffa3cdc4639177146229cc05b932ea0971dbc08a8117209543ee3078214a0973b3487d904b0af64baa8bdc13322da0ad41f084770a52246c2438069258e220c52389ff0a421a8c8258a6f159e20c43fe917714e614e41ec917b0c7a38ec28c926ba1ee3982825c4e90a521dbc1b48079021e0f2c73883dd07113ef67a88fbd07953ee636a833920720ac411782e89ea729e42d789fe918f296c7888a7e87c34b1c0348a71263a0f847a9904b00d2148426f8a7524d629e403c84eb08ae14c47dc87f70ff204043f087ef118e054a7a9c3e100d24c9c7a98a7114ea49ac52d86a100f241ee36586b89ea74c9c1f0806914e201a4099852109be29d4935807909d6054c080907b1e3e4bb47a9526b8a42137c53a926b14dd4c9e98e904b80d226521f0c3e1258d3d6e1218bc380a607221f0d35300d2137c2908bc314e2291c35183e10ec229e422b85310fea1fdc3fc8eb91d561fbc8258f8714fe3a5c52d43e18d4613a444388830a42137c1f08a5b0d963e1c845882708a210fc75c8a6f14e63c4403c932714fd0f8644388830a42137c099916d26ae20c43fe85310876114421f8a6f14e63d6c03c838d07c202c49accfab00454d5e4ff86a3159e4d567bb8a6ea6a74d4c98e8069258e26545388a7909be148415a8f6f88ae27fc52d85310b5e1b2c7b74f3782560c6c79b5353a63a01a4963899514e2220c44384df0a4213a415a934514b6209c4188eb90ffa3c442988a7f08a210fc5378a7300f24c9e7d59326a6a3160c2c08ec8a6971a8c7c34f539ea612bc3638339207218943209349a02229ca9a2c2b5022e27fc52d8f6b2042169c40e8a6ea67b0294315876a96df1ba43648b6ea63b05f4963530189ca1b2c82052f38ede0a2476652c780d229da720c46b1c81492605b84329ea71b2453f480f8daa0ce44074bc380d22f0a743c5ad0b662cba407cebf20711eae2d989fe8ef3153c30d46b989d6148426f907b241a422c080835f08763d4a2f2c4850d46148426f85370bc91a7e42487ef0db51796365812b1f0e422c9068827073a1faa2d5c2f326790e2623a8369081105ee02a8e86810f203c24a40478b5e49e4023838525e61a7c2f24069a63a001e8de80072602211c3f0817b030601a44cf8087022e4d22043d30110921ea43f788470fc20c6450482b514ca04ac4049021150e13ac03c8153010e2a543b78aab0a4a231a043c8a1113a1b247aa843b08f211bc55a83891541011e27192c6800f4cc49a5817b030601a412d83490a6e05848df92492486299444e88a115761b2c188812b0b562aac24284d90a4a1a8483d920d1f0e040401988270f4e1fac504829f0536011c0dc80f31476041c91d870d0ef240ac00380871e3116ae0c185ab152a04ac18886cb02c2490c9248069069213a408b876f14123b4454386b92042209c3d3829f03724d1451d45ab82560c443658161237e060c1a487ab1556136435085ab20f63e1c5438101104e01e43d38a0920560a7c38681b914751eae09583110d9605848df818300d20d2408b8a0926a20d341788a230df64d4c3d587a71036209c8108a8700f240ac7bb8761156a1d142f485af0c4a19a29a9c29f053606e4123933f14754d460c1806902c246fc504811702560c4436583490f761efc3d387ef053e40840dc8a87147601e4815870ca69f11e41e5502189c640829a6c47701e14d2e99882b500d148ee0ae923aa69304049578aaaa68f11dc20553458e1a0cf43e28277050607a416f53438a96)) (q (ReplayFast.packedGroup 6 0x189c1888a7e87c31aa41f091e28fdb4d3403546e5826613a41b984d10da238922a1c29f09c638c4035804700d214dc77b92790a862dac5c88b2d02561b2c24285b31ed641044138383070a1e9c5c58f3708d60f649248b4e8a87150c93c80691c623bdc14f804714ea29e428e8ef10ff21fbc4654543808e38c40348ef700d629d428e927914b604ac2a18b5d0c160a7c296853713fe16cc35c869d203918c62d6921086231bbc97f429f8dca0c440358b5708ea38c403c829f008e18c2372c04714ee38c45ab807909d604cc0a981010622433414f8047148e29e453a836b13fd0c467188b5700f213ac15a806900d611d4866829f008e14dc8598a7914b629dc28e812b0622040436584d9090a29e44ff8f532476410441483830fc24032188c4d9110629dc03c84eb056a296c907847523de488c7a889ff079648ec1b6883100461ff418891e3089629ca353c44b16f918c62758537148e296c53a8a770d5204ac36584d90a3a40043f681010b4e3ef22a1c6ef0e9e1faa14fce3100d613a414f8b5700f211d476683691f150a7e71880691dee0af40238e3100d601a429684770c1604cc8b684e916ae01e41b48fab0796101c1ee88831ce108861c984d080d7011c53b804714e23bfc0358b29008e49cc53a406b808e29c43728e3109d201a42958b29008e114428f8eff20922d7426f85310ff21fbc3fa8eb90f4e033453f8a5b110a220418f8eb102563e1c39d829f09f613e437686eb26361a9c2c8816900d6150c1108630a093137c28f8b2908a214c4718804700d21b943fc86ef0fde13a4295839b09be296c3658f871de61a7453c874f20913bfe0239143148d232e95c8a5a8dcb011c538851f008e38c459480690dca29fc364845109be14c43fc87ef0f561b8a372c52b09d204cc243853b0daa47c42688383119629c426f84510a3e14c437287f891971bbc274852b073616b42d988cb165e1d3c77f90488dcb13a43724b29808e2ca453b50038c4e400c7754f1fa12e16fa594cb291e3e2d5a7b9c03f07953dbe53a8a7f148e1aa48484f1f808e29c402391b10a3e137c53f8f5314f21b2422b908896ff147c8b74b57808e29ba594c04714ee011c7188b2900f229ba594cb2916ad0dae26f851d0d520daa5abc04714e12ca659490e5008e147c26f8f6f14f12ca68a190e50a3e011c78f8b292286011c53c84571c6213ac7ab8101008e2d5c7db8a4696af011c53a4b2989be2d5c5948b8316fe3dcc35485311d424c2278fce31026613a429d86d5090e13441c190e500d21bbc0238a6f1f2a147c26f8a7914e6115c29887f50fb63c7c9788a30a1cb011c8728a6ea5d7404c29852c79dae3afa8a1c047228629da93cc2b51c61450e8a184e31c62011c93c8a7108a245043fc87ef257340844ff5279856a296a91ec1e10f2d3f9e7308fe7004548ee2d78f6aa41f04b40868152a3633ddc7185143808e433453c80691c6242cc26c8a7114ee115c8a087f90fde3d4c0238e31056a296c36584d90dc5433602393551c6142ce77b8a749d5f0cd47574eb78dde1d3c75b507b8dde1d3c8a18fbea0631a74829501b9d9e12a4273879a9f7f483c3a34f8186ea12a27b9c45d08ae2dea7a3c44517193cc62c183809e3f4bfc3128651269138c60238bdc96ef03e401e81208f870c14866476b84661a1a2ecc5ad1f0113de2518fbf1d9d011e02391b082ab0cd47184047808e05541cd84f70b86060c2ec406b89c60e1403545d98ebe3d8c55a44f7808e05542d984e30a6e17643b581831576421c1c586e309f613dc41380cd1d721cec3128a65025641040b48383070a02743ff8aa08ed7060c5bb45d980d2011c0aa85b32662138c0c18abb0d920c6437188330f860d342ec81ed056a41ea2ecc2eb1446183415a85d9152a11dc2058e510429176630686f514a2176439781331e622aac8b6928b04290e2e3648f72808f01a40aa81830716011c15e8183156a0e6c2e186ef0b660ce436a874d1b4218940c1831502ce28ec328876b1541011e998806903060554023838b8b66138c97b8f4714ca28ec1c3c6cb1ed6397c79b404780d2228444e8ab50e6616cc27185371dee2aac24282b514ca04ac3658f6b2082209c4178383070a0e1c3d3881b15423cdc0238a3b152a11ac1c547f18a5a185c9a047ad807a06b23b5c385088e1daa2ecc52b0a5a2aac54a86a924f11076308872e82ab4cc491e818302aa01e4275841d1eae04040348abb14a21b2418c85d9155613643548f172002209c27992b88bb3282437a852b0bb228ec7bb8abb0d922ad43af86290b5e1cec424884b0fde206c98486690d3a406a2eccf410a5639ac0d980791f56294450491fb057a227c78f8335004639840548e2f1eb2288c3af819f1a71107615a8b7700d23bdc15a9087157628245558a6509b204ac7bb8ab50b5e3dac41380cd1d723f6c39d84fb0c4a189c0b48aa1013a4bd220cc10d2475105e07480f108de033a0aac183266248f4034815500d2176415e41558bb2299427580791dee0c0c555848509b205548d84311a16602ac71941558d9604ac29b815514763cdc3d687a70fe2209c1c18f6b0b4e16bc1e884791569055618886cb02561bd429b8f47067a2ad42d78f6b2082209c41780cd0f4e206c14d824705c6055428a8169013a1074550841708323da22ecc079056a) (q (ReplayFast.packedGroup 6 0x5ba398c07909d614a41b4876f08ea39ac1e5810f1fae39c2356c441244d042607984910d1e042439886ac8efb04243be8366820f03cc0834d37839a355267dccfb1a6e336412f8d309a6f09a412e8cf699f734dc67d82631ba5422663483a51bd12b2e1c783ce84fb09f470b44178af61af21c8c07915960ae477d82fd07220d5419280e91f9e2c9c20b4fcf801642221c8c39105fa0ae4565835105be078c0f091fb164f002400a81211f9d0e4617e82b705722b2c03c88c709d60e447e78153025a09642a48551164e39449148380872301e456582b901e211bc0748f7705fa3bec15b88c709d603e470b85490aa216fc85183cf07220484005803d2386033a801c44120054b169528e68a54f147428f8a92a453002c8e191fb80f23bec20b508981164032593c07909d6133487e934f0b7d2b2e593807915960ae443c82fd0abe06640ca854d041a183435e8195032e066c4368c4b0cfa37ca593cacb032a065c2aa854d00f216fc625886c959747ec5654b258d924552590c5a70dc52c7e2d38adb89be4222569d2c1038a16643d84acb80f23eac46384eb1eee03a456582b915a60bf4806808b1ce22b5c10a85d50c320dbc9528e69079d2b5e72881b30afe0f3a569c07909d60dc48b68115094e4a9c87e4ad18d464ca2565c07901e211bc21d80e91eee3eac46384eb1e8214ac73591091dee0c2404e8fab090e0adc0d982150416022c77d87f3004604c402992c51596283494e8b1f15922b4456d8ad715a60c749134b1f94220c7c5028a0b244e280a565ca69164a2c7c5908b13159648a459352c58f724b146255327867e056c7fa8e2b099e46240bb531da55608440d646db89be16b47788ea10db520fe41f92ed8fde41b2967c195268606ca95bc0390afe06ca5afc48d090e048258cd2b7163216cc5af52539b8619946dd47c989d204549294793825e3a8c0b780ef02ae3c62147c28f259d15ae2b5818f06ae1f243c9516ba2d64bb282cc08d20b145c60ad86fb1daa4624172512ba25645c409c81769e4713a47914c239f1e308a98dc0b31e5d488e3ed8eb9244544962748529224a3b42114c1b904514bd62188435072a0312978c287251545ae9788ca103f645aa978c1fd03fe325a976cd21190a08048b552d39d36410a965c35305894ae618290daa50b03dc08d46c3890e122c3615279862e41aa930c349008d493e3658f36a4931b543a652238842107c2578fe8a43313340b7520f8c8a232a859c753216547c639d8f090845356e18e81b91ab5477637d8744a36315ec81f85c0a2df003400482590aa2072211ac2a90469450e1029292846b08d40e150eb81a22cbc5c08461172d177e2ef81eaa0af175482b50e58306286276cced917294336220924e9f6f0bfc7db4f6f86623dba84ac4d5212923d60ae88f48fdb13543f650198da240627e7c4eb24453ace0ab92188a6b14d47e744b58a6a12d20efcf1b1d6506460c881dea1670cc47b7864320ea1be434486070f893d2634584010d0931761ed85e086231c0c62e429f87b21bd41b1860b08d23d2414f872f0b0e0c42838c6830cfa102a82fc60f08e6103282dc38f0791412619e9038a08316c4908500d84224aac1054f5385e63d4a800d0a925961cba7dec5810d853eee1ae8359081d1c2e374870a9f6f1bd48754f8f891a122c12c4f8b8ca2232a5c1c1e701251a9e1ec928487c31a9c1f08b828d4f11743534f6f8ea641c27a9c5eb0e153d2637f86371e593d1e00c801f06b603142194f2d8a720f642348f8f1f75125e26f84969e571b541a0928917293c1e2378f2c9dff166c36c4eed88de4982712c5bb1c493a1e37a901d0d021caa713c3211f8938962dc856297231acc3974b7d87ba024a5b5c48920bd2d760fa8d74965f2cbc4b1846317052d5e207840b07b212025a7c68125a52cbe22f845d12d52cae2908e9c9653182c7a44b178c1611cc20348f584a648ca478c6410ec1232e05b846b110b0f6421a48818c2e1cba3e6c6a91f0d125e28e84968efb1df43e647ed8a3a124a0dfc1bf047d1eae29c8f2a8dcb0dd4251429f8a720f64234863d1c4e181c2fd829e8dc3020c2e18c4a8d7316bc66245438ca214de1ec84672065141e19e8648875f1aa42f343118a7218f414fc5631c763bb2091c3d908d2416a035c47120b501a6396872b0c0a1b02023c04714ee01a41d78543053e011c52389ff0b6614dc53a8a5b0a3a1aa409586cb0d7101a61d78e31062201cc2a1829f00d201ac023812302021fb4080839b08ee182c20591dd0dc23dba091c3af1c620c442a1829f073601a40358047024629e422e8a47110227fa091c13300e611dc30587ab0246102c28a83dd06fe153478c825301fd0ebe2a182bd1c620c440a68069008e38c4035829f062213a4243805d09c614b476884a30d3a0d641af85070f563a1c36e8885105e0e0c3e983af087611741f0840d11ea14e42ff86e48f5714b4783450786be141c3d5888589c61b7456c83aa8a0f0f6c1ec850706b2121c1c1838511e21b92188c047062229da3f6ca79148e29d422e8fb68623150c18882bc87c311747a3431180d603c4235843b0fda150c14f80690a5a38c4023831107c2291c440ca750fbb1aa48f18ea1159d0f865978b2b07c22c5a188ce8709d229e4539931b070a1f743fc933d1de228c4278842d0c4a) (ReplayFast.packedGroup 6 0x230a71ac4d51c6922fe8ff88bea3eb05f443541dda3ea07726b3cd671a314e9e28b8726a74b062c49d53a38dea2dae29e815b16d54e6e274939aa743143c28484d0a73f13f427f90969f0713747c1538f80ea03c26b3cc9903e2359a9a1c5d523194cce2958ec8a4db0bfc17e861ea2b71824936428b807a0a2c0d6483f907e1c125a9c28722b606c246cc45d088a2d4a46bd1e911ae27dc149821703720c9c9c488d91a9941be2d7906e91b323641938353266643fc2639170a6670c7451548d99df60a4c86182fb0581235e19388d706a63c6a46bc4c71f463fdc19388d711b20c746d4506f88962b6a697c52d0f551ab61c2906e8baf28ac2eb8a291a5e2864356939f063a47a67d18a128d5b3e8c37a8ea902b63b9419382ff21fe285c26282e5013a02d405386cd0bbe287c356920b143934be6978313062e285c98d8a129a5f175c5118ea9142e3e8c5098e230c52212c3ef8189131a4d1404e80b5143e112c210841f095613e427890928fd7189c9a147938896189c69745d7a66628a45118a252742175c4c68ee5271d175e3f593a110e221cc3c98a2122da3e342eb8f439d520af22ebc60b0a5a1d541a785d70e591e4e438887308ee3db43f58a15144e28ac305852d091e47a450c87550f261a342eb8f430d1202d42bd85930d82155c32e51e98d521474438887308ee3db450986c909be0c5c8f486df0202209c7ba8eb914361cec7ed8fe90c4a1b9c50f815b1e591fae5158a270c1614b480e87eb0eaa286435b8a212722147434e86c909be11dc43888731eda284c15a82890dbe422c50b89f71eea20a441781b914361f843cc85b309260e8c0ea47eb90e221cc3f585d788ee182c29685130de2101c34686890afa175a9d0c12f131a3edc9c75333a666289a5bfc31d16fd4cce999939f9d52285a9cec16f0a2a3b4a999c6cb144628ac50e8fa314260c745bf8a1f016a4d1487f898d064e4e3a852c84b0fbe4cca5a6c6cd0d962d32422c83d108a01ea032c02500c933e618b90a48cb73cbc0ad93130df6196c8c48cf906154e6e08b84a6a7333bec50c5397825e48829cac0c31f414b4e26c86a1243d429e89790a69caf395c96950d7891a435a3f1c7e305d141ce296907284fb1a5413e428d851a453a9c9c12910114e460c4898ca71f062450c538d85fe47929c5c1c517f216843a55389838a46bc0e1855300120f4a9c3c46d20654e162a885c0a707041424b5381a13e453c39452f5a29e44cc0d6477d8af219c430d4109a5ea032a079c4910ade03cc08485f10ef94dfe2748ec8a6fb07442dbc58f074a00a42b7856b031e17b42db436580660d929bdc04b029601ea8ecc0f323b14de60a682c4a6ef00ec823537587d203844b753739282025454c5371925e1a8c4a1468f8aae1882085c491006603cc34782670215208624880330d1e099c410536f900a129a9b6c6250e751f3e3e7818ca267010489950cf8eaa0c24867536ba00e145c7fd53699f8e1342697cd2f23c5461626f844526d246143ed87df0fea212c29884f31fb54da626f86c909f213c47b84f9f8d421b247cf4fe9a2ee18bc3fa87db1d723fa421653678a5a185c6944f099e123baa9b2c0b31f1a2114074536385b63f7a9b0c33b02e94d7e295851882af04bc75181571e314d7618b8b7e871314542828388a6b71454282847506da102280fc52d0c2e407a9abc4290cb13c7e2bf8f1e851f162414745cd942227e4190831d13b23aa44fe459182b61bec19f82e4800b16442e6821b00094d56364873aa6a716cc9a7c6c915b5427618b862f0d924272933c1c517f2499a956c5790c3105de1a280c30e9a144c28b8439099a05da8f4c6c916213c5629286a11e29369638080069b4702e411890e896231aa496b4ae5960e2b92584c19b03320ba2224cad908912ba6097816e918324644608007122d2b9e5838ae695cb2b9457448e391c2238a583cb0916221aac5834b098d461aa458440d99b4236943308da281ab036406a8c409a1f327c06f8c5895cb1a845724b9b8a7647a25c9c131106d2d6e0fc8d0e8ef315143bc4b5996b22e6c5c986ab16b5238e48688e30d56247292dcc4501be31ea39ec53b0e7a496a78bc6c91e2d05b60b692aca54705640b74e0fa546383a9a4c07100ee4a360118e61251941de3029076a08701b403c814b20853a0e96082ad1d054d160978fc0a6871f6c75c8eeb095e1cd29a0c1e300454cf666b82e6a66b16cc2228ada9fdf1ba47f7532f82b64cba74ace950a2e401a7e8cfd10ac54cbe19d8e2ea33f01640e34dd18916134269ac23b0d1534be91187f49a531bd4182872c99f3092c1744cf5908a13da677d2490daa46441584cd7864a07aa668c1ed0c39333e307840a80af39940e4805709a1324e1929336991f0f0491443479f820d1a1e3cc8f12d10f0e350932884d309a48de919f126509a68df89e284bb0f1c13483c304d6097467a4c87925e320e528818113bd0f1e1e38c831a6a099c6944c8384be09b469743c7999e33441308cd6878709a4677826519f109a6137826904c637420eecc87192608040fb8c82837705441e3808283470f0c2e140318aea09bc01881a2800b06ec00281dca45315f42e0522789d639c40118071079542e619790b8a3f7040484a4333866643d27ebc0b508e21e4a0abc0e702ae05ba6e9c131015a))))) (q (q (q (ReplayFast.packedGroup 6 0x493a9f4c33313c54f9e0be89ea82f305e449e4de39bf20d4c6f153e582fa27ca9f1d3510d0a4f862be857b1d914f7e80382bea7bb132c3a553db801a01fa9ecca510306277a9ebcda513d94f5678c81529bab13a46ea53d39ca2128a9e8c18b12854f361898b159086405a05ec33b01792b2658a831f15913f4e3928fd2a78f285c515831f13b54ed60cc848b091217542c28562a71b0c0450c53758b9e160438b861aa6df121c26084b71e624c4401d83d0a66f490c441529980763cc291bc39b010541462c9905080530e94014446585061192828c48b091215e482846c38b9e195a232c7250d850d5e25b929885c30d5c1708464a43b487491b8c8d03ee325a91bc20103f2359290ecca11ade07d46ca46c38b021b0a906c5450a8e19525d0c45f08c62e82789c019003e031226bc4d71e2537ee2658743086132f665e8cb51bf60fac6ff4e0587464dd265ed20d1c0a0fa465e520d87ce0fb465b42d98af61b0216bc2d905ad39ce3688e72a3d729dc8b8d21d133e062c4915099a46e326a827c15b209d3f8e29084df21323f8a2f3c6a10bcd141e37d8506a1670cfc8b8456ba3d642ca014c0290ad50a7e296829e91c3149490640e581ca23822b9c475271d042e2b9810aa60f1d549c652cb85064b2a71ac51f1c6906460fc8190806b15dc01a4e5b840a396a8ecc26723b11df62e7877c86cb15cc1b244178d22105a7a3c35d1e8d3c0e37e8f02827b0d0409e48df91be01f2981c03925e1024604893028bbf02442ef51eba3d601f28f6d1ed00f939561168e550a9e463292ac52b24a924062809306853f240414f4fb98df63ee292fc33524bd49462209250a41b13649064e8786063a1a840c4e51e01390e0af8e428323172c0c847cd89b21f3258bc52d162d3d1e7a3807c9e071b448404eaf8dae3aba1b3c3071e0500d601a8366a66319b48b091e2a5af04bc8b68f8ca0331bf480c5247851a4dba8c8c03d050a06b211cc239232147e64a181871571479e55a89a11fdf061c49f4f9d94a2384e4c88187125d0dc61b8836d0a5d342613182671a891b9629486e48c97192c6e74cd99a9e34740e78db297bb14f428c84c502e12dae2ea8e8a9243342466c4903887e25ea47dc1990016007c04583d291e713ac03b815291c3037c64e48dd9252262c0c38a0891b709bc6e748c993f606e45224897912e4cc45ee489793c626240c489ec90b315247ce4857864e02d487f4421862e3fba0bbc65102ed0f0e377874f0e91001e023800710b101f64518421078622cc42b888f0a4e225c03e88ab087e47dc464887b86b21a7435186a110f64e6c44d485780fa47dc21083c31166228c29088ab112e0044010801f0032246c7a786a110ae47bc445844511930adc84586cb10fd215e8fc807c87870f0c4434421878601f48ff93b911e50f0e923807c8667011c134407d80fa228a0e5c6a1223101f64358b6b1df60c9c87f81cb1d52238400f80190192004400c807d0aa6152c16081c90b82215c6258273266e06c20e5cea905820c9c17d835511c2006400883270102152c2a985c121fe027448183331d52056c86281cb098e0d6421087530786333c0d88c4b10dd0f0e45584df112e23ec1e193b50d921fd43fc92230fde18bc37188c90b66236a210c5590aa61d5c32b90388667056c862889706ba122490583331f924a9c3aa88dd0841240e77284bf1d520c9c1ac802125d6479c17d92d691c322ac44b83271c261a744908ee5097e23849e393cc91c30c9c87f8ee5097e4f442d38ea902b6137c1ac85530a96238417d85bf21861d543a9907111de1b2437188310ffa4a5448186a112114f461ac835b0792039c1e748e18aba008412c88e10dea0bfc17153cda5d6139c8f3492192422192709ce1325d6139c8f382fb09ce0c9c1ac80211d524b5e96b93c785f60d642538ec925cf09d479052d7a5ae0a2425152d79cfa3c828f3c3590022008408d92e7094d384e455889710ca226c77284bf1d520d641ad851d10fe1b2c96b908b23ce10ec225843f10f60f24453888f05f641c48614b6b90d6221c7098b6b0a7a4ebc09784e91d524b82975c52b2745384e9758b6b1156225c00885590aba008400f85530a9600649e6875b0d7622dc4598f4f0d424f1c10b862f0cba384a9e7c62f062e1cea9e6c88706ba122490592eb16d622dc44788ab0d92225c9ae93c7897e488443b52eb96d614f44438ea925c204bc9d74b6b82b60d641ad801f00320cfc37d8b6b0a364f1c77c8173097e133c04e8ff71daa1c343b086250cf6032433b867307924d1c210c8ab09be108447d92eaa7970cfc0ad8fff0e194f1e1ae84892416223c19f90ff112e22ac26f92950fea1f6c21f809d21a2189447cd3c71da9108644b88fb21a210841c288f8a7933fdc9e3c4cf1df14f1628e86a921154f0e18b8f14895b10fc28f84ad095e14c48098eeaa78302749a253bf80f20f3a9dec6750ce636ea9ddc86b1df6221a39ac6270d9a1cd29dcc183110d43860ad90e0999318bc18e8cc8a76f1ff489e4921830e214a48ac6c9211523be48986a112410f0e49088ef122a242c48986cb087e0f0a9dad14123c6240a9d9c4eb17354ec60c5885ea75f0624432530182524c029d6c12f25c14eae0598ae890ab060c0c58854999f11dc667491b8a52246a9d4c48906b613a45cd48c38306) (ReplayFast.packedGroup 6 0x1bd476e81c98a0a0b9a034c743039219fc07881c9046a0bfc18387430c0a17042cb85511f2e32ec3aa82b900e605340a58151273e4e8427b806883931d540e48dcf03921d5417f87430c1a20ac11a82b9213e0c1c15b8cbb13ee0d5418688bf15ba2d0459f8b3d1676114428f8b438b661b2c56d4add8eaa08d415c830705fe0adc1aa830d19761d0c306909f039220ac45f86a9260e08d43a1860d105627dc0e482b9213e181465d82b71916312ca0b8a20917f27dc5a48b43168a2d1c5a5851f1be6235c26e8451048e2b74298812b0fea1e9c14d8297169a06e492b8a1290571d0c306823505fe1d5415c909f1aed17e66998d9883931d0c306823505fe1d5415c909f0bf2181465d82b706aa0c1c3918715039215442a985550d8220ac40188bf0f62475245fcfab09d2121c2aa855301e203a433a88bf022a4424a0490af261522fe27484f71ea240ac0a980090016169409791a4900713a445f41c98e861c8c11a82b90c0a32ec18381c90cea200c36084e901e222fe0a68cf4900707243aa823505fe1d0c30686050bf21c8c45f86751a6a191429c82b710061c542af848b0aba5024173815f02ba3c6407841ef9ad634740f78d909a6b0d5432e8d3501d907263a187150e46183411a82ff0eaa0ae484f85f90c0a32ec15b868b08e201f48148199289a02442b18013011e122c0e491d70a3140a63aa868b08e208d417f82b7117e42b43a185f90c0a200c38a860d0572427c8f282e7038a1444285904318963b844fb48bf85fe1d548714743846a0bfc15b875506aa0ae439490290d1a1a1423888bf20ce13f427f852b21da1d0c82180e904760ca432e47438e8642b634886d8a0cf08d43aa82b905fe0d5415b90290d1a11c445f86850e5a4a0c28785090de21bcc32e86d9047603a4821c151208522fe3aa87290a8a22fa814c75505fe1ca411a83070572419c2e088bf917e42b265dc3070eaa11dc814860b288e32ea6c4c26f1b11430e2a49384997714b42e092290af643e2183cf77046b08d418383090c1a084211ac2ff046932a68a28d62991746bc61c80e88b6f3a148618ca91882322c64d8c9f288216da654ccbb04ce32a2861c1f91b0a099c6e34235860e08d486144bb897612f42d254398dea0b9a83bc35d287108d63aa938120ee06c401c8235050e1ca433a80f09dfb35b464f81f51b251ad66c78c9b03ea35a211ac755270241dc0d8803900121ad41aa823501d11ad63aa86b5270241dc0d88039100a3bf44e78755060e03446ba8ca7289e07d46c7544f83ea31446cb8d4b1b260e9401246b58d6a513c8e680f0a89f0c1c861cefd215e273a770cd9b1dc2349a218c35b06ba10c403e48bf8a5622fa4e7d3f309651ad633f847708760c1c77e921d0eaa1ca434e8a2321862632183c755139e51541838fc90e520a1c35a944ea8ab3bf416049cf85fe273aa29c24f1cb951461ad835d00fa11c48f9544fa2d612caa26d30703d547ce21891890c8a177c21950c389c2285c50e91410ff21fbc70d8a26939f1d541aa86b50bf2335c04580ed08f2335c009800b0116020407448bf85fe47ca35ac7f30eaa0c2486186b528762aea35ac60d0eaa0c240f081e521861ca40cc8efd139e22fc35a8471289242c235ad4470d6a0b024e7c75506120d54186860d1a5214ac28d90c30e521a744e79162a89705f44ec5449a6064bc49b6cc0101d1273e4e786c90dbe422c413843b1d724db434444d78a46135aa23c6890b261a32a22c52b0de21abc3954d479a9607bc6a3543986b650e403e4d779aee366aa21c07507a1301e322807d180d20ae238882aa883310464581d1193d30166028bcf03ea2ff277ec3231df94d7e243935e9dfb1d5477e543f933a27ac0be8aaaa87b06b401c80e8a8770f4c4fa543988e210ca1e9c17d134d02e605c83d2a86f13a4a18543588de3d521f9c45306c20fcaa19c4df0a6150c62958f9b214e4ccaa17c52b09513a1663f81f919d134866938d7503e2329a646c5cf0ce23a125adcd2103e707cc0ff8b5a83e732140f98c8ca28f002c8a3542d806e046aa15c039035950a619485bf1c9e1b4c81c54278afe16fa326c64d0da64122a12d36b047205d237bc6f70d221d32a11c15b05c91d8e2a8876296271bd4440c52d1101251e5898946a38f15240d94947928e506c56a4b13925206045044ac9a38e2b2458954218572020aa0fc2510d355076504818313fd506e0c089d8a83314a481e541789d201e4039814d06fa129aa0ac4eb1f49504e05a80eca8231a8471a540f8d92137c845940d89e6445a849c3132125502e37d82e89a4334846b781f119414efe26584bd277d50260f585df02be146207bc0f706060482985d2c12615390e72181eaa0b3130c82c5407831624aa827c33f209d501611980490852039ca01c08b019150062b681d31c294ffe4cf845713414ff64d0898f0c56266a8e0ca71152a06244cc421b8a8a4702012c1d1043600929fdc53b0a7219629fcc6172531019e296840c804b009403351078a521eaa7b3c5291ecd31c6296840893a732dc06f8c7093a301f432b91070ca5136e4e889cf09aa136c4e953f7845a03a2885d12f04291be637b86f91d8a442a9fac6a322c54fce46b8a16a7e3065c0cc823e9d7f1bdc37c8ebf22150936005824ca7df04cc72b82b0a7db060449853eb9cbe)) (q (ReplayFast.packedGroup 6 0x2c460828b10a73f00240e1428385063c8a6eac6951ba94d96897820aa0631fbc81843ab8b5a138c1d552eb868a1922852c62f214a4f3a83dc24f1f694196059939f26c93a469f085bc8dcb046437246378b321ee21efc63703ca0f7a110c5390dae08826d3c3dd0ede0da4239810f244d2c260ad86fb067e2c24975907a9b1b0f5ca0a4d7f825e3a8c9ea4ce38a96157483240319b1a3534141827f04e20a040dc8da71a3235fc67191d91d2200c237cc35b06ba2d2a324c6f90c9110ae1ca842aa87f0c3c58a541780fa11c42184f5b83c23d6aa0ac43d1fa9504e08a86e4a1930b7c86482e4a61f18ac9874845890e21129f3c33b01861e7c219535d9dae3b127e8ce3b1fa112b631784ad26b920d67cd883486df0dbc253466b8bd219aa9cfc197033208f29c2c07d22113cb62968f2ca6c31894183533f8c1a4ae286dc60f21b54196603835d20ca01f24abc3170626255a5c9c12f0a7a41147aa8b930045467e27f850d081d3a7e1a68e9f279d32ee18b8cba9b7312446dc4b93a34a2e4a65dccbb069942ee2688e9b233d22160618884a0fb056c19d907c9bc7030c6f149b7862e0c4c4db4407860a42ea1bbc52d0c220ddc2034bb98d562ee28cdc61523353d6e7ad927a968b0d0c36a813b2512092c5a2933f0cb53fde7fb92810da62f529adc58307992d1609d8b451e5d4c2e6258adca60f07ac00581b0a3e30d140bb90e900fa02e20bbc34502ee030c8f853018e3e1d8290cc6d506861d2a5bfd2191da91d2e3a58b7f0e994a0e7a686010f894a0619f8e2aa4533fdc90cc33f23e3133c0ba51e5867e056c17451458aa24512762c65100fa3b128ebc07901d54696288816ea30714140b751458aae195a720c0b51c81444e32b85cf081543e62888e82811b14bc04650ed8c5610b2850c4570cd919ae22b866aa0cf17a43344f55a08a02fc0114e818e9e4f22719c6c924f1016e056805a9bc704bc9b04b7f8dde1d825a0c33f21fd226e0618e32902f19ac40a88170fb63aac740841e89eb14cc36585ad088e3bd41c2882726021f6c27a46dba6b639822f0c6db0bc23bec4f545e191362aac5bf806916810f7e1ef85e096ff2ab45558de31526115c28f8aaf09be14c43fc87ef16fe3d54531489b9136419c49d489b8db642845558ab11bc62a4c5578f77150a11448b987f90fde2dfc44d50a19562378c5498aad0db62abc15b82b914c6293c36586a322aa2aaa833c18115553d2e2d78f4aa05316bc56d4b7f856e1b6a5a3c47125012cfe03c90a09137226c53146db8db61fcc559899d155650fc5a38b7e8db7378c297899d15561b6ca1f8b3f15663aa45bfca630d9a0c9c0ad8de31526061c87f893b218a02d451c8b7f153d1b6e4ce8aab155a2d1c5578a631bc62a4c27086db22793efe3668b7e9f6f497423f4b3f8ea62cfa7c5c5130a2a0b8a7acc5010a261caa75fc6e90715378e1f2820d841a2aaa69ac7532791244e3328d9292233afc7df489ba042281a0d3c1a721612266281851308110c264898911004508961848354841b2a4c1128d35113208945498d35041a0adc531420d841a226653a93971fd9083677d89eb16822abc26f8899155a083455987f31f162ac454f8521089614c436dd0670ff1083644c8aad1df627ac192831f0db60c94557820d14420ae45038a4f0b5e067c6d08ee71a31226677d89eb155e1b2c26f8899113641747db920f15662ac454f831f0a423c4437488491ee21fbc222934b150a293c03c8f590ae610648844d359a6a416481482b71a6b34d46f18a7503162ab451c8a751276060c4f593450f2202d4559875f0cb218a46e64de39df627ac5a08a6314723bec4f5831b1a6a2ab48768ab30fe60ca436dc2b91562148455786cb149e1afc35186db1bc62a141798391144143b65578d35155a137c51c8e231092419e3f78f55a476281a69acf551a6a416675489ea9a6b34d4814c18314e93d5651c8d3514ea298c7aa8ab30f223fb60c189ea9eab062c366830f1132226c49d8477155e137c0c189eb02b604bc75193451ba6027405a8a9f279e18bc8c2909d10922a142d387ef09d601e41e683d106da0e0c260802323e210641ea8a4f24164d2c5584d35856e3bec4f58a3914c60c6c69a8ab306521d4c6d44d359df627ac7db8ab11e2221243f78aaf09be4d2c15c8a4e9a6711dc7b64b8387ba057c0548b8296270c145894cbb9d3e388a5a6cccf1ca243ea5a5c43900f92d2623a8f54844b08945a3cea9287d2d1612586fb19dd083617f861716261f0c0f08e49041908965498b45058226745a3822513391e7e2668174844b0bec270817d030e27ac44d88991562298c49d815b064e43fc29090c510ae3e3404e8a39153e281c5a481b9155a18ac22585310fea1e7c91182251566075c2c84b499472298c23b934d0ae630e45428a07088a06e46a74b45968a26745a3c18914e92d163f98b4515661bd4549852d09b63edc193815b02e62f7404e83d507b22ab45578a9f0c4e112c5a392230fbe1fd4425853109e63fb25a3c62723052d169f3899c9683060449d4b3f8df6056c29e833f1fee41647154b3d80f2505259dc2d305a21f3e0488518806b1f3c01a4adda15e082c4fb48bf989607744fb482b88e2504a3ffc0b526891d0e19d8645222517060c48862860f02d423884350ffe0b9e28a9218846b) (ReplayFast.packedGroup 6 0xc2138cdfb0f2209c2267cb71088a2dca141c45f08b22dea138d21309be37ec17582b527ae36944f091bf04e227741879323069a1a843df89eb0fde045c7b589d90b4e16bc2d989ef103a2792138d3d71b4a37ec17d82b513c246fc434886b08321bec175870d067a133c4f385f125a627ac08b8283205614141388fd91e314f5e17d93e8a42737ec3c882fb21bb4f5c53b4dfb9bf60bec17586fb1c620cfc0ad8b45279644ac86e8189132600c44c750dd85f64f2c0ad86fb168a0cfc89582eb14ca00c451d4e3185f6225a6fdd3dd1bf607b417d82eb110e220c71889e3067e196c52d93c90ec243742f185f114e211dc7c68feb01e14376365833f1106221c26f852121ba1a74a3f921311f23be47c68635097e04641bc84a6a7bb37ec17d949c9bf70bec53b4b838c824f746fd91dc899f106417d870d170612f42678f190502054aa5cd1e327e3112c5524f818d3a1a847c085e0a7c7061c511479f816a1e7c72050758c860cc49f887530c863dbc19890750c92140c9f1456b866215ac32193f086df139c1b753dd8c824f74091529b8ca24a6a299c6cb025614caa06cca71b920fb46d84341868219225b6cfc5202e2db28c9d19304852cc627286c916221aa4a064a6394da3c545314031861e00c2566cb31008e2b3292dc62b09e9035606a925aa21f151c8874ea59d4a1c2aa5bc31f14cd51868c490fea6433bb4a3045338a664c8205cd0e9017152d618c831313c11f3e16987cea43f1a8c90f54b3863e4232780c0e518ae038c62047098dd21b243848f0098f7038463d54b186424232a57c31913b94f0e9e18a32a95b28fc562862f15494f0e5478a8b151a4f0c54254ab9b4a276a41dc5250d42136441d54a988ae25925cfc0f104d116d62da8b9e9f3315147cc4977855a25da9f1c4bd27c5260e48189829f33153c3104deb8baa08142c29306974f19d40764ba580f2225a21ecba5174e2eb421e8bb29bcb14ec16b4c65a2e23e644ca4b9f9bd631941d28de4973b2e745cf4cc19982325aa53c0390365330666080d71b2147ae2ea91eaa5cb18a4a415283a442225a212c425012147ae37a94089f33061c8f54f4d9f323d328a6c6132505440e026814b056e054497250858b32453241bc83712d5261668b8c5103a6364a4bdc32306a925664ac897b0c5e2612813ccd706a920de0c58a788097012c41b41bb83764dec84b4ffd80724a2a762d2331e31379e0d781ad0a8e4212400c5031001319e2818ffc98c7141481346a789021a9c2414b4b8aba0d747628b4a8b6b16d46f383a718c516d61d083a318cd163e2c7856d0b6a440c8c54767838607140098766a94b283c52081b914d5528e53e94a183122692a4fc01300160202a4ec933030e2652a4dc52927c14da623385bc8cbb14f49b4459b8b36197204dc9dd013e24b204bc041081d000e04b800301354a6e1a0929aa933061c53b54978a72109416b4e598afe3962002c41100094ce619b8e1ca31b2a8c2228ab496970d6c5a545dda31a4ce40ad85dc86fb0e6c1be5339845a4ce2737c1f11cdd026604481f901315256737878b231539be0168e6ea92739843d1549183da06c2a47c3c10b8532c60a68cb0a91b0e6c2e15161830627ba86aca1d087e287a805d16122792e8633a900a92ef0abc268496f92de11645d04903920625da4b8c67521a925be4b7845712e125be4bb845d12dd4d6e30c92ad26b51ef649b8a0300c22a02384c7bd0e1111f61cd847ca05b10a4816548b946a28dc21e8a32a913178c3855487814629ca844d0891bdd2e8ea4186270c5228da5cfcb9f1746114c5d440a5808e29ea050c09f12720294496409f813e028451b548593ce27941b089eaa9072b04521862b155152064f68333156d51fe53d86a12825149e293870aa8fb3e7c4a0547b928a18a44965479931e18a44d352b18a92155c30d528582364a14958547787b6335c7c549cd939a03c2a3ac8cb15dd51ce7548896906b453c41a81ac8d1f152434750a789d23e6c853937ea4d70c7480b49d588d60f6493587aa939b1a048b549c9939a27542f889c8939b17ac2f689cca8e316c46e14f7f9e6e397c7bf4dd589d23754767546f8d9a388c3d78f36866705841995365a6ca4032a36c3211e95505671d9414a8d721243d48808a8d30784a01444988922b3a912c62f0886028c91254679d520afaa32d12704212eee35586a91775518e0ff8dc8a8bf1b2c094945ea8c320b493f4e038d66380aa2fc30f05353c36364906b1e1a48eaa2ecd8b04c6349aa2dc4e9258103ce03e80b520ee237a05ec15b017900ce01980f2a6b345b49ac5459a08e0852a2bc6a126454aee1388fb4a47f121c95d923f09a151569f085be852f06e414b544f88ee182c3434f81823214a47c0544790b21652a0fc30d1e75058e2d78162a4f349e418b8842a61b49e4314930ca82b213c1724e1387b24f9a5a9c0d11c252b9e5a981ac95cb2b9457349018a2a24027b6cce31ed91d0e0618742844b1d5411252478516491a7cfc4d91f3d338e1ad8ce2a3cb1bec8f25401804e500237ec6fd283d4dd6339937496d7081c5b554138bc229d29eac4e9282518d631d86350c8201f42b153499e364d2232dc3370cb53f9e78d8fe6800f1c040034b5384fe2d4a969c52525a505b629c816c920314344805389832e4e226d1c1991b45))) (q (q (ReplayFast.packedGroup 6 0x8c20c82bca2f7425c6254b5188e614a41b48b510811441e018926e80b73dd4087807908f24804097916d09d23a8c96b8f6d00b60aa4786410d80f23dd4275812f1d46044c08682b51e1a016a85ec46329512e362268b8c80b7008c738805aa0c73bc422e85b122f50cbe05a939c81730cbc05c4f1f8b8613ac78f4f4d80724b3a79ac5170a0a48b48a7909f06a61cba78ac6611b6d3c3629e91af234a4b02771c6d920853b0e23683cc9d4b121c883432d8df61d4c19682c09cef02cc19d824286f30d647e383790c8d38c63cd945893af0cdc4eb4da78a0a3b8a6a3c33f1a8d2e667528e2293af056c0188b991e5e092c83149bd97f2476c34249bb837226e618e8d4c936b07843cb8c928e6f26e44eb82b3136a26ec4de831d0e6e21243d48ee5024a20224e1c32f217a270c8624d4791f251842c847eb88821faa2c7c1cf0b1d34ce3a78f4c99c70f74a3b4b5186ba2d42632c317261900ce1338032973b00c473b443d973a10f237fc0d118c90f7e37f83de8e6b0d0c39a42818d660a02609cef7286d203e018880e973300c4761480d80622032148c03105210c2e018830a96f715846714b6d8062304a015c03100550dde2a2837696a34f546d34b15806250f23f1c6ff0fc52bae177943e94c7351c68541a78062069a11ac2ff046927166718d32937f3e8c8f349b7863a3c324d8cf350451258e26f8f0c86074af4018c30300611cd609d94248603452c50142fb89aa13844ce428186f250ba13fc45112c50926238928e806309fc55c8031049209fc563424984fe0bec5bd827f05f64f4401882fb06921d6c13f8ac302b60c04514824905d64eac1408b6d268a1ffc79d93c3013a2a9c186918485f709fc53e82b90493092413f94a08493092413fc03104fe2aec13f82fb17322bac13fc03104fe1cd44fa818300621cd417d8a7e9087060c4ed47358e6a060c39a82fb26691cd639a827f13620bac4f882b5296a210c7e249b184fe0bec4f147359c6209fe018827f136e1cd44e288b5116e0bac1408f3b1d5226c4547830d14da2b1455984dd28ad26de13f8031124a1cd617d89bf04ff00c439a8349136e298c3ad830104fe501a531cb51136f0c0439a834900620bac4db82811e761ffc9cb8ea9061a01f43ad8a6313622db44384a638dd214849e184dd14c6424c2228aa51e2a2a7a531ca6314d126de39a82eb03123e8c75489b7162a264a5a8d1710e6b00c418082fb14321d6c39a827f9e7609fc5a84b6d89d20c0479d924716a30b24690473585f61efc01882fb0eb61cd453d84df0d921ba429082eb28e63e8c52d8a31063a0e2c5b68b511ee14e364f19335866629ea998cac5151e2aa485f9334a59b27d40c089449ff3349ca318ca69fc327740c0892c9e53269c0c389449d6b4a548bb8a9d0ae62a3a709c479271d2d46423843b0b4e3aaca44868c8e6b1cd455c873500622aec39a8b5105f652025ccd0dd156d2e3e2828f2896a31cd4575c2eb05f629dc9e6897f9d52299239ac97f05f61cd44f9818314f925fe0188735158e1cd455f897f272e1cd41758ac30d922bac93c8a4095d70bec39a8a7c938f115c966497f85f61cd4a51495b92b6030c4bf47358e6a0ad44e34adf9d5227c24e3c2b328e526fe0188a7e8e6b1cd44df8adf138e299a56fc34915be52d45758a6906662782575c6e905d6210c75a4adf95be14844e38a690602285c2f58631031629741408930938f1ba44e34adf8dd2271c0c48992938f0bac75a8313108526fe01889bf158127160c58944937f1cd40188301145617ac2908ac5108218c40c58a8f128a0a04492c189134d21060c189f4906f15c44f7473585f61cd40188a7f14f629e441b833315d520de26f86e90a420bac1808a190bd61c2c41c8841066609a475c87fd1fc23fe4711913d0c4a2bc4a3a8ade8e6b0bec0188e13106e1cd452d48378a422af45cc89c50d92137c37488371e761ffc140830d07c23dc239ace13006214841758a7f0dd20c0450c85eb0e1620e44208eb90ffa1cd47119017061a271c26f8531227a118c79d89bf1249271e4e38b8f1bc62d42709ca5b006229e427081410a420bac53f86e9060228642f5870b1072210475c87fd0e6a388c298913d14e628c48e0843b1c254c8e0c489a084e34ffc4cc403184e200c41808a26a5a706244d152bb93e606044a1506599d236bc2488dc69707066c0cc91e4904b066483488249387141425f906493830f645c149bf9382117422589bf1dde270a94dc44b0c564cc21a0c341253601f2909cbe3237f26240c389269fb305f44f74f55a7ca269232dc17d0a6227bc22e89e484e3196c1388301144537ee0978fb511e63d526bfd0210b660184417879903a92d1622e85ad15b50a061408f748cb70bec1388b450666196a5a2cb4504e206243c8830113192d1617d8271271926c62748117257635fa3dfcc651265196e18089da806300c45618271806209c432d8b450f222dea32dc2fb006209c46fd8fd9168a26c40f682eb115e196c52086fb067e056c3df8a6a9fb337ec138803105f62d149e589b1808e06244d84dfb84e200c49e88b4496f7060c4f94b4580622ae2138c03104930bec53e40319bf62dec13882fb05d60cfc5a288f921fe29a49e58249006228fa6fdc27105f629ea5bdc27105f62dce53d8b71956e060c4f847bfa256) (ReplayFast.packedGroup 6 0xa3c70b49af8026002c00d926e91b3059c14e48cf8b86139c746429d96722c345ba92bd16a9059e4a0818113e1041608293c905fa04147548efb0652056c37d907d2256059c78d853b0ea63b9487f88f9098a0234312829d119e215c570807d227e15cc46c89b316462ccc59b84f5166923665328a3b1636219a14ec10511f218940ad8ee5098a059c37d853b065243fc04681250ea60bf48278ea91df60b04139827520fa44ac12385910bc2136478d851d119e215c570807d042a44fc3d1857300862c6ca02829d131627f45008a0b09ea281214eccd911b20a7436590f0853b1b8c41387a7053a299c5a28a5c853b06e414e48d991b228ca467c10502b63b9426288f902ce1bec29d832921fe023409c84cd097e131c3a982fd209e3aa477d82c104e609d483e912b0b2251a43d584290f2e0dc462588dc86e3133425f942126f60dc41e4479785fa16440f183291e364b8ca148f3f0cb906ae58d8ada820b0bf4194810503c20b7c3cb81aa8a67299455a899f0b5e43ba0d5c6fb020a41fc0ae82fd0652078416f864d02ce3c6c35f86cf2072194403e88cf0a6640641518ed9035608f2299c8cf020a0ca437d907f02ba0bf40f082df0d9e40e4328807d02be41740b38f1b05820e4478c9291135e17847508a65156a27b45508533150d3a862f0851d16362b6c3658ea114cd233e08283290df641fc0ae82fd03c20b7c36790390ca2059c82e88cf13530adc0bc48cf8d7e096442c894713522d8c4678ab49353178428e89a90b5e2c2c56d86cb279a27824d4c9ef030224fa082c105135226ae15c8178935326a44d54d5194ca27b49278a3a97c7277c0c0892e93570ca486349a9820a251c17e875302ce04144d489aa9617112c231893893570ca437d875302f20adc93386bf13562f8c533930d161526ae19486fb0ea605e415b92670d7e178495d8c870d56233c533930d13dd233e2d78dc082f305e44d54105820a0ae48cc90e3119e2b8617e89a9a85215fc2bc8214919f0ae466283290df60acc93382b91352262446789e093530ca437d82b324ce0ae44d48a3b257a29924d4c17d25ce264a082c1670df60ca417e81050582499c1c883550ea626a44d7d1bf13f926a616083911352299c9c789ae9353170c35f8be30b5e3a843658867248d04160b382b724e226a4082919893534c4c9388ae0820b331435f85e10b5e2f8c4d489df131204141b54be38b5e2d8c6e049a98bc205f47aa89910d5637020b3c2fd06523c6c37d81671df6413c2c8907d03c63aa4160825104ee09d4139837993520ca477290ff11f212fc09c84a706f2500a4d4c2fd0b22079437d907d221a215c77288f90cae12fc2a28ed12401059e17e83291e361bec4d482b32626059c0f0865120fe0b7c03e815f02ba0a8c12a823d172a06ac0638009201906ae88481ab2385059e4d482b3056e49c49898ae10daa0bf41948f1b02ce27644f789ab13da16bc3128f550a42418c4ef886b1312279489184e72436370441792a1207e206c32b866920ce11bc7d293210bc63fac4f3416793520adc0b3817997c605e44cf416793520adc9388167198b20dc55a416785fa26a415982b724e24c4c570911f0c4a1b541948f1b0b5e47dc51d8da102ce331411c8d51043235b40f2899f15722944351921b1b8220bc81f881b0cae40b48338669152a178c7b351f7a3ee18940be8f551322148489190631b82265c950903f09ce195c7d280752641447e15b919895c30bf4a14857f20aa08524d4c32905fa26a415c911f05fa0ca493e82fd135213a474683290df6499c99a89e1057226bc4a389ef0b5e219c7f08ae0935f0e444f789ed0d96277c4f989af13c94cd699a93c3279b4fb45324e8d86522164746942925663c849f053c3a66a299c4d482b9072227f45328ea194d6291452e86a308ba2b3c7509172a66b0ca437d926713520ae499a930d8652251c9c7930d09be3f849ced3eb24754cd619486fb24ce0ae41c891bf266a4e3e55a86cb09be294c55f8a3d1e6e397c9a553358d964af451d9247946629044d78a2ca37f282c3658a0913f6283c50089af88ba2b424d5d1bf13d926a61608329136a438c37d9267266a278492389b5135227bc467c9ab15aa233c51d49aba89616bc43389dc935326bc4d588cf13514cd699a899302fa2992923c329248e170a99ac2c1065226d437d926725ce0ca44da817d14124c3695e8a3aa5cf0ca437d926713164b3e4c792bd863606e46a6528d863a42328e3cabb14ca267c55c84e529653c3e365934b06363c3a891d3f51ea9448617e81e120fe0b7c0ae8e7c9cbb448c72e9120851f3944147928b094600348c08f209c2f13a4728937f094e3c8408a91c71c2d447e0f082df16d21a54a324b69a23e4dfc728820a96c33c4c46f4b1d83c2447c9464b1996322c745b485b116c14a362548e5123853a362e194290a8a3a32871c03121c539c67389455079d49be78d928ca48f139c01894290a8a4f849738e8ca45b10dc21e8dba9d1b50a4746836e936b00c44da5201841608540f28618810b02140884b4b80fa02dc5a551db88a22b6a8d2c01527b52bfe2318afe883b14b420e5185829a03c2871c75321c52d2e2a58b4aa2db00c4a294f3f8c2a3fac79f46558aa6156432a84309c0f1d7c70349b19362388a6e9c15b025e3a8c754916d1ba6)) (q (ReplayFast.packedGroup 6 0x27ba3b2c1b30429072e26c81ca8e6f19fc62545f598be34dc69345cd880208522e4c98b13264b3c4c445a9924e24c4496894512720284664456994ae29547cf8a5887a7268455f8a3d1646299a062cfcf0189041608282f585ea24c2082c10512c10dc62a4825886071a5c959429d838a070c2a8801504b104164a9898712be257449d924f1cbe1f32046c105053a3bec0468ab915760c0c0f0899f05fa2adc27289b514a20b04351927524bd0c0e14e8105011a28ec77d899f15762ae4504837912fd0bd64dd892c820b0a7417a8104860347e44d242f59df626d41b84105853a02341938efb05fa07b41a4883f07a60acc9c48105115a2b0c5208a0f294a26944588a6b16f2137c18e93931ab21e9c3d482f7104e21243d98e1b0dc63f6c2b485a90dda1bac3b241399326263c4d189a1063a258a082c29d011a20fc1e982b3064e3b9418181250e6e061c0828a69147e0de450641058cbe3b9425f83270566096c17e81ed06920bd42f08105027223ec10541398d92138477284cd098a12fc26386e90a420c9c9c482fd1e3604e443785cd125219747b8885721f6384c18041398d923b9409c90df0a42172459189311d26215c7098a611fd229722e4cee5099a131425f832705fa0d542638f1b10ee24b432e885721f6384c10a948b0d0219f466c42f58d921384290883b0d421ebc47082f522324ca42e483e70ade17d43db47378dd23bec39b898b1326263c18e8b111011233e3649080907f0a740468a1107a60acc5638521116e0bf41938f1b1df63ca418188571f1a384c99843d39df60dc675482c0853b0bf4046829d03c20dc41e947af8d921ba441f43d393da0c9416f82470f5e267c55d8ab9156e0f4c2728a650566497c5288625119d1ebe55d8ab9056e0f4c532437185fa0a7419281e105be091c04683711422276450783d3223e27f21b8c3711eaa0a744da87ae907f1a8441f47af86e20bf414e81e1011a0b0492f86250f5e27c44fa8ac913bd1ebe3d7943a9593137c467c6a322311ebe8b1817d09be4464891899086e30bf414e832503c20b7c123808d05720adc1b88a6b15862b1c4f9812b063e1b3414d92bb0f4e0e44413902115190dc619282fd0a420dc437487af13e2277c4f084df217e1a8c568934b223210ec41483550c4a3aac3ab8f5b24f61c142cc8fcc8f5f1ba429081e105be091c1e98a69148a137c85f86a30dbe446441486251d563d6c93d87050a8a45bc2f181b322390f4e095831f1dbe3c421b8c32505fa4b341aa83910eae436c570429d86e20a7404688ce86e30a748cb808d053a3d541e9837086f34e4c18e87af202d0dc614e837905fa25ec160429d811a0adc14e837114110a7617e808d05720adc564829d13e227d44ee89f313be278426f928c95932b2458e429d95c62bb45358ac3148251bc14e8abf07222d345694aed95da28fc5178a2d09be52ca576c321166629a45768a44966704aca358f1095c729b452c8ac714862b1435184df249e397c7c34379811a2b8c1bc88cf94120dc455b82b3119d0de65719197011a2b8c7aa837907a70acc1e989f113ea26244ee89e116474e4c18e8b118f5221247e243d387a645240be898f1326389c3d7924e86f302343ab82fd06f22d3457182c106a23c6c2908b2315be27d44c489df10d6279c26f86c90dd22c443518ad1222e1784228843f0c4a27944f493871c264c841538f8a9647458ca1d817d131e137ca58899095c70de404682fd05720e443ab8b4d15c6282415b8ac905722c765088a0d141e27ec576c4df21192b8e15b8371056e0ae4569cae313e2277c4f989e513ce42fc5694ae395c629ac5618b7914823dfc5464ae395c21ba45718a69145e291426f94b095c73ac436688490fde1ea479b8a3f204228ca570ca6d14b22b145478a9d0d962b4e2288ad0936728eca378a6486f302341bc817886e30dc455b48cf933e29444f68a3b15722aec27294b086f30ae415b894706f2059a3cbcc3915a50de614e837193da28ec55c8d5115761ea44248e26853b2f8c26f92cd1fc24aec846831d06422782082c285050e09cc7908ece811b0ca486382fd06521bec4d78f1b053a3bec827859120fa3aa4160827704ea09cc1288379020a0a745068ee5098a3aa477d82c105fa413c13986fb20fa0ca49c488f921fe16440ad87530a7602341b8885715c2312ca028cd9156e4fc455e4371853a3b9409c84cd098a12fc7548efb05820bf4827827304ea1bec83e8329271223e487f84c702b61d4c4d78105019210a43d5879706e2312c506429d820a0a7415b91628e7f00dc94246ad80ea01bc416802304a60ac214ec2fd06521bec356829d03c226d48908b1d05820454806429d820a458c19481050ea61bec933829d141a0bf435688cf090e26cc4d78f1b0a7613a415c8391051e312c0a6807302962c8c59984f70a022cd439f84d1084e2cdc66c486795da2b8c2e28866966f2af422b8a98966b40e4265917c9667121c294891b13a92c8e625806d00e601f478c8e6124664854892847b087a3362356c9b3020a2c8c8b183290c9a3d6c32886250df641fc0ae82fd03c20b7c78d8b4b135e0ae41c88f19201a45bc948810506524ad404e8ab70bc2478c55286ad15152c8e37d832924ce2834586ca6913e24af451f49b3820a059e0b38ab6935f007c4d7428f89d2) (q (ReplayFast.packedGroup 6 0x1f843f79163018211bc8f187fb10361fdc3f0938314a628b42d792e50cd903fe0d1813f01fe01f4237865481ff01bc03a89af1e3620b4356926f1cc20a9c07f41a5932226844d189a713321aa459241a394a2267c55d8ab70d722cc209fc65b0fee1fe43f087ef22c6030658d93830dc61b2452c4085802a0bf41aa808d0dea2204060808502b6215c17282e3012209cc5ee871d0429021606082b9002a322c8cc808d01821bd409f880f0572069400a82fd135e3c6c44080690fe6089416f820505220404042805d161a172485f90c109ca097c0a34085890e03a40788c4b0b86216497185950346021212fc7810eda1e9c41986e30b5e299c4f7924f14790896295827304ea202c25485c3036f4ddc625413f811a1bd4060916d0572069400a82fd110201a43f99199036e3c8416f82e3203a14441028c8b052204748ab8037027e03c462585c310b20ed20dbc2b92332091c11281b7187246bc077843b22c614cc85f92a7205220da112c4db161a172485f81390dc616bc7ec8ab48273209c3d38d5102fa50ec41b89dd136e2782060c08d002a0bf437a888100d20b0477d8391027203045fc8c39235e399414e80ef1f16481a09cc6f5110214ac9bf84a5021300fc71840c18bc20304082c9fb141228345019273140103062f085c3161a030458d86a91b8103065228a2d257a277a00ac0c1002a0ae446e40e5850a406a060c0150572037400a80c104ee023415c86f505fa0b8c0ad81788183005415c80c101bb0c9c0bc40c1811a1bd417e8881002a0acc15c80e502b64cbc17180dd06ce030206ec015011a1bd417e80e502b60b8c1398275265e0acc9c482b90bc20bf437a815b05ca4cbc44087f3044a0d5487f82150e3a2f7421280dd020a4fe484c80e31b5636e4672410581ba3cf4082818702723ca2082ca6514760c7455d40e593560052060c52b04ea09cc40584a90dc24e7c71840a1966e2ada00ac0151d5226a200ac08d0dea1fcc17e8015265e0c9471781e10f86448416089af02ba43245b4933f110215442ab88591eb6194c050823d085203044a3820b1ca23d34a2083cd0bc2321c0728c5701c625bc49e40e581ca1ef449f8941226224d2050d16f2019005604686f505fa00543aa860d219e101c050800d1cfa3c8419382fd011a00543068755080e02848178947011a1bd400a90cf05fa18343aa84070a5604140848d9b0bc21a744de87f301aa059c643892d127a24c44a290910372097c6ab41099ffa42c2082ce490429005600a82c11df6251a00ac0151df60b02062c72901434bc410a401585fa00547e791af011a40bc06280cb25aa0154028853901424d9c81791af25aa015402880cb0a7202843f982c10212170c14b8104821313ac5938bb715ae51142ca8c4a820b4b5481785c30906312c08492f11eb102863f983510582041459380a10b860a5e90691fc820b121c274828f09a2511c6254015a1c2005206ec2f512890056046801506a21fcc46f82fd05820a5c9fd8bf90ec6483477f8e4f01ba1b0424384e90a5634a41fb8e1f0b3a13440a5814927a6312a06ec08d0fe6483472787631dfe2fe49fd82c10dea0bf46d3872906c6387c2ce80dd046a08140824297811a0b0400a835126ce0c343f982fd0d4e16a414b84e90a564d9214bc5e1107e0a5c806803901aa24b4498892728de24fa14bc167217e20fc64386a91e2e10e441382470f4e3ae46a8873b1fc218a414b8a668d4f42140e28c39038639942a2800903661ec4353848728b51a9e59386a7245916a600a82d50332023416083510fe6237c17e85a9090e13a429594451a52387c1028c8719f6420c0a4814d22f516a6046801506a24d9c37a82fd0b52394410287290e5a3ff428080d51f6e32f449b45a9811a1fcc00a83510bc20b5417e81050d3a10e60b3883f09b2414c4138829190e1e9c3f08cfb23f63542082c2fd1be6321a00ac08d0dea1fcc17e82c1002a0b7c864829d0d2a1d8c5b480a18142178200ac08d05821fcc46f86f505fa00549fd8bf90cb21d8c9068eff1d32393c2ce80dd1e423e2c171843302ba04143608355051e10e410a41058dea2204714820509064d2462540dd9f1e0964006812d036613440a88c4a802b0bf41aa808d0dea0bf400a82e30a22142c16080dd09d24b040ae87f311be041421cc4e90dea184c30b8717094a4ccc0a4814d022a391c904926e820b0b0417e828f042903762f082fd002a3e2c04687f3014230e4732843901aa16a2050c167217e20fc08286d90d721ecc050401585fa0d5414e82c105fa023400a828f042a1c5c25292b3029a21646254015853a02343f985e111b2005436c86170e2e037236cc83f020a22b40c08a3b1ab6299206ed0bf107e1ae45f180a10d5210ec06e896f1c7e51ec4ac40dd81c6037463e46b9947618a455a40a1a78a2f8a00ac08d0fe60bf435c86f5002a096473e855110b238a444081c50a02041441f925d014222b200acf8f05820054006812d04ae070c3b281050a8a1b6441f88ad042a035495b8151234a3e5405048ad93ba356c4f0483fa59a2aea35cc08d0fe60bf437a883f04b239f42a888591c5222040e28501020a497435c483f9f1e0b0400a800d025a095c0e181050eca151436c80d5042a05448d292b71f2a1ae6a4191bb0143028435c880983022ad23d9c18108c6) (ReplayFast.packedGroup 6 0x3ea4268851909ee0e5c0478f268cab14ac09987c88c6f18dc3d845c98a3e2452299ca3114fe0c844f1414b83ea33742488d688273136c75481390fe6172209cc2b302720c8c32a82ff1e361bd429980691d5200548a781ad035e1eb480c80110a8a0a0420e85e1056e052a09cc2b30272195417f897a83470a8c2fa4139856e3aa400a84b3056e14cc32a80691d52196c2f088372332068c8b185af033e1aa468f81391a49196e15b86551d52068c19182ff056e14ac37a853300d23aa441b919922c616bc0cf8d1f0b86139c72e871722d5195626d8ea90b930adc7aa45958402372226dcea9002a172475482b709b6178438082b30d7e18c42ca81a305e636622cac59506a63a5a2cac2b705661652299cea90a6518c635086ab14a9136e1598ea9002a136c2e4c2b70965136e75484da8b530bcc4fd45a18116177c71e851889b7136c93882b70b2b458ca1d80a1034516360fc8d7481430bcc05044db9d520acc15b801509660adc290870109b64c4c312883722c646642f585af09be4844334881f10321ff43f7913d0b1a4c2434e91232269136e2908015106e458c8cc943b0bd641042d784df0dd21b243718829105e20c4755881b0ffa3d4c382858d2272136a2c6c65b132d14ce15b921289db17ac31844db94a628544e38a4a89a72a3471a8a9a887314a49bf43b589c216321d6c06307590e4e05b938484a7283c5638abf14d6094c52040a382fa272a04fc46f2405026e04d809f014627a21c8c52b1ef90de678986f886cf13a4728912f25164dfa1b1c6c909be2b6c279838a85fb44e44f242f789ca423217ac31d24490b661f38fb0855b2d8c5b28bb917690a9e3338d92852f30f4619849117d10a3e522831f13bd09c671d8e6100460b8c12b941484bf117c8b94253863a18a44d84225a5762ae20dbc6c90d421a7c7e241ab837235fa0d2c51d2115041622c8afe811b023450440d993fa0adc4c540c589c2139455b40a18d463e12046cabb1572299451d8379133d021628a8505081100560508323010a023417e801503c2084438b8354802b0bf4050832306aa021404687f3002a01a406280a11d52041419182fd0e2e1a7410a92f1007203fc07480f10b864d5c0d289ed15762ad451d832101b106960d29163036e50ec7ec817d281e18a44ee41a5934626844d3827128f2503a0a5c1a522c606dc112413990b20b62082c01501423aa4042808d05fa185c3f894490429028605080c5010a023437a82fd058209dc88091988143023400a814b1f924d9c06282c1010a09dc64986b70d3a01a43f984db020a09c405090bf02721b7a0a5c0c505820214046828705fa097a082c4db020a2aec55a8a3b156e26dc5324105a54e458c85f908a818b021434e808d002a01a43f982fd056e0e4406281ab02960adc978800d1cfa0ae472883510e321c5c1478f8b081e04120d5c08d002a01a43f980c5056e021434e829706a2052e9b38a09141a280c505929d22a90316046801500d20e442e182b705723bec04280d10fe61c0417e81ed06920a9c1928351018a4bc401c8c8b1b3603c4a20843b04a60bdc3da87770006147c0d58867147e29a455e946f158903169b385c3018a071461c81c3235e16842a285510f6204c407686c109d248fa062d3670b864724625814d00e601b40a8814b25c20ab406286c10a56200a062c0730c260312156c55f0d2a3984919934128710a9e00a808d056e0ae477d80850d3a01a437a87f305fa26bc8908297051e4bc401c8c8b001203a407880cf087611ac58690bf04a64a9c8454297810a023417e835504bf1c5c10a425393da2aec4d98ab4836f3f640be80c188ae279a042c253011a1bd417e808506a23b74295872906460c9c440801500d21fcc1609199018209cc1028234818317841918325036e30e40e19157018106de1918327064a06dc14881010bea017426d9163217e097c14b8993131e26844db89a6852f43040a341b785fa06da129c08d010a0d4476e852b0bc20bf43948323064a1bd4440801505720e449888c8b020a094c955803d0c95041608285e084a70054046835100d20e442e186f505fa369c1b18edd09fa0c8c3f98c4b029a05440a592e1036e08d491981e31e3106de16a820a810b023437a82fd1102005403487f3010a4cbc71781e10f8614140ae81b705660adc151925f047a189405b80af00fa3f9c8e19133007203c421d85e1034a458c1128a5116622aea112cff121e506960d2899e836f023417e80850f8606dc91e82c0836f023417e80851c5e3dec300815d03c21bd44d78f1b002a01a43f982b9219215442ae8f5b0ca63c6497441aba17e06aa09fc433086a0e4c74c40c18bea070c0048f310c9502160428ea9056e46640429019056e0054754808d05fa1bd444080690fe6030415682a3055e3c8416f82e31c520794288850b02ba178c30991b72176154c0e084d324de03fc276813f01e210ec8b18b1b036e27b455d8ab528da28ea0dbc83728761b247af41a3a1e6264209fc03726ee12a207fc07501d203c42378c008183021415b82b3011a005417e86f5110201a4060852b1cba38a425e84bf09ce0ac42e1825301fe046c01e873f189503fe80d81b70951030604282b705660054754808d05fa01a43f985e109b6047c37a888103464a9c0d280ff01e210ec8f187f70ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc431a875324ed0cc600a854b091201f41ae8559003e0cc491581eb0cae01f41ae8331270e18942368359116e22ac4298fe30816038c3398ca686630d241cf83870662214c0b08704873f222c00a80cd091215642a58621073e1784a08888e873f0d6448689070dc2217a0dbc72700fa0d6c8f694170bca189443b80f30cc604e42f088b7115621ac8fa887f090a13547f1832110ca12d40db91ef073e222a331c01528a212243314727891222ca27dc01500fa0d741ad91f309f51b8604a8cb28913122443588a323fe4ee236cc3171fb512263708715002a03341ae85590912152c17f920b0dea1b6430e85428e2b215c03e4705830e4eec43246e1914601f4443818b0312214c3ff8864896712cc6cd46d9802a156400f8b7b03d61b5e19394228d8f0fb45494669a81a192c5494667a75e221a331c0150ab2152c32bc62109f5195626e913a8baf1e2c737454390a6229c95f888e89f7005406680110a960e744118b5a89672d7465344939f761024234861a885745ac066439da43a084610880cc870f01f4234864508610d8e68a8d2504ce33320fbcd9b1aea07dc6e4433180fa2d842348f4686371c5c35f4213842607740664319872603a2187c6c90fc220a4836429988761a8424292af0926050c1ce853482d31b2497687f8819b05a44c68299143246a414c8a19019a198c7548a17061e47a214cc6630532276c511813927e50a6614c8169819a05a418c8a19283e0adc9e3431982d228ac06683130632285c75489da82d30cc44ed816923be28620b4c33113b603341b18a1702d20c6c5094169944e0d8c50b86cb0df605a45148f6f0572289450a86a3144614849949155168a112c50e8a1b0a86287a1b1c13914450cc6a0f80cc82d3033418681691e76276a0b4ca23019a0c3487a90e4819b288c513842b144a175c09c84df142e12cc4ed812b066228ac4fb85af24760e2c1b1882709f6112c22b845d019a05a450f8a1d2096286a198c5d70272285c26f842b144a0e1c1988a13273a27da1c3c5d70272285c36584df0856289433190f5145214844fb85af168a41bc1c38a1b143e3c1c50944b38bae04e450b88d70cc510ae51385d7144604e450b866300d228a426f842b14563f1442487ef2696195a215c5d70ea610ac5118139142e1b2c33180691452195c12d86a315a234d41b98329096637e432a86be8caf175c50a82b90cad10ae50e85d7144604e450b866300d228a429089f70cae3ddc2158a1a8caf175c3318a230272273a2ebca23144e286433486570cd228a42eb90e513b6199c19f8a250e9e36a2334ca190cd228aca558791272119a650c866310e621c40c48183131a276c9cb8dd3142619a451046678cc6112c22b845d143e28747778a1a8baf28640c48a190bae28ac4c681830f22276a2ebc5d71431195e36386628baf210c32b85d70cce1a9a2ebc7330bae198a363c5d710851a9e29092648d3f23c43ad4669862e3e7a333c4df144d198e49593e3131a288c0c089db280e4e6232bc6c9144d195650f8871089a111486a892b0e62286a215c45116850eae55a85ed15290dce23489c0827b1b540998f05027a4a241a19336827b0ce436a853b027a2edc099927f1e824ea408492f70dde1954295848724923c0c7308f2b1f6504f62748655090e2e6c215848709d22e6c0848399002604cc74b93a90a561bbc1d58e03027a4dfc37792ff0a56121c7818f2b26a20dcc39782cd0e790eae36a84e90a76121c5cd8109073220f40998e5725ee14ac7488ef726260ce432b8bd51f664fbc1d585cf059a0d9c45f46379d5245822aac52b25f10eae77b8655060a40341828f030dea0424295819907560e5c70f8b90875707840eb83051dee14ac1b382b7021204cc274835900fa4ea42518539029a493436390b10032071c43b945511be312c04e88cd11a2319446a43978332213a0c9c183148d042627484870266088436b85550aa6151432a8ef70a5604241b381931f52425c74d84d10b3a0e5c1d584a526fe043c0a68e470046312c1ee86630c6e03c420086f50e4d198e2aa85530a56121c389932c8c6f3d242408a0b09ef494c6e643ab8266121c27486d7032613442ce8e9b212e3bdc295836702121c6c39286851a4e37346aa8dc31b92073c3308a0a832704240c9871b1839064e77b852b06ce0adc252814d0c6e46d2084c13309d2121c0848e9b05520a8c8dc4109856e042460984e90a560eac0c984f70cc61ee48e4814d0782128a331c109182647541d544f79826475429587b92392200c30585c28327064c8f08a1887570adc0848c130dae195409984e90a56121c7d4909709a20e0c2ce83970cc61a7427b916b13ee312c02e814d00fe200c251944f06be289c50d8a25159e2b641d544f78caa042415b848709d204cc7d490970dae13441cb86630e2a1c5c609852b0cce13dc401930a8ccf304c2aa855309d214ac24386672926128a333c14d189635dc4fb4663982615142958487094a4dfc0a68e47189627dc8b5860b15ba35dc8f5864d0ebd042608482151dee14ac1b3465b8cb636cc6de86631b7d196e32d86670cca371232dcf151b69042677b852b06ce185c105865b0c2e183400a813309d214ac24384a526fe04247d4850923561caa32dc6550a561c5c38a8c1d09ef13a424381330442024436b85550aa6) (ReplayFast.packedGroup 6 0xf861f08b811716111c5cb454ba2e21efa2a1c189131507660448e7f03b113ee59790eb12d113b6a0e89d8896b1d8471542ad80620ab2249cac1156a27bc09c94b6886317840188a5314ae2944292843101a22d4c77d8c86886300c41758a51125e296409c870b148a20e45cc8eb90862405c7d1828e891330247c88be0886300c451644218a321eac29d865287ef32fc65a849119010e7e01885e10c62295a0b5d0ff17ba05ac70e4395a1d20b1c7da4145802a00c41ca87ad28560d4c0a28353002a0e5401887ad07ee0e7c7cd926d019a19a4a1784a709d22722198c4211ae60cc42488cdc884307e484c43f7872a0054146414599da051462f439fa4da0d4c6e44395a4da0e1e00a80cd06a63fe21bccff9019907fe0ff8dc704ca36121aecca504ca32521adc0151a4203321acc35b06b20d74221844d17590d764c1835b92f20d6c225844f12e90d6e4bc897308c62ea21accbb3120611645d54331a46a3242184cce71b0620846d642f5806e3dca14ac60d019907760c981dd110507de29084df0e1107760fb8879113e06640cd88af052a077445a429585de14849218ea910fa3ab435188a883ef07dc0c4889e83ef0a540fb889f0332066c43188a910d2062c428882b11262e0c45a86c902b64e5c79d943910ea0c341758e9e83ef21e444f81f705ea0bbc0cc819b114a21d40c1886923ca22d465d8ea910f90bd644f85c103064e5c43441f783ee22ba14ac183113d07de92181f70332066c45288b502b61bd4a1c82e905d60cdc19d887d197621d20fbc199033607768f29242836f34244904197833206541fb90af0199064e0c9835303260bfc43c8015019a157c0cc8195032e15340cd81b703ba359c65481f7052a099435e8d5283ef06640ca81970336359c65482951a1507761a78192836f06dc476855f0a9a1af447586a31b9d06de09c889e83273c6c00a80cd033206541a88ee0830f2c4c06641238d9a0bd2079c5452259027e0c4899080fb001c0cc906880430e5405892308033064c4ef401194a2005417f813900220064645802100d7427c1ce4021827200540668a63119228b200cc0150022379c06682ff003245ac82b80e88033005406682ff0022379c034807900d5004600c80210baa066400a80cd05fe495c0348a510022427c29584e926a21874398806b8b862c6468840218032005406682ff213e42ba00cd25714a201a400a80cd05fe0044274943122d500465278a5914a627ec52a851d0d9241bc5a28a4d286a2922003c07d0a72004400380190fe6228c09c802110d61c54429818710ca13a49d64021803247fc003401980320044003852b274621aa00cc8ab008e214c0bf8886800f06dc003809f004200644554007800e027c1ad807d06ba01ac2f280f3115636944354007813e0d6c03e835d00d6179407980d1004222ac47b80071171027e2a581b7013e048c2ac86190042229c459888f0bd21d840ee409f8022027c03e41dd9156154c2a585bd22ca38320dbc8531146062c01088868247008445180111236199a010c8a3116604e445584df002a15642a5887f004218844478123114e44f43fc87ef247621ba091c5211156137c00a80cd00fa13ec21d84710a62214c3fb8187220a21ec4324021802201f41ac835d0ab2152c2948492803f1f9c2f34011836e221c008887703ba228c03e835b0bca2dec42a4011891206dc451801106f20e1c2108019873e41da008c38706f2048c451807d0022369445d818b10b602d483b4011870e228c1bc84df066201f41ae81f70862505c9c3843b0a621fd475c82d90022006435093a48033228c19884df086210ec29887f90fde3e1c00c8e35262623a200cd31311cd004645184890022008400f8019061223bc71a88fe85b30c5c7e241f7870e01f432081b709121a7c312837911460cc42ae854b0d760d640fb88b71c023f8c18b82d8870f228c1bc84df02460e1c31284b5111e229c805866a896b0e1c31288a306f2137c09184891232242489e84570ff6206c7b488d2870f228c1bc8489036e1be41c3839f0843062c430439f80fa0044010801f003202d402388c4870f1be421881b709121d842a581230ab218641bc855d0d7601f42a98387016a11bc2de88c1008e391435088bc870f12240db88a306620de43b0854b0246156430c855d0d764e9410b86f91e26137c218843b0a621fd475c86a11c220e1c48284212502242a1c3c5e9031621721bcc2170246228c24481b700fa0d642ac854b121a247448384d5070e18643b089171f4e44f42f487f50ff637fc75c881b06c2108433588fd123e1894237928106f10e1e45193b100fa41dc05a88c2824722ac03e81dd08d210c4312835b024612240088021003e00644598f4f039622da198c4890a3a148448741dd83ba07de24480110042007c00c88b311561a847a741dd836e12243b0855d0a961aec6e741b7914600540668727036e07742f588a683bb156400a8489036e152c30d855d0d76371c1988559002a007c2b08489036e152c30d81f70eae2d2c0f580cd0022238c01881b103b907de00a80cd0aba152c24486bb0ab2007c70888e30062409c0fb4331802a15642a58489036e186c39380cd0662148403e83590816119c45588a709da222a198c015036e15642a584890c36150c06641b78e4e15742a58561036e)) (q (ReplayFast.packedGroup 6 0x1c71d4169800e18420a1c0070ac5008e0038022824f049c06c8ab9052600444cf8a51238e0bdc4f6831d1f4628ea093c011133e294406c8ab9002a033435188cf05e629944148eab0e0e16ac2f18ab508ee049c4f68c630655049e35184e52232189400a80cd05e6233c4148eab0e0e178c2d58ab508ee1a1c3448e9d09de209c41d85e105ee0c343648011024e0c8451d920f15423c2c5438ecd071216ec96592588207040c008812b82720b02081c007027204ac26f80cf01b23e8c193879f020629ac43e8a2f14c23e343178f812231040e003812b0062033c06c832702723e8c9c484df02d2040c7e288490fde414c7c08f1b1f19040e00380cf01b204ac00881391f460c9c9c481690a421e7c0a186c9063a21d451b89f91dca3e3483783d3097e040c37285e082d32904a5289b882873e8c008813909be264c4d2898f24d621243f78327000e00444318f8d1f023e1a095c011019e03640958139132626944c48f1110921fbc0a1869d0d42178476689972042262a0a1c0110272264c4c48f1110921fbc36484df0dbd04ae067812b002239d406781430a42004406c86c9002a03340be8169106e17ac5a287af13ca4bcc2f04169819e03640a1817d02d2004432f81030bc2466459191cf241e27a40c987ef1c36408417e41938a421fe48bb92f313c905a609c89e0828700447aa412b81b2004400a80cd01423d5206ccac7157600444d3817d01b227d41938007027242fc45a85211f1a1e7c5088f811552422c83784451582384c54740d9800e04e429084df03ba27d45368a5926960c9c42b88311f1a2aa43fe8eb4819f2a7454d8a9501b2033c0be8a9713ce040c2f080070272270c52f8a351646280a081c6a1090a14842728015019a03440b4830f076a42543f682990876040c0a1853503961ebc20a85ef05c103660088998819f00444cc8a9d1536139436486e9152a280c26d817d0a4216bc52f89e720de0e2c18e8fa310ae28da034cadf14d1006e5448ab5157a2b04551851d217e3fa2008c069003605040c980cf141603645068efb13b21b2c3f98a11063e00447118eb10e7627e42798627168a281459f8a008023006c06782b90022050406c8a0d032601a426f8a0b0d960774424884d0fde1ff43e68ef3227a17840958a00819f050400d80690572064c00a80cd1416283c06c89fb141a0bcc2f58521019d064e00d8a0882571cc45014069800e0a5c0c9875308ee0ae40ee806909d20ca4488860729361a32034c0690036283c14b85e10036283426c82b900d21afc23b81930ad61d4c0a0801501b227e44fd8efb06520dcc85a89d906aa0a3c684812b1e1d064e1bc801b002a03340c985e114220ae450685a91075064e1cf82b903250e7e00382970a524f54274848708ee01a400a80cd269a03b403682b9056e053441a8ed11baa4b0c995903f1cc22754919904300fa474c1a782e886f301a400d8a0e852f01a400d8141057200540668a0f1412280c06c89fb141a14842f882f3019f137c90f401b852e0bfc1bc801b052e051426982b9002a4ac48938353019a427c69085d50c36160c21c834f05a23eb415b80cf033e34e41cf8d4486f3001c26982b9002a006c84f82b7052e05141a783530856077406686fb0e921d1c2e787c50b064efc218819f06f23502269c29706a600540668ff900360ae415b8297002a05141a9842b162a50ac0d785451786317c6aa81d11b8510c658c8dc28857077477385c300f21cc4593878f0be90a5e00d8015052e170c03c842b118e39ea215c01505720a5c773842a852f0a5c15b82b90036005421887ad229e50ac0d6909f035e379c815800d0a920c9412c80e906aa3c848c48e2920721d5a218c297003600540668d110862312c72a80e8886301e41bccb1b157a16c4545429785720054066806b215d095e6de8d930402327a067c031002a03345298a570bd610c200dc2b70572001c00a80cd03ba3bec12b80cf065241743a992691c5619041aa828f06f2006c0038efb019e41743a983291c56190400a8355051e0774488938b04ae0a5c066437980e64db214bcc4b0af22d6a00dc06d1cc2502c367801b234e2e9c5ad428f835a300458a40cf84ae005406680cf215e033c00a80cd04ae0d4c69040cf84ae3bec0a08015019a3e6c0d6806b213e0a340d78ee705162c54a158009001600342a28549069e0d4c5e1913704b251040679235042e0a3c2db8d731ade358c0198cdc851f0a3c6d442579df601a400a829704ae3e6c6f38ee70f5a453ca15832520ba20749a68e170bc20de4147856886f3178400a80cd0b7a0de41798ce086f317842698ab884af001c14b81dd00d20054066856106aa1d4c8e989cd22d605340a8806d00e61a0473080ed011601f475e8379091a02dc12b91270bf23b8c7cc8ed10bc218c42de8a56851f0a3c52c45bd8d521aac561456186a2157e00a8d7701990e7e2f08ae5073e2eec318831f14d50a5e16582d103ba0a5c0f3837906a6005407880e91caa08cc2af909f0e6d157e00a80cd0d0a3b9c7fc4379800e05347624297802a1d9c00a83531eee379c168806906f23af4005808b01da03a423884770cfe05340a88b6b208e472425385e10a5e0a5c3e74379802a379c1bc455d8e3e1d722acc2150855154e17982ed14f9153600384c9098a01447308b0f0045) (ReplayFast.packedGroup 6 0x9c406647cfa20e03322e6c5cd01991f164d780cc802b005406647c383da275a3dfc1ed1f311ef698f80cc8ef307b43bc47b983da47aa3dac1ed239517760f685dc8f6707b467147ad83da1eb23cfc1ed214d1e3e0f68c128f1707b45d043df87be03323c0d33f01991df67ad80cc8ad315a40664407880e03322b1c56301991dde0f68ebc8edb07b49834767a1b203323b2c1ed2855069e0d380cc8e9307b4a26421b83da086a39fc1ed28111cf60f68e428e6f07b4765472783da3f4a38ac1ed26e91c2e0f68e548e134ae4066470783da4642242c48501990a2e0f6828a8e0b07b477346f983da4d0a372cccf01990a360f6828c8dc307b49c046df83da1df236dc1ed17391b5e0f68e8a8d9f07b47cd46bba03e0332356d36701991a7e99780cc8cd707b4859466983da4c9a2efc1ed0bbd199e87d80cc8cc707b4800465d83da49520aac1550199195e0f692928c9307b485b42fd85fa0332323c1ed239918d60f691888c4f07b484f462383da42a2310d0b10199187e0f688048c3b07b471e46038c060332300c6010199186e0f68e188413082406641b583da06d2182c3050199081e10380cc840b08140664203840603320f2c1e5019906be0f681ae835b07b40d645fd8bfa0332307c60f0199185e0f6861e8c2b07b431041eb83da07aa10ac2150199083e10780cc8c27185406646118c260332304c609019906a60d480cc8417082c066456183da186a185c1ed061507860f080cc83c7078c06644e591020332263c61701990c9666280110649128686291e689270c4c8734325901224fa191c015019a129c1844281850229e477d89ee85030a04560879113dd0a0639991a084571b349e787ff1545073695180228377062c55a4169802a033417f81b11aee06ec0b48015019a07340fd81b117da0bfc857916b23a21c748f583911f4623720ddc1691df60e420b4c1b1002a03340e681fb05fe45ac11590551a4605a485785d50af2065c269832317da474437a84e50eaa1c5c38e8c15232a170c73d85f924aa47ac29b81e703761844463422b85fe05a4191835502d20adc17f81b1002a03343aa8d1102d23aa41e24169802a03340e681fb03622fb417f90af22d64744272871d23d61c441928d190eaa08ac68887f3032e05a40088efb092616bc0b34169864a0bfc00a82c1078a056c880816b21fe42e470e84c704a202441169189099a16940b4422b802a03340d882ff215e45ac140859904560712140c015019a07340fd81b117da0bfc8b590af0baa065c8e884e50eaa1c5c38e8711182a415442c8e7b0b8617e425091eb1a4614dc0f38325048a17840dd80af0ac21e8c1408d1b09224acc66641bb8bc2005406681cd03f60bfc0d887f323a206ec62380df183225120ddcbed078206ec68d8037092233320e6c2ff1b360bfc00a80cd036218743118d17180645ac85791d10eaa1c748f58325039a34444c281cf1a964d0c88190ff078b458c2d78cc4839b0bfc0d88015019a45ac38b87551a2e46542e188591cf6352c76681cd0bc231441e2917918e233849598f8a8c4706c417f8d17002a033430e819f05660adc7548e748c3b06c417f8015019a300c857916b23a218746cd871d23d63e8c1c8461d85fe18743aa8d9a8c3b005406682ff036235dc37a82ff1416187488083908c3b005406682ff036242bc8b58c0323a21c7449480950dea0b6c28c8a091406118c1fd8d9089cb005406682ff036235da20ecc4103ea313a184c5e1046b08d467042818dea005499e90ca829742ac0a58ce08363005472981b0846b419410090988363107411a801505fe464440287010dea0a0415c82731e42440476e872f07221d542c29167198a458c0bc81b107ca15cc2d785c306110a0611a828105fe00540d781ad1e6a152400682592195107611a82ff002a1bd416f82e504e63cd2184c3091b8108d600a82ff06a24e04573828704e6002c11a87288297052c84c4235802a0c9475e82348723251c008919887171bd436b4281802a0a04159909e8503005472982ff1ef60cac1598281056e39d2140c19505fe0054066825b2702427c77381af035a1eb48a787550a8a152400682810bc20e2c12c86f50272107455b8a950d52282455a85ed11c90e2e00a825b035a002c0d78547229e427c17f839d19ae3c8471440058c4600121aec015019a3e8c8b581ff9bce01aa093c1ff06b903662ed8142811b033c081808d01b22ae43748011133e27b42728a09024e299418f8fdd1f3e0e2c34e85e10b663b3454341278566049a046c12700223e8c159808c800f001c1c84397800e0e5a138c00704e11076003841c8177001c05d40b9800e02e2086c0070219184600386ac8c1b001c6e945f1800e20922f7c0071bf517a600390748bcb001c69945c1800e19722dbc00726b116ae0038fd08b53001c9754377800e0dda2b5c007172515a6003919a8ac7001c8a64561800e1b6a29ac007258d02f600380bc8a0f001c48844ef800e192226dc00725ad134e0038e72890b001c8ad4431800e3f5a215c0071ef11056003902282af001c0ab43b5800e3f1a1cfc0071b450e26003850686f3001c9134373800e3892190c00717290c3e0038f9285fb001c96442f7800e20b2170c0071fe50a660038e60852f001c7c6428f800e191a088c0070221072e00387c48327))) (q (q (ReplayFast.packedGroup 6 0x55453b80150376116421f89671db609a20c0c015055a05540dd860f170e2594141844d170a3b6c0c08aee83770c940dd84fa864b0c944b4845b15690c9622c845712d506ee0dd83250a6e42f45c443258ae22e344b541bb956a2e1c29b857082ab00540aa8a77048a055415682071cee27b20aac2ad002a0d04192815503750c9610382ad002a39dc21d8325087e4a3c220ca73048a27a2192c60f002a0c920dfc1cb209106ee0dd833d0969055600a82ad087600c40df88cb10760554059883b08762e940784155802a03ac0aa8860837f0d0432f82ad0876110495280b701d606fc0aa85f286830ab421d803103ba131c38f8563088e115c22e8441016e38fc54042ad8b3a149c1568645068210ec00d846308ba4a3c00a89350e721d76493824512651ce644d89368ca31944231845f15f519464a4845d12a116762938015055a10ec54a8a7707b209149f389ec8a4f0ab4322843b0a4e2ad422d928f1279149e15686450682115c00d42ad86820ab41f084470c4a178c17580150b3a2a5455d8a7715722a8429386e9048a110c41c89ed127a3ae4059883d0e71167600a859d087e29c400c8a9b153a07dc54c459d952211642ce824512723e8c4f4459d802a29ca223c29500350f861f0844188ae112c54843e1952a110455042ad8682183c00d801508760ab411d80ed0676111a156c3410b9e183c10b820723260f8441d85cf0c1e194c00a84470ae2131c307875d003200c481f8ecd0b3a0ab46e7459d88c6112c4ad897d03ee2602223c571048a13bc231844b12990f8630782070682173c8c986530b3a164c00a843b006202cc1f0844709d6174600a82c4888f00c422383d08683190c21e83408b532b541228b2c8ae315c45c5844f12d115c6231844b12cd13be42a844f10a510f600a93008683190c32885cf087600c400a83410c26216421e8359088f01e416243418c8619442e7803103ba00540e585a909de08ec42d85d107c20d04223885f156a06042b88b4912d5217e21d885f10aa113c076885290bf10ec231844b12ce03ac03c8c0e888f2bcc578844b15e90d0600a86510c8600c40ee85a907c213bc11d834108760914223885f10aa113c42980eb10c301e415d485f8876118c225894d01d601e40c489ac888f10ec55a8b05089a06244a891d713410f861f08245088e2ad457d84451609111e42f8855088e2be242fc45d08962bda42dc43b098e03b41ac48598c2618449ad843c90ab2c0c1228b8a90a7253c1228968814b0914052484f957a0ccc140421984324df22b8c5711569205e1548240865b043c0114245830646f49308ab6837f09041648244820700c40ee8207037e121200cc03114a2216401882eb0032214c0ad885510b600541938efb02e6295c7ce809d016a14845268103065a23e452986250bd6112c40b41038032214c42d80311df63e740ad832702e602cc51680b5149a3aa4522885910aa29647df810314a900660188161003200c44278c8690bb11d4a4f485b90b200c4523485990b200c452a485990b200c442d8a590d920bac0c5892f10ba294c93c8fa31459217642c818900622644097818b125e216c52c86c905d620ac5268e1d272e0c3474f8a2c90b72164018885690b3060c4294857867e3cec04f485580620bfc52348538062277a427c0111ce9034e66180d3193919a633485909087367c6a782191ad520fe96881528fc71f8c39f483d862620f2401c58510052096769899a8c6f056c19d90ca827f1b9409f8fa3104a056632c801b1746373209fcfa30dca11ac05a83d91c8243dc09f8eb302b218dc2669182904b209437281b10ead20f67978a64907720ec5508447150d20ee22e844b150520de6b98dc703f2329241acd631b0a07e464a483386624192416c3b502dd2096372875e85c3153c1ed82e082b305645be46e588ee03b4372860f0b0a11dc411c7b501e11b96372861f268d1b9605380ad032a1b94020802309423942410c5852922183a40ec925157520260c489968f9b14f486b8637832a008c020840889430a141398fb487a732ac6408267197d0e2e6768d8b04ce373a192c17d13cd08ae4f38a9502fb060c538412985d60bb43b3401b8376006c77d83d28037268455a801b02fa0e2c4f7401b83762ad409c8a67134204a411585e11582229417f8abd106e0c9451e831d0942209c3fa921723c6169c21d91e710ae0c9c772801b052e12fc2669442894304e453386cd0f4e3ae414d8fdb048e1b9c8804325937e20da115cac103762ad400a822b14a60c944f7853d1df62af40508abf064e056c37a82ff26be0b9425085de864b06ec0b08324845706ec11583d3864a27ba115c22b071706ec55a8efb158204e455e815b23ce43141e98a0a845706ec55a86b70a563bec4d0853d0062121c00a838b203a1ee47d18fee837729e40dd893f156a22940c189ef04562ab43069322845706ec31b8ab5030627bc49f822b114a06244d093970ffe28f4086801a8c6f18dc55a422b956a06244d08ab5030627bc75481bb156a060c4f78abd14a62b0449f88a514ce4e5c51e822b10921fbc3e6860d155907b60f68e5283ff07b40ff480583da351a401c1ed1cc51a3e0f6868e80d707b403545a183da16822aac1ed25e903362aa80cc8fe3442c0664007800e03321cbc39701991f9e82f80cc84e3) (ReplayFast.packedGroup 6 0x13ac274843d0032005413480f1014a00d44f689e713ca27ac93989f0825b00c400a84c5099204cc09681a3059a096418282cf046e4a5a0d1c43d01f6082400c801504fe060207dc0fb03460054a3941a381f600540d181bd9d5213b20d1c01501f64c040a7814d0002082401885f505460aa40d182690a7a43e47d641a384120054980801901e2076c08240fb802a4c040ec814f029a052400082070412178c00a80fb0e4a119413e81bd013a0c0c29e91e5034617d400d82eb13f2094c4fe8a11141214845cc430383b2053407d801504ff09a407881db8e4a00c401a929e837b03a47e0826881f707640a680010412005418280fb037a0b1c16682cf06064acc79d8ff5252e1d8c0ed823782062e7a0edc01b0a722e8c61d41bd841205520d1c053222903ee00c803101f6308a0aac019020b349c6e782651b1503ee5fa8265187903d62298b80806b100426383e5040e082400a803501ea349c6538d751b62175c0c640f580621afc00c82c5057a349c6e7826f04ca33b46c5814d034500d660e8487002a100c2008001041200c401a82c509d2128c741814d0be900d6247840107ca082469380351b61000607d8001029a00dc0188015023603d494140018002041420180fb0062077400a81db029205543e4810f017a00b20aac32501f6076c0a481550002131c103803103ba06f435f8eaf203215a20edc0310ba105560188015058a08240aa8237189603ec0a4814f002a000430784c70c26180c08281db080200c40ee82bd068215a4329848b0da209fa1a0c0150c9e2b2c240931b057f46cc566427f8a723a220edc03103ba076a11bc0fb029e041400086030c26183c01881dd002a08dc2cf856904fe4c044e8427f891614e42138977057907660188015057d0556000860f002a184c301930103b20414103803104fe055400a8031058a0004307861301f605241928eaf0b7d0a866128bf704ca30fa13fc59326d2194a0ecc03103ba0e22082c0010c06184c263860f020a005401881dd03b2076e0e5870c83b315746dd40fb80020054307930101f5040e2018e2081f7000430184c70c1e082400a810308060fec0ec81db01f615442458699059a108207dc0010206100c2008031098e005410482070c1e07640ed83fb03ba15a4163859f0c9e08f407d827f054a488213fc031072a096207dc03104fe096415f82cd059e03ec1ab82a084ff00c4152827f058a0a860a980e704d109fe01881dd048205442758043090223d41c9424180620b120edc403080200c400c81db030107660008103080610042638209003200540ec81810062076e35f84a309d20b120ecc207006200540aac1bd0579040e0008613098e04141048031003234f4680826f04c638247258dd88003000408186750ce604146dd410382aa081c0818551037a0b1c3be41bd85460a8411f410382aa00040188015058e040c15e41b7a8ba33b20aac001037a0554340867f042e06da0dec00102aa19d413f82070062005413480e7057a205c12141b7840e08246e18d27194e35d462f81d9280105560db801504fe055413f8015173d06de0828209003234746c0826319c905560a6889680030004182834104fe041410480190062005494f8155112e05345cf400180020c14962402d863209a2013c015112d00060db820700020904121801505520cd2000c3050682082400c8031002a00043b0929f0301000613f8015112e10d40db830504fe082400a800104d200640a68149252e00c40ee80a9015e16dc7de9263277e41242ae8d45014a2c1a000c305029a052400a8435254a09fc1048027000206f40548268804f009c0168c40837b00c40ee8019189609a45e181bd0b6e1afc3b080a5160e373a000c14d002a05041cd827f042e081c2d484111c2a06342b285410ada15d4a0d843703b61e743b8800118da468c63944379af2468c6bd4411802a09fc2d48305036e05041cd8341042e081c3c4878d08221dcc21b86190b8e076c627941b000110de2758141073600642c18581201e03449df800120921574630826518f106de18292a5068200542e7917f255a160c0db904d047610d4214897101ce194c87e833505631b5415841b7802a06dc19ac031057906de182917f0b02173c952834104fe081c1048019002a0cd411e81bd086e1574329818104d203a42378cb0830306dc0c04437855e1c320c0cd310302378221ad2d909050f1e66c80e718950d0618292a5059e0b1c13f8207002a0c94151823d047e173c7928653016e09a2192c03105cf005415e42ada72e0a0e7d1854a82ab055469d8d2b04ce334a0aac1551bae098c67f427f9f4202cc00a93970a9506061378cf682ab09941378cf0820b09fc0828a95050604140c0824502aa0ab421d80150c1e2ad4230844f05ce13bc29b8af885cf22145504283820a055449e41058302062c13f8155126e04140aa8b0b02aa183c49f4105855a10ec08280c3086a0b9c21b410584fe06041228155055a0a0c3288537020a252a141c27f030209140aa860f0316252a13fc181048a0554156843b04fe0a0c22c83251c5a249a192c283087e11640aa89388507055449e827f0302091422d8443156a2a8476d89ec84ff05540dd827f08aa2a1a13fc155127a06ee22c8451126906060aa8015030206ec1e3845904fd06ee0c08015055a)) (q (ReplayFast.packedGroup 6 0xb4401885271e7614ce19582c08a4f0d6c27d8341002a00642ea86150b02161429382250722059c0cf86a31a89149e00c8581002208749fa8dce89f70d6c2ea8015068218542c28d7689df0894008821c86830d6c1a0814509de13ec00a835b0baa0d04668857922ce19240a287f30e223444292832703bd14961e28011084d13ee00a835b0baa0d04668857922ce051427d871d0e22344400a8b6d02d20ae41e2852511ba3e8c193816a8a4b17546428bcd192e1cfc8ae870b1f4113ee1ad8341028a13be8b3855e86830d6c2ea834105fe002c30285070eaa157a1adc4ef06b613ea0ddc1bb1502117c49b44ef86b613bc13f42f3802a0ae477d82f289df0054347835b0b0a141c29284ef050e1af2292c01504e6189a277c1c909dd141ea48801486b70054018862706a60d6a27ed12322c61a8c55c44fb836209fa277c27f002a44cc020803d0296178225ac32905bd126612e8e74890b0a4412e812a819f0d4c13f405980b205e2051c011019e2ebc0518b0089070894351816688cb004402c43c5878a46620b5c5df11f618740b54437886e2c2c2278aa0888f41e4254443d9c3a23ec1da42f3990e0bcc1124437961624f221ac1b11cb5109e0b389470b5e006a210c585007a524220ac5df05ad0f7e2d98c5886e306b40d7800d06e104ae1ef8c83025510463bb800b22850fa66cd8595194d0f7e1ca812b01a23bec7ce43998cfe15621cac09f148d04ae04f8a47125e00440958a508713022c3bb41cf8e56073c394409fa7b2294404f815b1d5229141ca8a5906261b341c493ab0ffe4d145168a4d013a18bc9e7884b0f4208a44fd439590ae2942043c4d50a3a478c94d87f70b4e1f840434393902a207c3ed87fd21da13c47784389925e062c528437986d23b3458b8f410d5e0f6c0a142e18a8e0b8204dc0d101350dde096853286c73bec30643418e92005218ad31d04fd0c0e29287ae859f1ecc00a400f8a92003a166c6db000100d60cc8034857717f41ef402180da0082157cb5b041d0aa63938000853b1b5c000427fa15e082a12ac19b0d2a050a11bc08b0bb9082600882bc840f2e8c00d400f801e0dda0feca93153e2a1499d9024839f1bc421541c98a0607220e1d4871461070630f88210815068e6348c790e0631da0c6c04900f9007e00f8fc4825b04b4a578a42825b0c5418b89f481b724d44948941128a250c27185b31d7d034e0698c5701b63112082c1051b69034e0698236820b07f468e40d9898e102a039cbbd177e146202cc08d22c500d62c980d8800b18d4076400180e600c400a8001000a3cec15d40059d5200060008035052a00c40ee85fd0c1201cc0c68059000a197c1048019025a068c12289dd13e627b44fa831703ee04146d041a38062000400a8035052a07742fe860900e60634299875b1b5106360e593170a0d041664c8d190b1e3532040c39b0101016601a8015000a00c40ee8059090a00c412a82bc80e70b1c0024059800a00541048035052a19f42a8860900621af42cc867f058a01640a6918503b617d44a3405983460062026c1cb23b900161928005006a0a54104801504fe349a002c005031a01cc01a82950002082400c8015009a05240a78059038646b40e382af0552168c9d092490eb6041202cc073009a053c0a4818d006a00c40ee8059064a0abc0e093a10d361212026c073002a3c72002c18d009a15b41038019053a073c1328d73194a372c0028d52839f15b46a48d87192a358c002c1cf000a1e248c5429d831a00d410480190ce6041213fc673037b4c4c3ad418d831a005401881bd05790636018803500e6119402685a70002081c1048015053a0a5400a82a11d061e5c284850b05520ba2026c18d04fe013400c82cd04ca3702166c18d04fe360a026c18d04fe013403942a189321afa026c035052a0004018804d207e071a026c04d00a600d43078e390bc6490401a860f01d60f346d98c9f1b5a381462c427f806a00c40ee8599090a122c33e80730002082400c801504fe0a84741814f1e3909fe00a8035052a166433f80730c1e000401881dd1c721afc8d882c5233a071c24e8e6b1f56004c1bc418d84fe063401a867d00e6082400a803126f217d20c6c0350cfa19c4039860f040e082400c8d751aaa373408280051c721e240c68db084ff09fc03980350c1e081c00c8d83193e35b41328dc11c7236b42bb83e9292a082400a829d9896053478e427f84fe00d433f867d1b7509fe01a85e3248236ca129ca93127611642218bb083b33efc539407380e600540c0c0311e8501ce0c08465006a0a541048031002a01cc81f91270d7e0764348889709d209a423890431ead036e06b8c4081a7036c069423798f6330a039c015112e060423280350062005419288f500e609a20ecc0190a761d6c5f540738266183c14a81dd01e203b47bb806d00e6105481f91270d7e0e6434884e919ea13f42684181806a182414a82090062077400a81810a6a4c4c15e418180321d6c0c040fb86c603ec66f826519d503ee1318d88806b076401a80fb040e082400c801523ca15740db41d9802a4c0401a80fb041200640ec81a283b700c416390e91d5209620eccfaf059a0b1c0b84035802a225c21e8015006a09a403c8269014a170c2e28dc2825b0a8c14e4035825a00d20d1cd2711b633b201ac0fb02a6) (q (ReplayFast.packedGroup 6 0x15242a3803103ba00642d3835306020904158867706e606f41ca89ff14f629bc53b87dd0d5238d42228a7120e629ca1cac133003209141ca9325105220c43f087fd076e4ce44f643b780321aa4122848f0a3a1fb41db91771d5227921dbc2451d5252148398440872b091456f42b18b4e0d4c18082e9048215f42bd85490ebe170c427836b048a2b7c2d3836b048a04cc00c932510521f841ca89ed0686076c39a82b0872b13ac00c849702020edc2448b9a86d7006401889ff14f629dc26c836b264a147408088310ffa14c4231922f126509061a9824086030d4c018830105890dbe16582ae86030d4c174857d0af60c6433b81bd0e424dfc18043198ebe1d8409e8301a826091482c42e980620d4c15e42cd94b606e451842a9806206b2150c5c50542011c55e42a18b8a011c54585b114190a762a9839485133a1466e4259803216f42f042559b8e33a41338d84847f09a40ad879100624f7a119c65b003500a60148d5483e308c4119874a828b1acc35781090285043e55b80a18316250202bc7cb0a7d00b601683050c461c6c3928ff90609015607480d501420914180402d805a3c74144802d00aa005414686bf0bd20d4c9508ff9053a0f9402c815b0a65015614492a1055201541b7801480ab3c74016c2890d7e127481f8e8f25420a840ee814d0292043c08a80bd00aa0aa40168145002250647388b5680ab0a2435f811525e2015418580010f79015614486bf021e01542bd86bd082e045497881dd090e40fc150801506a60d3c15b90c303e2079c0118c1d176d015614486bf022a4e5c0a681dd063209a414486bf022a07740a683190292121c81f82a1002a0d4c1a785e9051a0adc96181f103ce008c60e84d100ae015462580d504b107c60f882af00ae08fc14481dd0b02301c349863f0c72095414e8675059a0d3c17485050a2a05747338408881b0b2416582d10fc50e463b384c718cd084e0ca819904250e1e9828518820b04146c840a38146327206dc18b01b50dbe146838686b7042436040959266025453841e9833207a40df434d897a132c1e58f968693072c3a240db9286036c4a241a58d920692050c0a112d90c06050895285d702844a242598142255210ccd0d1a7e0744624419f9b1e31446c980291a9504e65e68c0303f62fb206dc1830692152c493819f027224c48a888490fde0c4c09788510a421ba43808733043224ec08b84e902a6250406d807709be3e1c3b790930d3a24dc767843f0a0a24e40b7907b01750866498831328f9067e15a81398432027a050c93d02720bfc00a8019128602844a04139926624f409c8189124504e60cf893d00620bac49982ff1df604e44a1892712621ba475888471d562cac9b88940833f24f400c819f128608660fb8940833f24f40c189271d5224f40c18927025e488400c893106261b3418286f5127a060c493815b05d61ccc4968cbb069a006c3dd87c11d721ff439d93cf0c4a24e479689370caa24d4494819f037213ac097815b0062077479d8ae9058e17bc1458f0d1a1506462ed868480e70064288850f0a1a122c24684c10986131427f84b717ae120c0398bd905960b1c12c82a317f62f4c10c8bca8127123424383010062024c02086cf0242405428684ff000210341de84c5096e054c180809300621b3c0c843018602121c2458d128603024c30f8093090e405428784e50126121c80a850d09fe1f9c04980410b16141c1ad4191890e0c0480a409381260a140c84365979a300c1008c108323024c1438190868319fc8b3419181260e6c60b8be118120d943e3878523b209cc5ff409389de1d940ca84ef0072130425b92b7079213ec101809317f64c0c15983410002149c00c80150916123426184b704d215ac0ed847f06de120c1c8865f0321024e288850d091a01bc07380930045149e00a854a89f713bc01c92ab09de00e40ca848d073a13ec03881e3004513ee27792b70a22005426084b7079200e4262889702de039c90244ef89de00541599239058913be25b84c10e0a0f3a241cbc917b6099c5e8439197ce30dc1338c2086df30c45f28267183d0d061a0836f0a1a13fc313840e86830dbc1a084730a1a13fc20780310b0a0e445fd93b50baa396c3b681b10c9a1d7c60d43c797f60e465e681f518050dbe28684ff081e131c00a834108e60d6e3b08c1a8603005418043418a1a13fc20443018a22143c28684c509fe152c44b84751d4605bc05687cc856700f45af41f197fa2fbc0f88bce84d72a5404a893c83bf028c3328d9703f6348a051cd9103f63472041c0a3010604668b1801102cd020e05180150682185c1ad868f0baa18542c284fb0d0216042bc83530bf2077c0958327057223ec87f8e1d0eee3e8c1168a0d097e13349b994412012020a051c01506b617541a086150b0a13ec2c083530bf2028c2f0852f0d4213bc1938f3b02b605cc0b580b30601028e27d8351002a0d041ad868f0baa18542c2858309f616041a985f903be04ac1598199014610f408c8446814700541a0861706b61a3c2ea86150b0a160c27d87530d0216042bc83530bf234440ef812b27361efc0cc81790722028c07880ed0b6601242f9808b071202dc1e3811106de452c54341df84b609ac16e82d503be13f4008848284d7149c13582651af9149e68a82611a2d13ee1ad84fb0592) (ReplayFast.packedGroup 6 0x5a205cc0110042065c04183e500861d4c3aa8681017205a402c40b9810614a41f282cf08120dd402c804b864e10f2008c021032e010c041801500220ae40a784870a521e7c274935127aa09fc8e982cf01721d5433e80fb207638dc28c910105320bcc0258985128d03ee041814f0a52010c01082b9002a1e7c13f82cf01721a0420484e91da23bec07d40b9829e13a4041852926a2008415c80150f3e09fc2ea91d327aa121c008819702d6158428b808f0ea21c5c3dc84a50cba02e408a813125be109c688414f8572053c38e86bf057205cc0a785050379053e00a8021057205cc021819b0a2e44040a7831b0bf1066e041804300420ae40b9827f059e00548e9813902d614643aa8681265606f20b9c627002905ae01080830086005413f813923a60b3c28c86fb0e221d5a0b4c32705bd059e1488498824f10d42c28681104503ee3aa875307ca0084232822502ce05e407d849f022e17e4351812a81f70f943aa87530bc20d7c010861f22d6178c232822502ce05e418188e1056e4b3484340cf84f22dda021c04304e6005431380438042010c2ac871704ee44a2021c0fb0106010c2948487024e00540108169019e05ac16d83fd23a63f7a0b5c2db0a52121c2548ec901f209d425c942d02f20b7408180f082d3020c294801504fe0b6c193817302e205ac1cf84bf06ea3b22021c5e1024e03ec041819b002a008413f85f90272474c2ea82db06a207443bb82dd0f46040c0ec843d21723e8c1958171058212fc266827504a2010ca10900907920dcc2b091e702d210dc64e41d9a2c61aa43508e75043a09d40b4909883a3022c47d817901da217407441bd802a00842fc83511f5a053a0d6d0710e6d049e010827f05ba008407d8083024e00548e981390bf21e8c21c8efb029f178400882b902ce1aa4643412785b6033a07dc0210ab103de008835d1ce900861a98020800b001434340f58072195a010c0f50042225a07ac0210062519a077c04514b628c40ec8a7e808b062440e898f13363efc4c9402181ea03dc010804504d1008607a8245004203dc3ad86fb0a761d844f68133037a1b5497d9315102218ec4ee844104d203ec605904301de0ce467782390596210a07dc43f088a08ac5a481f881ef00840978ef90eb503d607a8791271903d63ad802180420c12052c0a504d101ce27084df1345019622b80f4808b0064122814f13c1008603280450e3e1c8438d802101ee1434243803117da1b3c20782b30eca01cc24486c7181103de07d80210e361c84389871f06a6049c0e88045041203dc1458897029a03a40d693f7231e103207dc71b0e261c7c1a9804503a2082407b82cb003203ec0e88353112e1c7c09380310d9e1d94390871b0e260d4c02281d1041203dca17812103e627b416880e90f4a40ac04e86350b4202dc81c8b3b088227d49a38793003507ce0938353014904864f5824514e903de01881f3112e1b3c3c780f71066067207bc031007a03dc98c81208413011438f871b05920b1c0f9828b04310746093804506a61c7c38987210e3600c40ee853d02b63e8c7548519081a07cc10482c7067e04fc10c803d0c3607441da83e3016a0d1a10cc019106e20d41338288841300c47548f3b058107e64f2824514dd06b662584ec833b27ac1229412831f011c4f24127808a0d4c09380310e361c7c1a980450f5a063c0ce8127824e07ca0cec0310d9e50bc09386cf03f20cc449d80df0eca313a0c7c019047e329463f82c704ce3252093c2c9047d01960ce804500ca0b2c0f940658e3e1c6c0938018808b1c7c38d8019008a0194165812680cb06b438f82ae808b06b438f82af06a606b438f80211a7e32245f88bf30e261c8438d8019059610341648209042e08fc0688fa3112e05040a68c4927ee343410c804500ca063a11fc2691e76152a104c209047e377c1318d06847f09bc1328cf28413350c66a82671a590746126878f228d06b601886cf0e3e1c8438d802100320a2c0d785550a9206b47058dfd1a06099c2488ddb2826076c12289ea835b1c84018855506a61c7c38d820906e23aa415182a500621d940d6828b0d9e225c4798269014a0afc11f82a103a24d1ca428c6e847f336c6b08d5d189a0e942488a8484131c7c38d8019051609520c0c4e706f20da42dc905a829f0a4c12d820882930b344ff4115822a0cb2010c1490cfa00820a4c3532602008601082b106dd00861a98021029208fc3af414980420d4c13481490d06008418582b100321e4417580fb029a3c020a4c39500430d4c01882c504820d4c19a81810ebe46ac3b083190292053c01886fb03ba169c2df8e4f0b860af42cc9097064204f490c848d076e0084180431980620d4c0c0875f0df61d8419a830b048207742d384a50b7e170c15e85971eea0c8418c93b30a1a213c1b583011c9e40d20c0c3530302225c158830b0d06461407d8018876f02944f1433586160d4c120803103ba155c76b875b0e261a6c269833486170ac41a9880d0e360c2c3b0875b000219dc37b82c9041d0bd69ae81e8818303044f640219dda0e3423781dd05ea046c0108022872b0d4c2a54301848a27b44ee844113de4a6c4f5406580ca1e52158c35300620b1415e8133060219dc0de82b106090c062e1809323563c7a174c02f0ade0fb42fb42b180621c12120c2e90afa))))) (q (q (q (ReplayFast.packedGroup 6 0x396c18740299b62317c0148dc2811b004453d4083802229e200ac89700230054008808d01060c3a046c1ad06520ae40d880dd07ca023408c431987da080412c411982320c9c0d642b9802a004409041ad802206b206ec01101ba048400a41738c3e1c1c0f6823481bb05cc00882b901ba06b20edc1f51ae1057623f81da800300040ae4315800216d201bc001006d0c3e00083e8823f000408f430b80020f1a184c0011df9084e00082128273000409c41df8002077a182c001070d0c0e00083908603000460242ff80021212179c0010731068e00081a2839300040e441cf8002073a175c0010cc50ba60008f38829700040a542e780021ad2172c001211104160008104846b000411a42e38002188216fc0010c6d0b76000866883ff00040ff42d380021aea168c00109c90b3e000866680d7000403541978002065a066c00101990b3600087f0800f000400342cb80023cca138c00104e108560008214859300042e642c780021f12160c0011b4d0afe0008cc0856f000460142b380023e2a158c0010965084600082108553000439e42a780020c52152c001209d0a8e00086e08417000410542a1800219aa14fc0011c510a4e000829e8523000475b428d80023c6a145c001061d0a260008900850700048e942818002344213fc001200909e60008cae84eb0004616426f800230aa133c0010e5509960008c2884c70004656425d800237a212cc0011b1d095e0008c2684ab0004397425180021cb2126c0011b2d09160008bc4848300045e3423f80020b9211cc00105c508960008d92843b00046a5421980023642107c001192d08260008c50840700046b241f9800237b20f9c0011bdd07be0008c6883b300046cd4173800200540b981d88097012c62d41db86b207420cfc00100ae17b40cf41d980220fa20e8cdb5000236441008c9c837b00041b241ad80020d520cdc00104ad064600081ee82d7000413f41559dee051415e41518a8a15441ad4121800235da07bc0010b21029600091531b25028e00080f6813300443ac408980020e7202cc18303120a044d040578002365202ac0011009014e15a809e80870e24076402f8002028a013c0110ec10086000855880331e8c798400180023aa401383248003009c1828027002a2dcc00c804313c65204000802f004227cc0fb89f51d2e2784365929115a1010e0138015014900c68098654805b0ed47e04027805a009c01080310c4e3482000c0010062010c313802c8087014c00a804280a700bc010816b01be317a021c02105d64f243ae402f80aa00bc01080190062014c0008039294e4c0c9558e510a9232fc1e982c502a2015c0ed84a70086016202bc02f00aa008464080310002394465a9303197e124400c83d3058e014c0a88fad094e0482000c02700420002029c027004200c40294055804e0084018814d058a014e00a87651a4100066908000805f00bc0138053000300041074053805e009c0108d20805f00e415480010042372402a80890062394401c928b0552000401080190b96373ca068db1005e0ba4029809880ab009c0108d7480a71dd43558056805b009c0108dc90b1a329a013c02d060a00c40168015004e014ca33402780a600b40134053806200b400a81550d7e078c10181dd0042064474b819b022a3aa40a684ed00aa014c2fa419b83223aa4016801505920b2c0c881e10406008400c8cfd1d2e0dda0c8c031005a0b9a02cc03116b20914572402d82aa00b436d8190805b00c401682ff0d7e09640108dce805b008460e8191010614a4243819b069e0b4c1f282d10baa00843d1873f05fe00b49bf8ec9097a12fc3a3817100b1066e16581910062189c01081b7003106460aa828d00423fe20bcc283112d05560aa820300621eb41658021071600620b5c021194d05a65388a7b075e504a0aac2cb004205520b3c125092505766c889131b2d049e25e9036823f06441ce411d8b0203ee2ea856081ef1d3c39440b987b6025a021c505274d0046021802100220d442ac80150f6a16243b2861f0e0e09cc05c8f210951010e01080110ab2010c1a880210022005430f81ed0e0e111c05c404386a2010c00880150042187c0f6870701720c8c25484bd09d205e4074863502f200540f681b11e4209cc0ff80f72092458c0bc801509fa08746f8808c81730c2400a404b84023102021c02100220e7201bc2a71b21004600a802101721784008827f0b0a4b4430f81ed0295004605c80110086020c00a8021059e00dc38e87510eaa1c4438b81b10272474c28c920b02ba05e40b38525023a34442b985c2806f020c0218021059e02e41a88011002a07443bb8f21009600dc21a861f0d021022025c08307ca010c00a80210e2a16040f4928700b21a4c8804037802a020c05c801106a207443bb85e1008600842fc80fb052200dc10e86a122c500de00a808300220d440e887770baa00840cb804b1f463e8446e8037007e1be40d68c4a81f7047c12e81671f463e7205cc0b9010614a40088015004203ec2ea812702d2158439b93511a2212fc77283c482d300540108127008603ec2ea80b900221c4438b865d22020f142e18d10824f020c021802101f60b3c05c8487002200540938e5b241605e20a7cd6b03ea327207dc02104fe004407d81b10042020c1f28043096a016207dc0210086) (ReplayFast.packedGroup 6 0x190c0df4177897639e209ec61f027a0a0c01081390f4504f630f8324824b121c049877e80b30c3402c8052821f004444140a1802229fa046c07900a501ce1e6805280d300443b082b1061e396c090405b80b62a940468ab70316060c0c4894113e21ffc4d14007802204f4084875f000d016e046830702ee016c4f8841300d252b202dc9f100b601cc0c08abc80e702841938ab702ee023451f810f08ea2a6425680731589043e087808c81430c9c55b841302ee023451f8181157a049456284ad153211d4050418185ba0c9a092c01102ee197c3b08ff701ed016e55b89f1082605dc02d8abd089601a400886591c0d01ce19f815b0dde112c29e8413011a0f94144935f155e478c3fa87db21a202749a292d280b727c402d8069956e0494046405b811a27c41938ab702ee28fc56284ad153201cc02d93cf0d9a01a2039c8a90a4214745618181155d016e42687fd1d72023455b8177147e2b142568a9900e611344a092d3156e02344548b51025e2abc26a805a80e722a48f18531155e2d440394327956e05dc0468a3f00a6003c22284dd158a0c5c193842d09f213c475d43278fb61f7c3fa884b22ee13cc8c3424b82b60cdc125823885bb004453d8ab708f20282156c3d9054340cc029428fa8e20d1a123c64d067a4c4c3be4177802205dc53d41f785da027a0bbc26916e105961728681062905860b28f8280b30d84a09400f80a6003c0b0833f00b207dc0bb874f16120a441e182dd080e1894320869d15422aac3198a9482ef0cfc79d800f02c201647548a6500a62ad43658ef5105e206c41387a70b5a0a94123815b0df6267ca2f8a3b02ee0c9c1568ec683ef01641478ab880b30164007828f0f22528202cce81031e1e4419f800f02c2014c7d190ff279202d402c8189131e266c032c5ad07264c3a007c011051e2e0c150893306563a040088a7b0f22265402980830b5a0cbc31281f7016a003c797830d14b601947a292ee83ef0044029832f0c4a020c53d8791132a0ca427a81f6865f00440418a7b0f2226540ad86fb24322dfc1938a5b016a0cd492d832885430cfc79d82a08653004453942a185420c4e008899485430044a4c428f851e063a14dc011068e05246bf428f80221c049e58701051e0cfc14693c911f20a5c33d8673065a03c2147c01101ee1d8491480b51fed09fe1508b4083ef3aa452d418f82b60cfc7d6831a82c32adc092c1890f22268a007c011067e056c37d8d2f07b22d04261848d09161d2c05d828f0852003a029c053126a0ca40c58a8680a72a2c008818f06522a1c0298125151d014e1948a87031624d4543818302c22794029888906c64d143ff8a85013a1e4c541416190122a1a029ca89150e060c54389e500a604960c48791132d014e5438053031624d2029ca871516014c0fb87ff1011014e5438a8b09be2a0c0fb816100a62a3c3648a8d04fe2a04256929514661fd498d82df0f4e488452e8247024a0c4c14d427f8dea0b2c34e827f1d52297213fc6c9150e137c7c388271d7209a49e78a3283ef004419989e480a72a1c4f28809150e1e4413f8a5d151e07dc029427f80221e445478a8711121c041898f9f01b61834542405b8fea0d3c55e8479156e1f9445481890306268c4f88f751eda0cbc02d8101021a2a945579095252a147434e863115321254561835f04fd0d3e55b88a9227a2a640c48183134627c4398832f29722aba1a3c01109da28341a3835514150d1e1a9884d0ffa212c40d88490fde282426f83470312262c0c5892906a227e41a78a1110da18a489e85d914062804086873113f63c5c5034355868e28341a9884b0f4228240c4898b031624a41a78a1106a227e418b8355140a18bc2568a030dca05ac0eb93c1044d0d561a38a09031624a40c4898b10da10c21a9c347069e28443648a09031624a41a889f9062e38cc9e7873b14164d845024351802209a4276434f868e28242a18a09068e060c3c889d8868f00444ff41ef8cfa19fc0f74339843208241d1825884f30e9413c4335802228c2198c0110ec20762188c31104110cb601c80208657004453e4329802229ba052c0a504390c9e1a28fff0e990c9600886fb0dea0c8e3ad812086430044539844f14f105e6008817883f3004437f41ef84ba07bc1d181f8863700442a5411f8bfa047a0abc01104020764341819b004211e43cd82590636065c54a832115020e9410491c10306055c4f34321802229c418dc02107ca0fac18c911b03a10c360088a70860f060c55b429d80220a7215cc45708ba2a02156c83b231a2a22134c011055908a600882c282cf1ccc7548a65036227b40088a7715760c4c15c830d02ce1b241348aa10c5e4f3c183884b133e1e849a2809d04522822134c2691056006a183c01114ee0ae436493cf10921ea49c98a08857300441568a3a84d316bc504416780221b2453b86e3104e1e9c75c82b914ca0c4c80b9355157209a40b386b884d3004453b86c90dc6209c75c82b914ca0c4c9aa86251f460c1c1348a3a861b2adc364889f0956031426c84e3133e2aac54384db025e016c398832f061a2ad454a90031541059e05982df0676091c0b381748573004453b931b1e5e28ec05a8269a13a2a820d8c011066506b66d08c53074a367208ec1ed024205ac010871702390466008826881bb004435b87610562)) (q (ReplayFast.packedGroup 6 0x2a4c548879300aa2a72086c01b0bda043451c9251153d043600d91e30ff6206c9258055040d0416295852d0a36140417d85310fee1f5c0c48327133a17b41f983f500a60f5c4124087802a478c3fd881b0fee1f5c296851b030608ac2f683f307ea19bc02983d70b4e2cf44f440658a5614b4032871d0042405411a4065824240541fb400f801e2ae2021c7ef2042016a007c32b0312060c0c589a513e6027c0078a9b008629043c887ff158e12b455340438656060c4f98189272e2692007c32b030627cc0c489a5272e0cac0c189f3031226940c5809f001e1ffc553400f801e290455f804300a6019402d4043801e2afc225832b1482062c04f818313e606244d288af00f23dd439884750202021c558400f8656062c04f818313e606244d288af08622a9c00784770dca27141678043088a014c03c810d04c5010e0c880430209003e195818313e622bc0c489a50316027c2188aa7153609940078ac7095a4e5c5204265865606244d2818b1eee027a131c29d0049095e3b5808883f707ec68d424583520082121c0d1023109062758052844b0a341384137826e31aa10dc5b31b850826815801483ff0cf412141afa41604620cfc359068d05f609e889882af137c26c8aaa81df03bc1934155874a0c2209fcdab074a36ca093c09903b1040e06f809e81bb0f3c029402582aa009402b8209020603740298127061e04fc9a381570d0609e4131413f804a0c3c0818057003617ac09f8c67023a05f404c8ab9004a015c2f580dd001e27cc0c1832a82fb14b412a413f804a015c0aa801b0bda049c06e847b075603a405a816481bb0554078815508f2006c0aa846f08f2040c01280210112015c06e81ff0e0a085c0d7822f033d037601280570bda055423a80dd027e2a4a0b2c17d13cd04fe01281730041037601280570bda17ac0aa847908ea040c01084e701ba4ccc54d4103804a015c04481550206049c23c83bb003606bc31a80e882070094010879b0efe14a409e86cf02aa0474791801500d7003c09f4025820605ac093802515fa0094029816502ed00960748103024e055423c816b0b0a11d40ec821b0f160e6c0b280d104120094035820380aa0b0a035c16b002a2f0c15a806a82cb049c081816b02aa19fc0b2824d0a9e509a0b2c1270cfe170a093c0f102a9040e0aa85d5044a049c08182cb01d6160c37c8389015e334407d86f5056e05940c0802b0d9d05960cb87a30302010414c4103824e08940aa819703b2080c201840108ea047402981650b0a396c388824504821ee408182db05ea0b0a120c27504ca0e941204245848a095c1d2826e82cb05540938203044a0cc420181648407055409381d9044a185c8b3871d02cb063c9fb8180824f08940aa812705ca11e4101805302421e6c0b242e581d618d43454127844a055434082cb01d604f437c8126849b15e433f847519a10896074815501e20e242bc863503d219fc16181d8812b062c04a41558412055404f4203880219fc3408202843b11cc029420388e60b9402941af862a09320bbc20906aa08920aac0df041d049e07581550b064dbc33985d50712185405b86f50e2e1c7404881270f360602093c0eb02aa17540cb812702ee050c37e869b035e0b6c1418518804b089410e8203049a009410740e5850e0392154c41505510dbe010858102510dae340809886cb12f426592dc81d303a406a422da7ee08b406ac0d5013d0d8e0e5828886bb04bc0e6435b947627740c1833486b316cc02d4355874a09621a9c5af00b507be10c8225074209620b2c1ef02c90c56330822485970f3418a8052852711e402941cd9d660732125c04700b506ee194844b0645063e0b5828302721ee2094c021255205aa089c38d00a5036e09e860e813f063c1a9893d01b60d4c49e8183124e45c40c783530376027c08982c30036251402d86c9127a137c37a8ea9272e24c44968957197641ac094884d276e24da0ddc05b0226063c1ae8353127a006c4a284df037624c40c18927272e24b44db834683771bd41a9893d04960d52089c35300b60d648b8818f06a625141ad892d127a214477b893b0a3a060c49382cb02b624e4149812f08323f0405d811311e60d1c02981bb26a50d6e1a9835b12790d768b8835286b7060c134892686b30af475481188597063c1a989450d9224f426f86f5095a4f3c49b884920620b2a1aac183124d063e0c78118854310ec22982a0852f003c19f801b06aa227c14b435580360d5400d810f052d0d560c4879110c60a5e7098296810706c402d401b81062ad41aa89ef00361e44991435583062ad206bcca7277a035c66341558d0e18d40444011802205520b4c01102d10526008814881df0044077422b802208aa0bec01102f907c600881f0812b004404a4353802224ca0e1c01103850d460088376869f004486e4333802251fa197c0110e950c9e00891c0864b00448d540478022011a015c01100550af600882bc8647004453b43078022296a162c01105890b0e008875e836700444f141379bea0e8c6fb400d80224b4400681b304e604dc91982c28303312c1a3413d8022060409e860b0c3e0c8a09ec011030204f428b8c63004211cc367858b00820dfc407875b061d0b760ad8014851300443ad41818c3e00840cb861f027a160c2fd816b0a2e142c28885050e7e) (ReplayFast.packedGroup 6 0xbf2014c03b0b16457c80a80e5294d0016014806500421ed403280050042162414f40658052021c032408f829e0862032c0650126080c090406580ca05ac002818f03ce0a0c09c86f50c16024c0ad833b0e860c12032c0650d020482032c005031e0194061847f272a024a025c67d024100a6025802102d61754014808f19a215e400280d7031d023e0258021011e030e1fd813900ca06ba047c0651e02027a025c04b011e00a403280050dde047412a85ff023206542c281cb04fd023e047802922ce0c0418580050b0a3344726815b0127019408c408f811e012e02580290585023e0028089011e022c37a82550c4600a4032815d0126030c10481f0811f019406a404b8052001408e80f4805300a400281bd0042022402585df0dea09542c480930016023c0da802b0a31024e010800501121bd412a806503d6155c18d878f1a25012e014800500961bd4128404b805200940258093027a00cc594907100a60e940cd4093800a00a414f80290042019418d8025000a084c145878f050e016c032809f000a07dc14f803d0142504c191869d034900a6032809f0052048433e868102d6034c37c818080531814305802500ca027c0028195018e024c09586cf05da033c21d86810f1617941588b6708221be437a82170052099c02d832301421a742e440cf8d9e01e2049c0c70c160194049868100f240543c7831a8127065400280cf085600ac06386050c16019404f94910c3e002c07f83cd01263b0c1b2838f0f1644442d282b1046e2d9a07fc0c700ca027c029834700b601841ef40c7832a1814032809f000a19f433f87052922034c004800b019e10ac07f827b05620e2411882df056618f406340ff800a03d637a8266819f154435881ce8033010414c801880f30f340298079019e04fc62b40cf87420e9c62a4079879a01e4029409584b207ec64d40799b6631641d18dac80d7012c012405980b23bb41f0406580ca01e400281ed053d019603c809501ea019423a846b00d616143da80e918025242032c0f5012a01e42c2800500ca11e40498cd122ce1bcc2e983010a32056c2c280ff2921019607a809500f21614029879b021a0194085868122ce1ed401282e7083a0e94067410d80f2161429e810b0d0211ec05a87b501d1042e0028c1b0f720ac207ac0790b0a208a067c58522ce33448878308812b3e8c03c80950562005438b878f0842187c0a5819c80cb001425c84c90a1200ac07a82eb00c9025603c808701e2189c2c280e90c6a07a437a800503da099c74382c280f3001409c8283004205ac3dc8269024205ac0108139000a0a0c3dc801500f23ddc124860b0d02014c1159245005d01e60b58021002a04e414180050f72006c04a80790242016c161864d019d01e60b580210baa01e412680d7845a0602067c02100a64bf42d68280812b006c078802f251e01e441d406582a60052023c32f058500f61868459064500ce0328258800b14b401980cf007a035c28080890876001407680470035019664d82011b5d00f60328647004a15fc067852b0a5a4054019870129220c3c01e8719046a02545498c9b07ce328206bc0cf0a5614b403280330876027c06b86471e01035e04f810500a610ec80a831b09d60f241c6817304a5033e295852d00ca00cc280871d0e46033c04f810500a6027c80a82b122ce035c9c384210c96094a06bc2b10c6a035a082c45f08aa2a52067c0cf00a614b4032871d0a0200cc2c282b122ce14ac80a843b0a0a0a8c3da8deb211e03ac5a380b30462491409b8ec1152a279c54e831f099d033e29680650e3a00cc2c282b122ce1754391852b202a065421d82a30f6a0b941b286fd06e50196010871d0241016602982b908a62a52023c3e10c6a02d4150822a80670164010852b0a5a00cc02c80470a0a1c0418781050e320cb403280e7202a0654067831904562a4c0168ae922b208d2067d015019e015a082c03300b20c3c38c852b0a5a405438080250402033e6e38095019e36141308285025502561008dc71b5e33a4136810b025609cc6c24065813e025413540598e3a019402c81038242021e2c287b480cb1c74295852d202a048202cc71d02421c74023852d1b6201641a082b080b300cc38e80470a5a0ac462f8dc322ce0e9402984790205011e0e8871d1b7500ce01980870a5614b401090151936016400d81d1008e146c0829413061a0c8c03291e300a61fdc23787d71eca0ca2082c5ed061901662958033010e074423c80470a5a0162043c0330a5614b438e8cb7056204841a0901522ce161465c8cb508f2014c1d287b5188500ce653804706360504295852d0e3a008480a8719194a016c6508021193600cc09586a92825011e295852d008e083c65382ed0e3a1c64095802119420c6c65290150282326c019c273050a32540198c7e808f021c0cb80470e9e0434391830e808f146c295808700b6055c08285310fea1f6c64e805b008e14ac296851b08f211c402981670322019455981fd153e18bc7d18a3883232a7454886c91fd23e8c51a40659f9638d4080869d00c9059e4f589e707e227a2082c08700b6041402389ec821b1d3c0518cb70cea1792082c05b0cbe059c14b8aba810f021c1018ca6810f021c12589ec810f006c2958105010e3fb2082c01b0a5614b4282810515d24eac04e80b5021a))) (q (q (ReplayFast.packedGroup 6 0x5cc2a6811702a5013e001802b024a013c1ff83f905ba1462027c09f0033000c0158041024a065400c804f00920a643d18089031a093c20c82a50029013e015800301da0104092819507fe0fe40738f5d00c50066001802b008204940ca80190a523d7402783f901ce018e28c802d053201b400a404f808206540278299009203b2027c02b291e0654092804100060064294804f0f46018a027c24b0f560f6402782988033000c01580410b1604940ca817322f20464037808d0032018c06880b50029018e044817d03c21962001c00300c6032c07a828281971bd437d806301e2032a031c58b032a064c00186f50df6010403180e110420424144868c81c3038437a86fb0132018c00180f50137026c4e940e18dea1bec065c09900360d1c7b1805a80c7000c37a86fb0802052c10e801b024e02641438347001e016c2d78e0e8007140c020858b02e6000c07882871e4607e2001c0cb0b165234001405f8622316a001c6f50df60d1c00d85b104e602641a383e504b631d46ee806100be018c65c80030eea1dec08392d11a09032e2c5804102e6032c28180e101e309340b340e181e24c0c79140cb868e006c2d886f50df6523c04c8dc2817306c40d9409181224444044409b994e038462f4017802e069406c8e510041025e0f0821080cf005c0d2806704aa025c9818020812f027c00bc3470136061c34e80cb052e394410c852d034a4a2c04b83d90a2a02e400580091ffa162400b843b03ba0b0c0e580f9023203f415e81331f71032e10e824d08d2016c22480ca81fb006c02d85ad09c614b40d286dd104e20bc3ed87d305520e141d4835f081e0f541308fd481f303a40f880c881972a840c58328805309042748172802f07a400b8029048207e408c4029834a008400b81870a5a0694014840f026e3922014c0cb030e162400b821d0d2a14b40ee83f907b60f740a180d305863924014912f09460bdc13e40cb8a5a06942868125081d005e00b82db0137069404440178dea06940f380f907f203f4752935f002e0934044853b0a7a080c16a809b01960d445ef40fd830e161c83040f981f2079c07e81870d2a10ec29681dd0236121c35984a31d4a0c9413e935f000e16ac1ea82a28237061c724829681f303f40f3867b030e069407c8e49004103e634a852d034a00140ee86b309460b3407c827d023605440a2839718b903f60c38695087614b40ee84b7097207a4387829f0d8213a415080fd06ae08d469783d502860a8c0fc824c8547016c34e801b058616b436e88270fb60aa432682a285532a844cd818906510a8e00d838508364ff43158335031228ea150c1870d2a0a7c36084e900b607a434e843b230207e4126801b058616b498986dd0c4a3d1214fc187053b162414bc1a500410a3603b828c852b02cc076429383da003a05dc0bb01a10a3603880228517023414142558a02144c12a40af810627b2054cfab015e03a4054802284630694118428587060372141c119013d08162c280fb040909fe200837c84f728ec0dc8a6484f30bc419142759e02027a124c249003505f632d86870035059e400817d0c1d00460b3801100a509c69aa805a81a30f64068426f849a027a136c2510035073605a81cc84d7183c00d4267814e0732057c0af01d10996120808d02a5098e046806484c3027407440d1822610ca03fc0d100fd094e068847c832303440c840c981a20322078c0d1246d032e06880ca813f03c404f40ed81da027a08cc119013d0446088809e80eb01d404f42518526027a037c06f013d0236046809e849b11dc04f424b88d6027a124c471013d039e073809e816f02dc04f40b38166027a056c0ad013d02be057809e816302c404f40b5816a027a053c0a7013d01b6036809e815702ac04f40a98152027a11bc53b055101a6002806882a3054481f4199833210f211ac55b05c108ce20e8024834f00140d34231800a1c2207dc00501f50866002830281b3001406c4215800a200a107c00505c5082600282d2840700143c04067834a019a100c0050ac107f6002826283f7001414e40a3833a028a0fbc57f25a1061e002818683db001434f41e9800a1ab20f3c1a505d1073e00282d0836b00143bc41af800a1b7a0d2c005098d0676002829480ff0e6c03f4191873612020c7c39b06f505ce1cd837e80a70f4402941678792014a0aec3cb00a5053e2338052829b11b4029414b8776014a09fc3bd00a504de1b48052823b0db4029411988ea014a088c46f00a501d603a8052821b0ecc029410b8762014a084c5b900a503fe2dd805281eb0f0402940eb8772014a06bc3bf00a501be037805280e301c4029407780ee014a06ac4e700a5034e1c78052819b0bc40124007800a1bd40668006819f042400286f51e06033400382bb0285031e32f802681870b0c6e64093808240542c5915f01ca394201bc03700ad01ee069806581d6027a02cc687046500a629d86d309a1005e192935e802300ec00b80110b1640548af8ef706cd004600b803b000a00a42c383811dee077402c8601002100a600b8059253205342524017802e00a402cc0050429005e014916900760014308929926ee457c1de83b3058a08a440584e70056121c002829512ee0d1c00b806f00360194088805919b101961a3801b111a336422b889e802f0014422807b002e) (ReplayFast.packedGroup 6 0x2ba4121402b9c1e07ca005c347004a07e4121812f0056018c005821d029e3be400c402d8292062c13d401981320562005c02b001611a400d85b100320264a468dc280330094009c1f90f22090a005c02500c207e4121802b001e018c00e8041087606443078b8f15d2002c803805b0b6601bc0c58a3b03562992005c19100c20064009800b00fe00b200cc19100c200640648009005b003c02d82890b66068c63a92f105e500ae031801d008200940cb81a5002e14b410c8c67171e467c81e8d2f00560b0c10e8683034e02241a383590486343c014802c8057005c00e804104121ac40cb81a5171e00ac8cf82350286319c697852d207a009414881cb0322034c0fc87cf04820202028cef916820144064406b84860092033c07703f1007600e8063804a00ce1348242803b018c033803300fa007403580250036001400785eb01be3282019c07d003a087409e806b00660c3c1d28683033501f600e8025040a0e243408b6680cf0074044840104660b9c034867f02aa087200ec0630072065400e4063800a05ac01081390806175411b836b024100760348469003a0094121853d00c60c3c158840307f60b5c0cc4063800a1a04044828900522d0200ec48d004a018c01181bd06160e2400e40638a22004c024882d048500960128063000a019c0d2804104120a1c010406f86520c8c0b0917280c7018c012824d003604641a385b1004e370a032cdb118be0e946e14063804a0934a468118804b01bc0128063009e04f4032840b20e20254043807880cb0484158830f00fa0e24032407d8c8e036a027c60f009d01be012801b00de0a3ca46802480df009c0028035834a013a012c06f0df601bc012804f006a183c3098603034a065c013834880df00d41568025009e183c0318207018500d6012804f0c1e184c0cb8063006a03441ec8113016202d40558015048202340788053000605ac08e84050b2641446468de5044900d60318025006a006c1a3806f0006036402d80271ec501be0318025006a196403e801b032e00840b581a5045e003c66c8181014a06ec037808d05de005409586fb03c60cfc075403581e645142c980350d860394205407d80c6035c08e8593222501ee05a8057810606ca012c063004a04f4205805702d60e240764057804a04f420585fb0c0e018c3b682b120e2035c0e04025800a003c031801b004a039c02b8001055a0bc403e8ca31b7e07d40ef82051ae1015e03180e7036a1b0c10a85cf01a205ac05581ea804b006c002800f0bd60094205808903a2015c07a807b0c6a0bc407c4025803600140078579035e03ec156816b0c8e0094066807d03b6328a042c02f040a023a031c06301da08c405c804f0c1e0784013816b0196000c042823b113208fa05cc0ed01de016c0348231001e018c05c8179011a0d1c2d98257010e0a0205cc0cd017103be0598fa081b7040c346406381de036c3078e69291a165c03180f1052a0052078c241011a057206dc0ef035e069400785790bc6169c07881950c8e07f406680fd040206fc06d80a10646016c29084df16de1a74199939b02f103f607781a5001e03c432380cd035e17ec00d80f9004e36ea07cc32308ba0ab40dd40f18af2012c07d816a81df039c02740eba2da008a027c04f0815039e205861f0041039600182ae81c3183c3444095805e02541d0828081af01d408e807281ab0ad409540cb89ee1a2c00d40a989a61a5c34882ff093608a479182bc8117042400d40818b82090a03ec3350c560ca2020c041068d018e0f08062808300ec0a5813f000601046254047825e07e2020c003007603ac085813f02961ec403e8047008101f66068bed03a62f02036c10f0316227a023c22d02d501064bb92c0807700ec02d800305e60084340821b068d00fe077832706462a8451d90a5157500ee001803b0082008201dc0030592000c01091c50a7200ec031803f0006160c0c7812901d2121c37a852b084a10a4a4b93630a32011c35b8717036e04aa023c52b05823b3c25e804680c7000c0b5401d803a002c00981f906ba090a01fc03f0082013e00180208083160c13f40298116006602480c88007000c728400d829a006a001c00d00064e5c00c40038032000c80a800d0b1601041be8093032a016c007834f036206cc0c5808d01510066001858b00820df400c80f5029609d200cc0190006405400681170b1601041be80d5012600ac09282b525820d1c02d800f069e06c41ad81b313c2062c0dc808d1aaa3d44013825100a500661438003202a00347918505001a04bc0019015022e162c020837d01aa054c5748071094201f413981c901c900360fc8003202a162c020837d01aa00ac09280e5045214140068195002a04ec0b8801902de0aac0bd80228033004c133400380321064092802b000600a40af81e30f460222014c58b008200a40ca8023026220fc146806302e500660fc8003008204940ca804f00322084126808903c207940f1806d0102032c024818d021a03d406b916d0d0e005419f8135039a166c2e040cb809e09bc00c4081809e0064126828b00db01042c5817300da00a4031406d813e0124040404f800600ac020858b024a03b408c83ff07f205cc28c815b009e0052031d2f125a23b42027c2871e45006600c8003009e027c20c858b008200a40ca811907fe)) (q (ReplayFast.packedGroup 6 0xe4000802700422aec54a8037062e007c007800506c2148c21d88a1113a1b6413884f90dda1bac316803b09ae3e243f485670fb100ee00280410d4a1aa440387b705f2096201cc001004e2a5400488490fa2204c1a340378052009c51d402980660022011c009000a1e1c00740218042008c005402783160022012c1f90011008e00488f90052015419f86fb058e0142010c009048600240ad8047068a05c2005c243001300040128023004e00dc004807d00b6003c1a78da50a42279c00a84df00ba023432a8451068e1fe42d987d11dd22b6a004c1d9006e009c0128039001e0bc4177812b0076008c37d819700160084004828704e602c40264021832e035c07280210396026201dc0011b760054115808d00b611441a74039804e008c0519303019100de0118ea90f2208a2013c02704da027a013c027004a006c01c803b006e0974037809e807700e42d38027004a006c01b80250696008c6ce8db10e8200fa01cc025004e006c02d80431b5a00de01d809e804f00e41af8027004606b4032874100b600dc021c5b3068d00e601185a70072317c1d18dbb00c600fe01b805a8073008c015805b0b4e00de00081b1262623e44f089e713da1b2c28f91da804f00941a581d9067201bc0bb4023804e008c057402d806e0052011c001004e2a5455d802d013a009405a80b3154228ec1eb83170c5e09c4424884b0f061f7c3d0841f0846363421d84b1095602d45508abb016628ec3178317015a029c44f809d013e01740468075133e008c113814703ae040483d82a6805b009c55d802700723e8451d8001004a2a5402d86c9007e42940168aa0807f09b40764039804e02ba017cf0904e1009e0008027045600040138327268a0004013802f15222a744468025013a00fc05380b3015a28d418b862f04e2212c42687df0ffa0c9c0978039022a099422286c4807300049539177007100fe000802702c900be0008027005a02d4115402d849203b2013c0250a3e00bc0138183002a27d40168451068e4d4c02d4027805e00944208025005e009c05b812d049200541ad80370caa1fd475c82710c4a1fe43f7805b004a137c36482d9001e02e4590817c804f00bc0138025030627a2017c0ef1d520004013802f016a2aa40128a37062e029c0488a61007e09b404f808d008900fe3668891112a14f428f845109ba1954849909b0d4e1fdc3fc84f90dce1bac0ad800f0fae1fbc9af8005153e016c1b08f6b0ace0fba017c001004e03b4124826d15523cbc5308fc10d9a04bc01f4027804a009c0c4801504d20062013c02f013a009c01cc26d006f023404f40358a6200c626f805a805f00b432a87f90fa2137421f80e900ba067c7b0402d84da098a012c001068e0094183830d064600b4136865500861fe2016c001005a0c8c194830d004a027c076809d004e0234114402d849201ec076402780623632012cea900ad006e00280cd001d00664c784ad134d002e013824480130794040808880030004004800b0035002601a80c7001600b46dd40018012002c00080df003201cc0278071004a019c036824306ba102c069816b073e0e22004c00101be0064005800903f607ba004c0370002037c00c800b004a002403c81ef04f20bc422f825f021e090c01781f90fea04bc20c8eb9017a0cd43e1830724d6028407b833f0be10026000800b01be0024205801901860252017c039005d00de01a800e8003006401a800b004a003c000803702fa074404482f108c218d406880da800300d4007800b004a02142308001019605ac31a80d100960afa000c02508c200d4007801900160004156804b85e2036a00cc04f003200d4144879100d5006600c802d804a038c6534019801600d400c82891b7500660128019048600b474a802b26d500b602f8769004a0064005806d04860d1c01691f10072012c7f5402d801600940168d4e80bf006401a8077051200ac035936b057a00741098347001e00940ad86fb067e08e404d827701d6018402f409b80163b54070834c811f373c0ec87031b9101de005809b0049006600c8025006a002c1918463018e36ea00cc035018e0764005803500d603e40788077011e003c177812b272e1e4420c80bb003103e61a3803501e2031c120806b025e3aa49cb81531e1a07dc2fa40f5830a267a025c04b04d5038601a800b01be000c070816b03ca0a241b18ed4806b00140058034809f07e401240198cbe006200dc04f0035021632f808481c3038400d40078cbe001a079c65f040d03c632f948c81d703fc00d40e78cbe0dba072c11f0035037e09e801a81b7197c19040698cbe01a2025c04b0035028e051801a81b3197c72c40d785e6006a069c1c10035032e32f82148193083c00d40c39042006a05cc19d003502c629a801a8157197c9ff40a58cbe4b1204ccb4f0035025e7f2801a811f197c96d40878cbe1962040c5fd003501f63a7801a80df1a0c00d40638cf2006a015c677003500a6320801a804f182400d401d8cfa006a00bc65f0585002e00e800b0c26025c0128027043a00740058613068e01842348063004206a42c48017001e0224014805e804f007400580410c26319c015806f039e009a037c00b00560a74013402b803a010410c800f0036002c3098347004215fc2c483530055018e00e80410016184c5c7802503f2) (q (ReplayFast.packedGroup 6 0x4003805b018a1bbc00a8029000a3fea003c43b000e0162002c625001a205440f88190fb61ff43ea87ef004e1b8c2578017005a00bc55040018006002c008802f0032267c4cd8001131e007c01b80831312016ca198b41000a1fd200cc01d0006020c0f689888023016c001899f00761fec40d87f90fde1374041898900863dac4c98011134e4dac31280388023007400180370106262401a81ed131d000e041801d002227b44348019007613743fc87ef00b6010c7b589e1000627ac01880d4803300444f6804f001609040468055001600bc4f4801f00b650cc3fa87fb0fb6206c01189f50032277400d800d0066169c1c18020803301540f0820b003202740128625048d006602a801d00c60cf40f08019047a189402882850065008e0118049068d0046005812f1f8248843c880b50013004401580091b9900be0888006803301540f081fe800b1f6c04e802e8003000400c8004807b2074000403b8caa001201cc047000900de01f8004806b00f40004033a0220012018d273000900be0188004805b3bac0024027a2820012012d0d10009008e1eb8004803f147c0024013830a0002007c1890001001e000800701da02d4016834700ca001401283591b65002e003800180ae0014191800f001602841a1936b027605d40098625013a434c194842f0001003e00283230046147c183805b09be50cc3fc87ef006d000605a8625085207e40138241000a008c28f805b003e50cc00787fb0002206c2d3800c804f001428f802f0ff6206c025805a8027001419180230a3e1f6c3fa80348017004c005939700ad002e00583128027015c00283230046147c19a8013109a1ff401a402180a6010406e401786b20eb2005c00b02820052005c0050646008c27091410fea3ae4009833500164e540268328802701147548306800b005c009801f001e00840138033000a3bdc15e400580ba00e405a805900660184002820d23c61fe43f7805b09aa00de01b8346807301740109345004d00ce754805c80430624002401f8e020076010800f003e007404740218072008200fc0210af6007c81f828700bd008602d8347005200746e14013802e001e0c580050042016c0098abb006628ec18b803b068d000e0038002802303cc001400180020042032c0f10005018e000809280c3000452f405f80060004073405d800208aa02cc00300020f8202ac0690005014606c8002809f000c00080c0809b1fac001404b8bb2000a024c1630005011e8508002808b388c001403f8156000a01eccf9000500ee7a580028073000c00080a4806f48ec0014031a19a000a017cef1000500ae0438002805316bc001402780022662012c4530005008e22b80028043116c001401f9cda000a00ec0c70005006e3158002802f0004186400d8cda000a004c017000500160008a9480070004010800301420c3400480050652006c1838123066a020c13481b280171ba41494005801207e400e8005001a000c004800b00b6006c14d83068017378c005401d8002000c01e8008800b0004010800301420c340048029066a001419481c30c5e488c3fa832300624a52002c00100060c8c00284dd061a147c004824300520cd401280210142016c364801d001e02e400f8307063a426c3128b1f00b1007e000800306460c3432a87f70fc2043c06781a102d204aa00ec0010142016c3648323061a19543fb87e10fea3ae409783350e02179c9358fc31fc60a24a0983070446087c61a8ccb09d2357c11080bf038d00160008003061a0c8c014833500420284089801d22821fd475c80050036003c9358306803b000c0188322803700247548242800b0004012824100060c34191851f00420284008805b0b4e4d3a001c01b068e00040048003020a001401b8dbb0012018410b801d0056315c6db8c2f065a45d403f80491985006e0048003048600dc013802115760c5c1a3805b0b6606ac6d0833714c9000e0008005006e009c0108abb152a227c004801f08862a840898023004a00bc53280030022014c007817f15d627b4095812f208a106414640038002009c0178a65004a008c54a8009003e110c5508113000a025c29c889f006e085c01080eb01160d1c0a1817f04f6122c4f6812f09a242b400180390579000e0008027113e2a54004801f08862a840898005012e03ac04581430046122c29c8025005e05fc4f6812f09a21a5c01090ad0036057400180a921460bfa01cc34700b6169c02e8c8f03aa4e6c3cc8157105e3daa017c001004a008c0138a950012007c2218aa10226001404b8539113e04cc01780eb0116134c6e88142805f00040028027152a002400f84431542008c012805b022600dc0108abb062e00440078ea701a9008e0138009048203d200fc001004e007c5508113000a025c00482430a7a227c01b8217004236ec605828903f20904097801109a203ac04584d3068e071413d8d4e803f000401b802700422aec18b8a95003e0022002c001006e009c0108abb062e2a54004843b000a0034550801f8c5e4894257802e800b016c000800904a600dc013802115760c5c27180051556121c00f8fc50db2003c373852b02fe27b40fc812f1e7605b47e0401f800210ec01b802700422aec18b8a95108e21243eb8eab0fde008c020802509d2414c34e93332736003c753812a800b) (ReplayFast.packedGroup 1 0x40098001000600740028007001e005402d803d03da28ec01a802f001100160008013000608a41a3801d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32294 : (runProg 6 (evenMask 217) (s32294,get4 s32294 0) p32294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h64 h70 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1115,Z1115⟩,⟨Z1981,(R (R Z6452 u24 24) u88 88),Z1981,Z1981⟩,⟨Z2769,(R Z7832 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4149 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u92 Z1345 92),(R (R Z5157 u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2100 u112 112),(R (R Z6916 u64 64) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2880⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨(R u93 Z1550 93),(R Z5289 u124 124),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2315 109),(R Z7282 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨(R u16 Z786 16),Z4888,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1782,(R Z5756 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R (R Z5096 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2021,Z6518,Z2021,Z2021⟩,Z2785⟩,⟨⟨Z309,(R (R (R Z4171 u14 14) u78 78) u112 112),Z309,Z309⟩,⟨(R u92 Z1387 92),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,(R (R (R Z6978 u24 24) u70 70) u88 88),Z2202,Z2202⟩,Z2958⟩,⟨⟨(R Z510 u78 78),Z4732,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1592,(R Z5356 u84 84),Z1592,Z1592⟩,⟨(R u45 Z2332 45),(R (R Z7430 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3200⟩,⟨⟨Z906,(R (R Z4917 u14 14) u78 78),Z906,Z906⟩,⟨Z1849,Z5792,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),(R (R Z5113 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2052,(R (R (R Z6719 u24 24) u70 70) u88 88),Z2052,Z2052⟩,Z2821⟩,⟨⟨Z345,Z4240,Z345,Z345⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5189 u14 14) u78 78),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2232 107),(R (R Z7109 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z565,(R (R (R Z4765 u14 14) u78 78) u124 124),Z565,Z565⟩,⟨Z1616,(R Z5438 u112 112),Z1616,Z1616⟩,⟨(R u49 Z2491 49),(R Z7482 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3246⟩,⟨⟨Z982,Z5013,Z982,Z982⟩,⟨Z1879,(R (R Z5982 u24 24) u88 88),Z1879,Z1879⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7680 u24 24) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3618⟩⟩,⟨⟨⟨Z160,Z4044,Z160,Z160⟩,⟨Z1314,(R (R Z5131 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2068,(R Z6838 u64 64),Z2068,Z2068⟩,Z2841⟩,⟨⟨Z366,Z4448,Z366,Z366⟩,⟨(R u93 Z1514 93),(R Z5230 u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u43 Z2249 43),(R (R Z7229 u24 24) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3076 u28 28)⟩,⟨⟨Z724,Z4848,Z724,Z724⟩,⟨Z1742,(R Z5622 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2520 113),Z7562,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1931 109),(R (R Z6186 u24 24) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7732 u64 64),Z2731,Z2731⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z1139,Z1139⟩,⟨(R Z1991 u70 70),(R (R Z6466 u24 24) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2773,(R Z7842 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4154 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1349 92),(R (R Z5161 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6942 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2890 u88 88)⟩,⟨⟨Z483,Z4644,Z483,Z483⟩,⟨Z1560,Z5301,Z1560,Z1560⟩,⟨(R u109 Z2320 109),(R Z7292 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R Z4904 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u43 Z1801 43),Z5764,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),(R (R Z5100 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2032,Z6576,Z2032,Z2032⟩,Z2796⟩,⟨⟨Z329,(R (R (R Z4178 u14 14) u78 78) u124 124),Z329,Z329⟩,⟨(R u92 Z1391 92),(R (R Z5177 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2206,(R Z6988 u70 70),Z2206,Z2206⟩,Z2962⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1602 93),(R Z5373 u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2360 109),Z7435,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3206⟩,⟨⟨Z927,(R Z4921 u84 84),Z927,Z927⟩,⟨Z1858,(R Z5818 u112 112),Z1858,Z1858⟩,⟨Z2637,(R (R (R Z7666 u24 24) u64 64) u88 88),Z2637,Z2637⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1279 u29 29),(R (R Z5118 u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2056,Z6789,Z2056,Z2056⟩,Z2828⟩,⟨⟨Z349,(R Z4260 u84 84),Z349,Z349⟩,⟨(R u93 Z1494 93),(R Z5194 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2237 107),Z7149,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u92 Z594 92),Z4775,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1625,(R Z5485 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3261⟩,⟨⟨(R Z986 u84 84),Z5032,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1884,(R Z6034 u70 70),Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩⟩,⟨⟨⟨Z166,(R (R Z4122 u14 14) u78 78),Z166,Z166⟩,⟨Z1324,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1324,Z1324⟩,⟨Z2078,(R Z6855 u64 64),Z2078,Z2078⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4492,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1518 93),Z5245,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2272 107),(R (R Z7234 u24 24) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z750,(R Z4863 u112 112),Z750,Z750⟩,⟨Z1768,(R Z5647 u124 124),Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R u93 Z1083 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R Z6230 u64 64),Z1956,Z1956⟩,⟨Z2748,(R Z7781 u64 64),Z2748,Z2748⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R Z5087 u14 14) u78 78) u84 84),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z1995 u70 70),(R (R Z6478 u24 24) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2777,(R Z7851 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4161 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1358,(R (R Z5165 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2175,(R Z6964 u70 70),Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨Z495,Z4690,Z495,Z495⟩,⟨Z1578,(R Z5310 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z7414,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4908 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5774 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1188,(R (R Z5105 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2043,Z6646,Z2043,Z2043⟩,Z2810⟩,⟨⟨Z333,(R (R Z4183 u14 14) u78 78),Z333,Z333⟩,⟨Z1412,(R (R Z5181 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z7005 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2979⟩,⟨⟨(R u107 Z547 107),(R (R Z4756 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1607,(R (R Z5379 u84 84) u124 124),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7443 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3210⟩,⟨⟨(R Z932 u84 84),Z4935,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1864,(R Z5838 u112 112),Z1864,Z1864⟩,⟨Z2647,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2647,Z2647⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3978 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2060,(R (R Z6820 u24 24) u88 88),Z2060,Z2060⟩,Z2833⟩,⟨⟨Z353,(R Z4300 u84 84),Z353,Z353⟩,⟨(R u93 Z1500 93),(R Z5200 u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2241 107),Z7193,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u92 Z611 92),Z4780,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1658 92),(R Z5548 u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2512 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3294⟩,⟨⟨Z999,(R Z5044 u124 124),Z999,Z999⟩,⟨Z1888,(R Z6058 u70 70),Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7703,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3654⟩⟩,⟨⟨⟨Z176,(R (R Z4130 u14 14) u78 78),Z176,Z176⟩,⟨(R u92 Z1334 92),(R (R Z5149 u14 14) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2085,(R Z6873 u64 64),Z2085,Z2085⟩,Z2867⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4562,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1534,Z5270,Z1534,Z1534⟩,⟨(R u45 Z2299 45),Z7242,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z773 u80 80),Z4872,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1772,Z5672,Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R (R Z7575 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3353⟩,⟨⟨Z1101,(R (R (R Z5070 u14 14) u78 78) u124 124),Z1101,Z1101⟩,⟨Z1965,Z6334,Z1965,Z1965⟩,⟨Z2754,Z7792,Z2754,Z2754⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1159,(R (R Z5092 u14 14) u78 78),Z1159,Z1159⟩,⟨Z2015,(R (R Z6488 u24 24) u88 88),Z2015,Z2015⟩,Z2781⟩,⟨⟨(R Z272 u14 14),(R (R Z4166 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1382 u28 28),(R (R (R Z5169 u14 14) u78 78) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2197,(R (R (R Z6974 u24 24) u70 70) u88 88),Z2197,Z2197⟩,(R u113 Z2937 113)⟩,⟨⟨Z505,Z4716,Z505,Z505⟩,⟨Z1582,(R Z5343 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R (R Z7426 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3196⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4913 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z5785,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R (R Z5109 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2048,(R Z6700 u64 64),Z2048,Z2048⟩,Z2817⟩,⟨⟨Z340,Z4216,Z340,Z340⟩,⟨(R u92 Z1451 92),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2227 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2992⟩,⟨⟨(R u107 Z556 107),(R (R Z4761 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1611 93),(R (R (R Z5409 u84 84) u112 112) u124 124),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7467 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z941,(R Z4976 u124 124),Z941,Z941⟩,⟨Z1874,(R (R Z5866 u112 112) u124 124),Z1874,Z1874⟩,⟨Z2660,(R (R Z7676 u24 24) u88 88),Z2660,Z2660⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R (R Z5126 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2064,(R (R Z6824 u24 24) u88 88),Z2064,Z2064⟩,Z2837⟩,⟨⟨(R u16 Z358 16),Z4366,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1507 93),(R (R Z5205 u84 84) u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2245 43),(R Z7201 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 Z659 109),Z4822,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5611,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z7531,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z1063 u29 29),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u109 Z1918 109),(R Z6082 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R Z7722 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3675⟩⟩,⟨⟨⟨Z185,(R (R Z4138 u14 14) u78 78),Z185,Z185⟩,⟨Z1341,(R (R Z5153 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2094,(R Z6883 u64 64),Z2094,Z2094⟩,Z2872⟩,⟨⟨(R u65 Z440 65),Z4592,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1544 u14 14) u29 29),(R Z5280 u112 112),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u45 Z2309 45),Z7263,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z782 16),(R Z4884 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1777,Z5707,Z1777,Z1777⟩,⟨(R u113 Z2549 113),Z7613,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3412⟩,⟨⟨Z1105,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1105,Z1105⟩,⟨Z1970,(R (R Z6356 u24 24) u88 88),Z1970,Z1970⟩,⟨Z2762,(R Z7817 u64 64),Z2762,Z2762⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1126,(R (R (R Z5080 u14 14) u78 78) u84 84),Z1126,Z1126⟩,⟨Z1983,(R (R Z6458 u24 24) u88 88),Z1983,Z1983⟩,⟨Z2770,Z7835,Z2770,Z2770⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4150 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u92 Z1346 92),(R (R Z5158 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2101 u112 112),(R Z6933 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2883⟩,⟨⟨Z474,Z4628,Z474,Z474⟩,⟨(R u93 Z1552 93),(R Z5293 u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2316 109),Z7283,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3176⟩,⟨⟨(R u16 Z787 16),(R Z4894 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1784,Z5757,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R (R (R Z5097 u14 14) u78 78) u112 112),Z1168,Z1168⟩,⟨Z2022,(R Z6530 u64 64),Z2022,Z2022⟩,Z2786⟩,⟨⟨Z310,(R (R (R Z4172 u14 14) u78 78) u112 112),Z310,Z310⟩,⟨(R u92 Z1388 92),(R (R Z5174 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,(R (R (R Z6979 u24 24) u70 70) u88 88),Z2203,Z2203⟩,Z2959⟩,⟨⟨(R Z511 u78 78),(R (R Z4733 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1599 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2334 45),(R (R Z7431 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3201⟩,⟨⟨Z907,(R (R (R Z4918 u14 14) u78 78) u124 124),Z907,Z907⟩,⟨Z1850,(R Z5797 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3553⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3880,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1198 u88 88),(R (R Z5114 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2053,(R (R Z6730 u64 64) u70 70),Z2053,Z2053⟩,Z2822⟩,⟨⟨Z346,(R Z4244 u124 124),Z346,Z346⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R (R Z5190 u14 14) u78 78) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2233 107),(R (R Z7112 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2997⟩,⟨⟨(R u16 Z566 16),(R (R Z4766 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1617,(R Z5440 u124 124),Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z7484,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3255⟩,⟨⟨(R Z983 u84 84),Z5014,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1880,(R (R Z5984 u24 24) u88 88),Z1880,Z1880⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3619⟩⟩,⟨⟨⟨Z161,(R (R Z4050 u14 14) u78 78),Z161,Z161⟩,⟨Z1315,(R (R Z5132 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2069,Z6849,Z2069,Z2069⟩,Z2843⟩,⟨⟨(R u16 Z368 16),(R Z4460 u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1515 93),(R Z5232 u124 124),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u43 Z2250 43),(R (R Z7230 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u16 Z729 16),Z4859,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1754,(R Z5638 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3317⟩,⟨⟨(R u93 Z1076 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1939,(R (R Z6188 u24 24) u88 88),Z1939,Z1939⟩,⟨Z2734,Z7774,Z2734,Z2734⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (R Z5084 u14 14) u78 78) u84 84),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1992 u70 70),(R (R Z6470 u24 24) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2774,Z7844,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4156 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨(R Z484 u14 14),Z4648,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1571 u78 78),(R Z5303 u112 112),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2321 109),(R (R Z7399 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u43 Z1802 43),(R Z5769 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1185,(R (R Z5101 u14 14) u78 78),Z1185,Z1185⟩,⟨Z2034,Z6582,Z2034,Z2034⟩,Z2797⟩,⟨⟨Z330,(R (R (R Z4180 u14 14) u78 78) u124 124),Z330,Z330⟩,⟨(R u92 Z1393 92),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2212 43),(R (R Z6991 u64 64) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2965⟩,⟨⟨(R u43 Z531 43),(R (R Z4753 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1604,(R Z5376 u84 84),Z1604,Z1604⟩,⟨(R u109 Z2361 109),Z7438,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3207⟩,⟨⟨Z928,Z4923,Z928,Z928⟩,⟨Z1861,Z5819,Z1861,Z1861⟩,⟨Z2639,(R (R Z7667 u24 24) u88 88),Z2639,Z2639⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R (R Z5119 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2057,(R (R Z6794 u24 24) u88 88),Z2057,Z2057⟩,Z2830⟩,⟨⟨Z350,(R Z4274 u84 84),Z350,Z350⟩,⟨(R u93 Z1497 93),(R Z5196 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2238 107),(R Z7162 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u92 Z599 92),Z4776,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u16 Z1628 16),(R (R Z5500 u112 112) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2509 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3262⟩,⟨⟨Z988,(R Z5033 u124 124),Z988,Z988⟩,⟨Z1885,(R Z6046 u70 70),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R (R Z7685 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3635⟩⟩,⟨⟨⟨Z167,(R (R Z4124 u14 14) u78 78),Z167,Z167⟩,⟨Z1325,(R (R Z5136 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2079,(R Z6862 u64 64),Z2079,Z2079⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4502 u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1519,Z5248,Z1519,Z1519⟩,⟨(R u107 Z2277 107),(R (R Z7236 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z761,Z4864,Z761,Z761⟩,⟨Z1769,(R Z5667 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩,⟨⟨Z1091,(R (R Z5067 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1959,(R Z6232 u64 64),Z1959,Z1959⟩,⟨Z2749,Z7782,Z2749,Z2749⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1146 u70 70),(R (R Z5088 u14 14) u78 78),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1996,(R (R Z6480 u24 24) u88 88),Z1996,Z1996⟩,⟨Z2778,(R Z7852 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4162 u14 14) u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1360,(R (R Z5166 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2176,(R Z6967 u70 70),Z2176,Z2176⟩,(R u113 Z2924 113)⟩,⟨⟨Z499,Z4692,Z499,Z499⟩,⟨Z1579,(R Z5328 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z7419,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3188⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4909 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5776 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R (R Z5106 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2044,(R Z6650 u64 64),Z2044,Z2044⟩,Z2813⟩,⟨⟨Z334,(R (R Z4184 u14 14) u78 78),Z334,Z334⟩,⟨(R u92 Z1440 92),(R (R Z5182 u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2224 43),(R Z7018 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2989⟩,⟨⟨(R u107 Z548 107),(R (R Z4758 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1608,(R (R Z5385 u84 84) u112 112),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7457,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3211⟩,⟨⟨(R Z933 u84 84),(R (R Z4947 u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1867,(R Z5843 u112 112),Z1867,Z1867⟩,⟨Z2648,(R (R Z7673 u24 24) u88 88),Z2648,Z2648⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3980 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2061,(R (R Z6821 u24 24) u88 88),Z2061,Z2061⟩,Z2834⟩,⟨⟨Z354,(R Z4308 u84 84),Z354,Z354⟩,⟨(R u93 Z1501 93),(R Z5201 u84 84),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2242,Z7196,Z2242,Z2242⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z613 u80 80),Z4783,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1664 92),Z5568,(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2513 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3299⟩,⟨⟨Z1005,(R (R Z5048 u112 112) u124 124),Z1005,Z1005⟩,⟨Z1889,(R Z6070 u70 70),Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z7704 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3656⟩⟩,⟨⟨⟨Z178,(R (R Z4132 u14 14) u78 78),Z178,Z178⟩,⟨(R u92 Z1335 92),(R (R Z5150 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2087,Z6876,Z2087,Z2087⟩,Z2868⟩,⟨⟨(R u1 Z414 1),(R Z4572 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1537,(R Z5272 u112 112),Z1537,Z1537⟩,⟨(R u45 Z2300 45),Z7244,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z774 u80 80),Z4876,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1774,Z5680,Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩,⟨⟨Z1102,(R (R Z5071 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1966,Z6336,Z1966,Z1966⟩,⟨Z2756,(R Z7796 u64 64),Z2756,Z2756⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,(R (R Z5093 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2017,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2017,Z2017⟩,Z2782⟩,⟨⟨(R Z273 u14 14),(R (R Z4168 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1383 u28 28),(R (R Z5170 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,(R (R (R Z6975 u24 24) u70 70) u88 88),Z2199,Z2199⟩,Z2942⟩,⟨⟨(R Z506 u78 78),Z4720,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1589,(R Z5348 u84 84),Z1589,Z1589⟩,⟨Z2329,(R (R Z7427 u24 24) u88 88),Z2329,Z2329⟩,Z3197⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4914 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z5786 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1194,Z1194⟩,⟨Z2049,(R Z6708 u64 64),Z2049,Z2049⟩,Z2818⟩,⟨⟨Z341,Z4224,Z341,Z341⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u107 Z2228 107),(R Z7032 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z4762 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1612 93),Z5431,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7477,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z959,(R Z4999 u124 124),Z959,Z959⟩,⟨Z1875,(R Z5872 u124 124),Z1875,Z1875⟩,⟨Z2666,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2666,Z2666⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,⟨Z1307,(R (R Z5128 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2065,(R (R Z6825 u24 24) u88 88),Z2065,Z2065⟩,Z2838⟩,⟨⟨Z360,Z4388,Z360,Z360⟩,⟨(R u93 Z1509 93),(R Z5207 u84 84),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2246 43),Z7211,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4824,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5614 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z7543,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R Z1064 u29 29),(R (R Z5058 u14 14) u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u109 Z1924 109),(R Z6094 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),Z7723,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3680⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4140 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1342,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1342,Z1342⟩,⟨(R Z2096 u112 112),(R (R (R Z6889 u24 24) u70 70) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2874⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1546 93),Z5281,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2311 45),(R Z7264 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z783 16),Z4885,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1778,Z5753,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z7625,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3415⟩,⟨⟨Z1112,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1112,Z1112⟩,⟨Z1972,(R (R Z6402 u24 24) u88 88),Z1972,Z1972⟩,⟨Z2763,(R Z7822 u64 64),Z2763,Z2763⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1128,Z1128⟩,⟨Z1986,(R (R Z6460 u24 24) u88 88),Z1986,Z1986⟩,⟨Z2771,(R Z7839 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4151 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u92 Z1347 92),(R (R Z5159 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2888 u88 88)⟩,⟨⟨Z475,Z4636,Z475,Z475⟩,⟨(R u93 Z1554 93),Z5294,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2317 109),(R Z7286 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z794 16),Z4900,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u43 Z1789 43),Z5761,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1171 u24 24),(R (R Z5098 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2026,(R Z6532 u64 64),Z2026,Z2026⟩,Z2787⟩,⟨⟨Z320,(R (R Z4174 u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1389 92),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,(R (R (R Z6980 u24 24) u70 70) u88 88),Z2204,Z2204⟩,Z2960⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨(R u93 Z1600 93),(R Z5359 u84 84),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u45 Z2335 45),(R (R Z7432 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3202⟩,⟨⟨Z908,(R (R Z4919 u14 14) u78 78),Z908,Z908⟩,⟨Z1853,Z5798,Z1853,Z1853⟩,⟨Z2626,(R (R Z7664 u24 24) u88 88),Z2626,Z2626⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R (R Z5115 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2054,(R (R Z6736 u24 24) u88 88),Z2054,Z2054⟩,Z2823⟩,⟨⟨Z347,Z4246,Z347,Z347⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R (R Z5191 u14 14) u78 78) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u107 Z2234 107),(R (R Z7113 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z4767 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1618,(R Z5451 u124 124),Z1618,Z1618⟩,⟨(R u113 Z2506 113),(R Z7488 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3258⟩,⟨⟨(R Z984 u84 84),Z5017,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1882,Z5994,Z1882,Z1882⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7682 u24 24) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨Z162,(R (R Z4052 u14 14) u78 78),Z162,Z162⟩,⟨Z1316,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2072,Z6850,Z2072,Z2072⟩,Z2846⟩,⟨⟨(R u16 Z371 16),Z4464,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1516 93),Z5241,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u43 Z2252 43),(R (R Z7232 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u16 Z730 16),Z4860,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1755,(R (R Z5644 u112 112) u124 124),Z1755,Z1755⟩,⟨Z2522,(R (R Z7569 u24 24) u88 88),Z2522,Z2522⟩,Z3322⟩,⟨⟨(R u93 Z1077 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6206,Z1943,Z1943⟩,⟨Z2737,Z7776,Z2737,Z2737⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1993 u70 70),(R (R Z6474 u24 24) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2775,(R Z7845 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4158 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R (R Z5163 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2892 u88 88)⟩,⟨⟨Z488,(R Z4684 u124 124),Z488,Z488⟩,⟨Z1572,(R (R Z5304 u112 112) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z7407,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4906 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z5770,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1186,(R (R Z5102 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2038,Z6584,Z2038,Z2038⟩,Z2805⟩,⟨⟨Z331,(R (R Z4181 u14 14) u78 78),Z331,Z331⟩,⟨(R u92 Z1394 92),(R (R Z5179 u14 14) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2213 43),(R Z7002 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2971⟩,⟨⟨(R u107 Z542 107),(R (R Z4754 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1605,(R (R Z5377 u84 84) u112 112),Z1605,Z1605⟩,⟨(R u109 Z2363 109),Z7440,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3208⟩,⟨⟨(R Z930 u84 84),Z4930,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1862,(R Z5828 u112 112),Z1862,Z1862⟩,⟨Z2645,(R (R Z7668 u24 24) u88 88),Z2645,Z2645⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1283,(R (R Z5120 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2058,Z6802,Z2058,Z2058⟩,Z2831⟩,⟨⟨Z351,(R Z4276 u84 84),Z351,Z351⟩,⟨(R u93 Z1498 93),(R Z5198 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2239 107),(R (R Z7190 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u92 Z605 92),Z4777,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z5507 u124 124),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3263⟩,⟨⟨Z992,Z5034,Z992,Z992⟩,⟨Z1886,(R (R (R Z6054 u24 24) u70 70) u88 88),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3637⟩⟩,⟨⟨⟨Z172,(R (R (R Z4126 u14 14) u78 78) u84 84),Z172,Z172⟩,⟨Z1326,(R (R Z5137 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2081,Z6864,Z2081,Z2081⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4506,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1530,(R Z5255 u124 124),Z1530,Z1530⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R u45 Z3119 45)⟩,⟨⟨Z764,Z4867,Z764,Z764⟩,⟨Z1770,(R Z5669 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩,⟨⟨Z1095,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1095,Z1095⟩,⟨Z1962,(R (R Z6302 u24 24) u88 88),Z1962,Z1962⟩,⟨Z2750,(R Z7786 u64 64),Z2750,Z2750⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5089 u14 14) u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2002,(R (R Z6484 u24 24) u88 88),Z2002,Z2002⟩,Z2779⟩,⟨⟨Z263,(R (R Z4163 u14 14) u78 78),Z263,Z263⟩,⟨Z1371,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1371,Z1371⟩,⟨Z2177,(R (R (R Z6971 u24 24) u70 70) u88 88),Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨Z500,(R Z4708 u112 112),Z500,Z500⟩,⟨Z1580,(R Z5339 u84 84),Z1580,Z1580⟩,⟨(R u109 Z2326 109),(R (R Z7423 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4911 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),Z5777,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,(R (R Z5107 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2046,(R Z6670 u64 64),Z2046,Z2046⟩,Z2815⟩,⟨⟨Z335,(R (R Z4186 u14 14) u78 78),Z335,Z335⟩,⟨(R u92 Z1442 92),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2225 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2990⟩,⟨⟨(R u107 Z551 107),(R (R Z4759 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1609 93),(R (R Z5398 u84 84) u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7459,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z934,(R (R Z4949 u84 84) u124 124),Z934,Z934⟩,⟨Z1869,(R (R Z5854 u112 112) u124 124),Z1869,Z1869⟩,⟨Z2650,(R (R Z7674 u24 24) u88 88),Z2650,Z2650⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5124 u14 14) u78 78) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2062,(R (R Z6822 u24 24) u88 88),Z2062,Z2062⟩,Z2835⟩,⟨⟨(R u16 Z355 16),(R Z4312 u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1503 93),(R (R Z5203 u84 84) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2243 43),Z7198,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z618,(R Z4798 u84 84),Z618,Z618⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5578 u112 112) u124 124),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3305⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5052,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1890,(R Z6072 u70 70),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z7711 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3658⟩⟩,⟨⟨⟨Z180,(R (R Z4134 u14 14) u78 78),Z180,Z180⟩,⟨(R u92 Z1336 92),(R (R Z5151 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2088,(R Z6877 u64 64),Z2088,Z2088⟩,Z2869⟩,⟨⟨(R u65 Z434 65),Z4574,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1540 u14 14) u29 29),Z5273,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u45 Z2306 45),Z7246,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z775 u80 80),(R Z4878 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1775,(R (R Z5699 u112 112) u124 124),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3375⟩,⟨⟨Z1103,(R (R Z5072 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1967,(R Z6346 u64 64),Z1967,Z1967⟩,⟨Z2757,(R Z7802 u64 64),Z2757,Z2757⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R (R Z5094 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2018,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2018,Z2018⟩,Z2783⟩,⟨⟨Z300,(R (R (R Z4169 u14 14) u78 78) u112 112),Z300,Z300⟩,⟨(R Z1384 u28 28),(R (R Z5171 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2200,(R (R (R Z6976 u24 24) u70 70) u88 88),Z2200,Z2200⟩,Z2946⟩,⟨⟨(R Z507 u78 78),(R Z4724 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1590,(R (R Z5349 u84 84) u124 124),Z1590,Z1590⟩,⟨(R u45 Z2330 45),(R (R Z7428 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3198⟩,⟨⟨Z883,(R (R Z4915 u14 14) u78 78),Z883,Z883⟩,⟨Z1838,Z5789,Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),(R (R Z5111 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2050,(R Z6710 u64 64),Z2050,Z2050⟩,Z2819⟩,⟨⟨Z343,Z4232,Z343,Z343⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R (R Z5187 u14 14) u78 78) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1613 93),Z5434,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7478 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3239⟩,⟨⟨Z979,Z5001,Z979,Z979⟩,⟨Z1876,(R Z5954 u70 70),Z1876,Z1876⟩,⟨(R Z2675 u124 124),(R (R Z7678 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,⟨Z1312,(R (R Z5129 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2066,(R (R Z6827 u24 24) u88 88),Z2066,Z2066⟩,Z2839⟩,⟨⟨(R u16 Z362 16),Z4408,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1510 93),(R Z5219 u124 124),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2247 43),(R (R Z7215 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4825,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5615,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z7548,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3314 u112 112)⟩,⟨⟨Z1065,(R (R Z5059 u14 14) u78 78),Z1065,Z1065⟩,⟨(R u109 Z1925 109),(R (R Z6124 u24 24) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R Z7726 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3683⟩⟩,⟨⟨⟨Z189,(R (R Z4142 u14 14) u78 78),Z189,Z189⟩,⟨Z1343,(R (R Z5155 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2097 u112 112),(R Z6899 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2877⟩,⟨⟨(R u65 Z449 65),(R Z4612 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1547 93),(R Z5282 u124 124),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2313 109),(R Z7271 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z784 16),(R Z4886 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1780,Z5754,Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3417⟩,⟨⟨Z1113,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1113,Z1113⟩,⟨Z1975,(R (R Z6404 u24 24) u88 88),Z1975,Z1975⟩,⟨Z2764,Z7823,Z2764,Z2764⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1130,Z1130⟩,⟨Z1990,(R (R Z6464 u24 24) u88 88),Z1990,Z1990⟩,⟨Z2772,(R Z7841 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z194,(R (R Z4152 u14 14) u78 78),Z194,Z194⟩,⟨(R u92 Z1348 92),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6937 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z480 u14 14),(R Z4640 u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1558,(R Z5300 u124 124),Z1558,Z1558⟩,⟨(R u109 Z2319 109),Z7288,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z795 16),(R Z4902 u124 124),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u43 Z1792 43),(R Z5763 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z5099 u14 14) u78 78) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2028,Z6574,Z2028,Z2028⟩,Z2795⟩,⟨⟨Z328,(R (R Z4176 u14 14) u78 78),Z328,Z328⟩,⟨(R u92 Z1390 92),(R (R Z5176 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z2205,Z2205⟩,Z2961⟩,⟨⟨(R u43 Z519 43),(R (R Z4751 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1601 93),(R Z5362 u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3205⟩,⟨⟨Z926,(R (R Z4920 u14 14) u78 78),Z926,Z926⟩,⟨Z1856,(R Z5807 u112 112),Z1856,Z1856⟩,⟨Z2628,(R (R Z7665 u24 24) u88 88),Z2628,Z2628⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,(R (R Z5117 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2055,(R (R Z6781 u24 24) u88 88),Z2055,Z2055⟩,Z2827⟩,⟨⟨Z348,Z4248,Z348,Z348⟩,⟨(R u93 Z1493 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2236 107),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2999⟩,⟨⟨(R Z589 u28 28),(R Z4768 u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1623,(R Z5478 u124 124),Z1623,Z1623⟩,⟨(R u113 Z2507 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3260⟩,⟨⟨(R Z985 u84 84),(R Z5018 u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1883,Z5996,Z1883,Z1883⟩,⟨Z2681,(R (R Z7683 u24 24) u88 88),Z2681,Z2681⟩,Z3632⟩⟩,⟨⟨⟨Z164,(R Z4060 u84 84),Z164,Z164⟩,⟨Z1317,(R (R Z5134 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2076,Z6851,Z2076,Z2076⟩,Z2852⟩,⟨⟨Z386,Z4480,Z386,Z386⟩,⟨(R u93 Z1517 93),(R Z5244 u124 124),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 Z2270 107),(R (R Z7233 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3105⟩,⟨⟨(R u16 Z732 16),Z4861,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1756,(R Z5645 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z7570 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩,⟨⟨(R u93 Z1082 93),(R (R Z5065 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1955,Z6218,Z1955,Z1955⟩,⟨Z2746,Z7777,Z2746,Z2746⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R Z5086 u14 14) u78 78) u84 84),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z1994 u70 70),(R (R Z6476 u24 24) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2776,(R Z7848 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4160 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1353,(R (R Z5164 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2155,(R Z6962 u70 70),Z2155,Z2155⟩,(R u49 Z2902 49)⟩,⟨⟨Z489,Z4688,Z489,Z489⟩,⟨Z1577,(R Z5307 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2323 109),(R (R Z7411 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3185⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4907 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5771 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,(R (R Z5103 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2041,(R Z6600 u64 64),Z2041,Z2041⟩,Z2807⟩,⟨⟨Z332,(R (R Z4182 u14 14) u78 78),Z332,Z332⟩,⟨(R u92 Z1395 92),(R (R (R Z5180 u14 14) u78 78) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2222 43),(R Z7004 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2978⟩,⟨⟨(R u107 Z545 107),(R (R Z4755 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1606,(R Z5378 u84 84),Z1606,Z1606⟩,⟨(R (R Z2381 u78 78) u112 112),Z7442,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3209⟩,⟨⟨(R Z931 u84 84),Z4933,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1863,(R (R Z5829 u112 112) u124 124),Z1863,Z1863⟩,⟨Z2646,(R (R Z7669 u24 24) u88 88),Z2646,Z2646⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2059,(R (R Z6806 u24 24) u88 88),Z2059,Z2059⟩,Z2832⟩,⟨⟨Z352,(R (R Z4296 u84 84) u112 112),Z352,Z352⟩,⟨(R u93 Z1499 93),(R Z5199 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2240 107),Z7191,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u92 Z607 92),(R Z4779 u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1652 92),(R Z5546 u112 112),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2511 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3292⟩,⟨⟨Z993,(R Z5042 u112 112),Z993,Z993⟩,⟨Z1887,(R (R (R Z6056 u24 24) u70 70) u88 88),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3641⟩⟩,⟨⟨⟨Z174,(R (R (R Z4128 u14 14) u78 78) u84 84),Z174,Z174⟩,⟨Z1327,(R (R Z5148 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2082,Z6865,Z2082,Z2082⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4512,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1532,Z5269,Z1532,Z1532⟩,⟨(R u45 Z2298 45),Z7239,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z772 u80 80),Z4868,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1771,Z5671,Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3351⟩,⟨⟨Z1100,(R (R Z5069 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1964,(R (R Z6304 u24 24) u88 88),Z1964,Z1964⟩,⟨Z2752,(R Z7790 u64 64),Z2752,Z2752⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R Z5090 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2003,(R (R Z6486 u24 24) u88 88),Z2003,Z2003⟩,Z2780⟩,⟨⟨(R Z271 u14 14),(R (R Z4164 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1381 u28 28),(R (R Z5168 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2178,(R (R (R Z6973 u24 24) u70 70) u88 88),Z2178,Z2178⟩,(R u113 Z2934 113)⟩,⟨⟨Z501,(R Z4712 u124 124),Z501,Z501⟩,⟨Z1581,(R Z5342 u84 84),Z1581,Z1581⟩,⟨(R u109 Z2327 109),(R (R Z7425 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4912 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R Z5779 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,(R (R Z5108 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2047,Z6694,Z2047,Z2047⟩,Z2816⟩,⟨⟨Z336,(R (R Z4188 u14 14) u78 78),Z336,Z336⟩,⟨(R u92 Z1445 92),(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2226 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2991⟩,⟨⟨(R u107 Z554 107),(R (R Z4760 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1610 93),(R (R Z5408 u84 84) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7460 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z936,Z4967,Z936,Z936⟩,⟨Z1873,(R Z5855 u112 112),Z1873,Z1873⟩,⟨Z2651,(R (R Z7675 u24 24) u88 88),Z2651,Z2651⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3988 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2063,(R (R Z6823 u24 24) u88 88),Z2063,Z2063⟩,Z2836⟩,⟨⟨Z357,Z4314,Z357,Z357⟩,⟨(R u93 Z1506 93),(R Z5204 u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2244 43),Z7200,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z657 109),Z4814,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5608,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7521 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z1042,(R Z5055 u124 124),Z1042,Z1042⟩,⟨(R u45 Z1892 45),(R Z6074 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),Z7721,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3672⟩⟩,⟨⟨⟨Z182,(R (R Z4136 u14 14) u78 78),Z182,Z182⟩,⟨(R u92 Z1337 92),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2091,(R Z6880 u64 64),Z2091,Z2091⟩,Z2871⟩,⟨⟨(R u65 Z437 65),Z4584,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1543 u14 14) u29 29),Z5278,(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u45 Z2307 45),(R Z7247 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z776,Z4879,Z776,Z776⟩,⟨Z1776,(R Z5701 u112 112),Z1776,Z1776⟩,⟨(R u49 Z2532 49),Z7601,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3378⟩,⟨⟨Z1104,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1104,Z1104⟩,⟨Z1969,(R Z6348 u64 64),Z1969,Z1969⟩,⟨Z2759,(R Z7807 u64 64),Z2759,Z2759⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1166,(R (R Z5095 u14 14) u78 78),Z1166,Z1166⟩,⟨Z2020,Z6506,Z2020,Z2020⟩,Z2784⟩,⟨⟨Z308,(R (R (R Z4170 u14 14) u78 78) u112 112),Z308,Z308⟩,⟨(R Z1385 u28 28),(R (R Z5172 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,(R (R (R Z6977 u24 24) u70 70) u88 88),Z2201,Z2201⟩,Z2949⟩,⟨⟨(R Z508 u78 78),(R Z4728 u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1591,(R Z5355 u84 84),Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R (R Z7429 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3199⟩,⟨⟨Z894,(R (R (R Z4916 u14 14) u78 78) u112 112),Z894,Z894⟩,⟨Z1843,(R Z5791 u112 112),Z1843,Z1843⟩,⟨(R u113 Z2614 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5112 u14 14) u78 78) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2051,(R Z6712 u64 64),Z2051,Z2051⟩,Z2820⟩,⟨⟨Z344,(R Z4236 u112 112),Z344,Z344⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5188 u14 14) u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2230 107),(R (R Z7036 u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2995 u124 124)⟩,⟨⟨Z559,(R (R Z4764 u14 14) u78 78),Z559,Z559⟩,⟨(R u93 Z1614 93),Z5435,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),Z7479,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3242⟩,⟨⟨Z980,Z5012,Z980,Z980⟩,⟨Z1878,(R Z5956 u70 70),Z1878,Z1878⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7679 u24 24) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3616⟩⟩,⟨⟨⟨Z157,(R Z4040 u124 124),Z157,Z157⟩,⟨Z1313,(R (R Z5130 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2067,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2067,Z2067⟩,Z2840⟩,⟨⟨(R u16 Z364 16),Z4420,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1513 93),Z5225,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u43 Z2248 43),(R (R Z7227 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4837,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1731,Z5621,Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R Z7556 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R Z1067 u29 29),(R (R Z5060 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1930 109),Z6140,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z7728,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3684⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4144 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 Z1344 92),(R (R Z5156 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2099 u112 112),(R (R (R Z6905 u24 24) u70 70) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2878⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨(R u93 Z1549 93),Z5288,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2314 109),Z7281,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z785 16),Z4887,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1781,Z5755,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R (R Z7635 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3418⟩,⟨⟨Z1114,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1114,Z1114⟩,⟨Z1980,(R (R Z6450 u24 24) u88 88),Z1980,Z1980⟩,⟨Z2768,(R Z7829 u64 64),Z2768,Z2768⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32294 ok32294)
