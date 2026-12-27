import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s30719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 15906250923) (lf 9298113863140357341214) (lf 15906250923) (lf 15906250923)) (node (lf 131405532717199) (lf 1004417076045676564) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314358860) (lf 140748494700580) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 109960357789828) (lf 3342663) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443023509) (lf 113261912113206) (lf 16443023509) (lf 16443023509)) (node (lf 974871) (lf 1004410480452206634) (lf 974871) (lf 974871)) (lf 141303419363537)) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 138555109113976) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 17180647484) (lf 8389369941) (lf 8389369941)) (lf 16577880247)) (node (node (lf 2080595979) (lf 7822320290746845429784) (lf 2080595979) (lf 2080595979)) (node (lf 99135754527527676485877828) (lf 1044957718224109576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 1153051256106614792) (lf 7449927751) (lf 7449927751)) (lf 9445881521099733975230))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 11879669903) (lf 138550679928886) (lf 11879669903) (lf 11879669903)) (node (lf 7583965263) (lf 116011631378500) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 1153051259327840312) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 9298113876334496874550) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002143725928598) (lf 1004403883784994864) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9445818463007429755056)) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 141300197744801) (lf 9298077857433082495048) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 1098994321514725456) (lf 123709622460577) (lf 123709622460577)) (lf 136905641238713)) (node (node (lf 34636696870927) (lf 9372026936926361485336) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560226109437932765320) (lf 1004400582834143244) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755017) (lf 7674701295563557027852) (lf 66527500755017) (lf 66527500755017)) (lf 141304224751809))) (node (node (node (lf 11074183301) (lf 3195187) (lf 11074183301) (lf 11074183301)) (node (lf 16040386703) (lf 123158187999296) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353743) (lf 1004417077119418404) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735783) (lf 1153055660595642472) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5301854223) (lf 3162467) (lf 5301854223) (lf 5301854223)) (node (lf 66524816023577) (lf 113263120072776) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272265) (lf 950367285460631602) (lf 15101272265) (lf 15101272265)) (lf 66528306045013)) (node (node (lf 12282224791) (lf 9297870665461944008728) (lf 12282224791) (lf 12282224791)) (node (lf 11953940561512800755716) (lf 8855446073854818779212) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925349) (lf 1152998479547695112) (lf 1925349) (lf 1925349)) (lf 16980599027)) (node (node (lf 15100813465) (lf 100066161770526) (lf 15100813465) (lf 15100813465)) (node (lf 59928551710789) (lf 950340894765252622) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465828) (lf 855774099891798052) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 168228903346194) (lf 123159127523406) (lf 168228903346194) (lf 168228903346194)) (node (lf 1744981) (lf 950367284655325222) (lf 1744981) (lf 1744981)) (lf 62129856913457)) (node (node (lf 5435924489) (lf 3342701) (lf 5435924489) (lf 5435924489)) (node (lf 173731159212093) (lf 131955220676686) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007643) (lf 1098994319904112696) (lf 1007643) (lf 1007643)) (lf 16980549861)) (node (node (lf 88520954929289) (lf 7600878297068635340824) (lf 88520954929289) (lf 88520954929289)) (node (lf 5302181895) (lf 9372081028500401651824) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 1153018270757289992) (lf 6778560549) (lf 6778560549)) (lf 139105000128748)) (node (node (lf 1324114369164140550) (lf 139648580960286) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130305886822541) (lf 1044957718626762766) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 17181179964) (lf 15906726059) (lf 15906726059)) (lf 3293453)))) (node (node (node (node (lf 155655) (lf 3408159) (lf 155655) (lf 155655)) (node (lf 11879620749) (lf 9372026940224896368670) (lf 11879620749) (lf 11879620749)) (node (lf 8781650092566125265038) (lf 1062972117538930708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 140748897353770) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 3457353) (lf 1138699) (lf 1138699)) (node (lf 134152365310100) (lf 136351656640566) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777863) (lf 1044957720505810986) (lf 1777863) (lf 1777863)) (lf 132507057856689)) (node (node (lf 1243006692703223812) (lf 3424633) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 1062972120357503038) (lf 1040479) (lf 1040479)) (lf 9372063017957968363702)) (node (node (lf 1269899) (lf 8855355973274968883224) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 1004380791624548364) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1152999579327774732) (lf 16040927463) (lf 16040927463)) (lf 141304359002361))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 16040468647) (lf 1671244) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192781) (lf 130856850292846) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 140750642249788) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5167489029) (lf 3424599) (lf 5167489029) (lf 5167489029)) (node (lf 105015642841239) (lf 9372062982216054931510) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 950367285326413872) (lf 8120901717) (lf 8120901717)) (lf 111830139851395719213236274)) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 141300197630113) (lf 8855365006862502707272) (lf 141300197630113) (lf 141300197630113)) (node (lf 1013431976446263456) (lf 1071984269629177960) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 9445854497302812360888)) (node (node (lf 10551960982613777367054) (lf 100066161770526) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663051) (lf 122604942229516) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 6789194530728616263694) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 141303956250849))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 1071953479747289230) (lf 112163608428616) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353737) (lf 1099000915631702052) (lf 132506252353737) (lf 132506252353737)) (lf 17114734831)) (node (node (lf 10671480967) (lf 3309923) (lf 10671480967) (lf 10671480967)) (node (lf 1405189058732695576) (lf 136352864600136) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 14564270233) (lf 1071979318806954034) (lf 14564270233) (lf 14564270233)) (lf 13724936103172250566740)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 9372081008709192351820) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1152999579059339272) (lf 1990891) (lf 1990891)) (lf 1144052860663513322)) (node (node (lf 1351717) (lf 7822239229252087496734) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 950352989393338382) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664621449416) (lf 828759099197292592) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260675))) (node (node (node (lf 13356032135) (lf 3473729) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 131955623329876) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1062965521677123622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129722499121)) (node (node (lf 1225023082331226124) (lf 3285391) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 116011630624828) (lf 1826971) (lf 1826971)) (lf 2023543)) (node (node (lf 101715094446217) (lf 9371765728147973521432) (lf 101715094446217) (lf 101715094446217)) (node (lf 13490512007) (lf 1004384089891045384) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445)) (lf 69826975227967)) (node (node (lf 127005875298439) (lf 7822320294045380313118) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062962225558880396) (lf 140751649488910) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 1071961175657136190) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 96768433094796) (lf 105565330604086) (lf 96768433094796) (lf 96768433094796)) (node (lf 53331750412365) (lf 116009886548010) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 936845484885508144) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 3457357) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 9371846809433940754486) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 1071979318270083114) (lf 2023635) (lf 2023635)) (lf 141303419314385)) (node (node (lf 10268876947) (lf 3539321) (lf 10268876947) (lf 10268876947)) (node (lf 35738222010417) (lf 8855365002464456196160) (lf 35738222010417) (lf 35738222010417)) (node (lf 2089183) (lf 140752455188542) (lf 2089183) (lf 2089183)) (lf 66528306077753)) (node (node (lf 10805797005) (lf 9150512885654113337368) (lf 10805797005) (lf 10805797005)) (node (lf 128107132035269) (lf 1004392886252634124) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 936836692819181580) (lf 16577847527) (lf 16577847527)) (lf 141304358969585))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 12819194023) (lf 1966192) (lf 12819194023) (lf 12819194023)) (node (lf 6510223433) (lf 1004393987374891044) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541573222) (lf 140753461166140) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758472331) (lf 3318163) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 113262583201856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 1062972119417978928) (lf 6510288921) (lf 6510288921)) (lf 16577880243)) (node (node (lf 3691241495) (lf 86871619387416) (lf 3691241495) (lf 3691241495)) (node (lf 1153027620231053472) (lf 9298239987019668127816) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 843877) (lf 1099008065611399276) (lf 843877) (lf 843877)) (lf 9445854496202495295672)) (node (node (lf 8191210140627843104918) (lf 112160789856286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7181295691) (lf 1004417075508805644) (lf 7181295691) (lf 7181295691)) (node (lf 13282196226605860028488) (lf 140747018305550) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 9482770506747171700960))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 950356289538883622) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114718439)) (node (node (lf 927828394254614662) (lf 3228009) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106115288719513) (lf 116561923440716) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 950367285863284792) (lf 1007709) (lf 1007709)) (lf 139104664576213)) (node (node (lf 10330428896601853558792) (lf 123155503644696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1026937276964864197) (lf 9372081009808703979598) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852597349) (lf 855771899257929736) (lf 7852597349) (lf 7852597349)) (lf 14020088513050675347548)) (node (node (lf 160535408844804) (lf 109961766567966) (lf 160535408844804) (lf 160535408844804)) (node (lf 100344827885064449117683724) (lf 950357387439915022) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742795) (lf 140749300826160) (lf 7315742795) (lf 7315742795)) (lf 3326211))) (node (node (node (lf 1677795333) (lf 3178821) (lf 1677795333) (lf 1677795333)) (node (lf 12416606357) (lf 136355548954736) (lf 12416606357) (lf 12416606357)) (node (lf 1098997070630109332) (lf 950356289807319082) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13577312605488242360368)) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672799) (lf 139652204838996) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 127557509644348) (lf 2056395) (lf 2056395)) (lf 7986896951)) (node (node (lf 6789122479188201341064) (lf 113259898847256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1646665) (lf 950356287525617672) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 7674701293364533772296) (lf 16443547845) (lf 16443547845)) (lf 14093884494345342271550)) (node (node (lf 19999309867) (lf 8855355976573503766558) (lf 19999309867) (lf 19999309867)) (node (lf 100949364644900102929465414) (lf 1004396185324437524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 1044949473497514064) (lf 68726792478797) (lf 68726792478797)) (lf 3227925)))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 129753781928076) (lf 116560447045686) (lf 129753781928076) (lf 129753781928076)) (node (lf 62127843434569) (lf 122607895838776) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 1062950674377441336) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3440975) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 9371864823832450269238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826967) (lf 140752455024682) (lf 1826967) (lf 1826967)) (lf 9445818464107210014896)) (node (node (lf 1253525) (lf 3391869) (lf 1253525) (lf 1253525)) (node (lf 1441187618913452080) (lf 7600977402648716738632) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 1098994320709419076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 13872496543862660726840)) (node (node (lf 10738679948) (lf 9371900836136794882072) (lf 10738679948) (lf 10738679948)) (node (lf 119311039013001) (lf 1004396184787566604) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 7010591487311040937996) (lf 15503777959) (lf 15503777959)) (lf 141304358904001))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 16040583339) (lf 109964048269376) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573325) (lf 1004403882979688484) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584176538450182222) (lf 1153035866970128452) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1679501) (lf 3473761) (lf 1679501) (lf 1679501)) (node (lf 1515577) (lf 136352327729216) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 140751649767472) (lf 15101272277) (lf 15101272277)) (lf 66528306159701)) (node (node (lf 12282175639) (lf 7822131139562495524888) (lf 12282175639) (lf 12282175639)) (node (lf 55530505183301) (lf 8855365009061525962828) (lf 55530505183301) (lf 55530505183301)) (node (lf 942183) (lf 140753462091886) (lf 942183) (lf 942183)) (lf 8389615723)) (node (node (lf 10805829785) (lf 131951999451166) (lf 10805829785) (lf 10805829785)) (node (lf 15772278987) (lf 1071979316256817164) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 1153018271562596372) (lf 136905372803301) (lf 136905372803301)) (lf 9482770504547611443392))) (node (node (node (lf 9597689991) (lf 3277117) (lf 9597689991) (lf 9597689991)) (node (lf 1974449) (lf 131955086458956) (lf 1974449) (lf 1974449)) (node (lf 942163) (lf 1004403883113906214) (lf 942163) (lf 942163)) (lf 1974385)) (node (node (lf 3288457225) (lf 3195245) (lf 3288457225) (lf 3288457225)) (node (lf 16711688377) (lf 138552156323916) (lf 16711688377) (lf 16711688377)) (node (lf 1007699) (lf 1044957721445335096) (lf 1007699) (lf 1007699)) (lf 139104933028053)) (node (node (lf 10330573028832560988168) (lf 139648178307096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1026937276964839556) (lf 9298276022413756923988) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315693637) (lf 7674584199774221926408) (lf 7315693637) (lf 7315693637)) (lf 14020088509751603462204)) (node (node (lf 161631833481222) (lf 123155906297886) (lf 161631833481222) (lf 161631833481222)) (node (lf 112713566560397) (lf 122605076447246) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 1062950677867495480) (lf 7181262891) (lf 7181262891)) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3293509) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443138197) (lf 139654889193596) (lf 16443138197) (lf 16443138197)) (node (lf 729111) (lf 116009885728810) (lf 729111) (lf 729111)) (lf 132507192107217)) (node (node (lf 3422740499) (lf 3359091) (lf 3422740499) (lf 3422740499)) (node (lf 140200686117047) (lf 139653010145376) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 130856849883196) (lf 6510321749) (lf 6510321749)) (lf 17114800375)) (node (node (lf 7969822190145161576584) (lf 136349643374616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 44535120437257) (lf 122604673794056) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167)) (lf 141304358985919)) (node (node (lf 1400971) (lf 7822347315643144585246) (lf 1400971) (lf 1400971)) (node (lf 100949364644899552838074382) (lf 116008409333780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792429645) (lf 1099008062188847212) (lf 68726792429645) (lf 68726792429645)) (lf 3408153))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 90117) (lf 90117)) (node (lf 11476967565) (lf 9371900839435329765406) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092566125297862) (lf 1044951121959649300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 7010591501604692099110) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900803497552822404) (lf 3375433) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101167016476820) (lf 116560447045686) (lf 101167016476820) (lf 101167016476820)) (node (lf 103367511432038938879508502) (lf 950373881993625642) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507191877809)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 140200551833759) (lf 139654620758136) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 17181696060) (lf 8389369933) (lf 8389369933)) (lf 17114783975)) (node (node (lf 1270031589404983306) (lf 9150485864056349065240) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 99135164195684672269221896) (lf 1062972116733624328) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 1153055654153191432) (lf 7449927719) (lf 7449927719)) (lf 9445881521099197104318))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 16040468651) (lf 139650191573046) (lf 16040468651) (lf 16040468651)) (node (lf 53331750395977) (lf 122609506451536) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1153055657374416952) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3473749) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091751) (lf 9371900852629469298742) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 116010288382000) (lf 1777753) (lf 1777753)) (lf 1990771)) (node (node (lf 1745045) (lf 3408255) (lf 1745045) (lf 1745045)) (node (lf 106115288670369) (lf 9371864833728054919240) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441441) (lf 140751650029648) (lf 141302345441441) (lf 141302345441441)) (lf 141303956185273)) (node (node (lf 10551960965571011592206) (lf 9298275989428408090648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262138234951729288) (lf 950360685840629772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642341) (lf 1153025967607234572) (lf 66528037642341) (lf 66528037642341)) (lf 141304224686305))) (node (node (node (lf 13221666949) (lf 3227955) (lf 13221666949) (lf 13221666949)) (node (lf 16040583311) (lf 131954281152576) (lf 16040583311) (lf 16040583311)) (node (lf 123709085556937) (lf 1044957720103157796) (lf 123709085556937) (lf 123709085556937)) (lf 132507192058063)) (node (node (lf 10671480971) (lf 3195235) (lf 10671480971) (lf 10671480971)) (node (lf 1405158271937331224) (lf 116561655005256) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16711950553) (lf 1004410480989077554) (lf 16711950553) (lf 16711950553)) (lf 68727329300565)) (node (node (lf 12282159239) (lf 9371657641756916432920) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565910847266820) (lf 9298167931624653324364) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990885) (lf 720654014831771656) (lf 1990885) (lf 1990885)) (lf 16980599019)) (node (node (lf 15101075617) (lf 7084369466302363254814) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 122606285078542) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 1062939682751217700) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 168232929902643) (lf 136353267253326) (lf 168232929902643) (lf 168232929902643)) (node (lf 64327135043605) (lf 1004417077253636134) (lf 64327135043605) (lf 64327135043605)) (lf 62129856716849)) (node (node (lf 5436219405) (lf 3162479) (lf 5436219405) (lf 5436219405)) (node (lf 173731159212093) (lf 136353267253326) (lf 173731159212093) (lf 173731159212093)) (node (lf 104576584825608356753915930) (lf 140751649833016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980549845)) (node (node (lf 101715631349911) (lf 7822239225953552613400) (lf 101715631349911) (lf 101715631349911)) (node (lf 12027736546106405347334) (lf 950336496316022792) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906709733) (lf 7674647250169005228040) (lf 15906709733) (lf 15906709733)) (lf 140754468897004)) (node (node (lf 12282290311) (lf 7527136360068471586846) (lf 12282290311) (lf 12282290311)) (node (lf 1062963875027697860) (lf 1062972117136277518) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846282987) (lf 882809991307231294) (lf 16846282987) (lf 16846282987)) (lf 3326221)))) (node (node (node (node (lf 155659) (lf 3440927) (lf 155659) (lf 155659)) (node (lf 15906250917) (lf 9372062969021915398174) (lf 15906250917) (lf 15906250917)) (node (lf 8781650092016033906830) (lf 1098994317488193556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 7010591507102250238000) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 3490121) (lf 1006739467) (lf 1006739467)) (node (lf 134152767963284) (lf 138550679928886) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023641) (lf 1062965521945559082) (lf 2023641) (lf 2023641)) (lf 141303419347153)) (node (node (lf 1243039678052057092) (lf 3449251) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356260921) (lf 8265060184905422045248) (lf 35738356260921) (lf 35738356260921)) (node (lf 778271) (lf 1071979319612260414) (lf 778271) (lf 778271)) (lf 2039929)) (node (node (lf 10671579283) (lf 9150503878454858579992) (lf 10671579283) (lf 10671579283)) (node (lf 110514274869385) (lf 950340894631034892) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 792721504743063564) (lf 16577798375) (lf 16577798375)) (lf 141304359002353))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 12819243151) (lf 1687630) (lf 12819243151) (lf 12819243151)) (node (lf 6510223437) (lf 134154579869812) (lf 6510223437) (lf 6510223437)) (node (lf 62129856897103) (lf 140751447654460) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1207006482449645572) (lf 3490135) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135802505322675) (lf 9372080996614564446262) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 1004410480854859824) (lf 5973385241) (lf 5973385241)) (lf 16577896691)) (node (node (lf 3691192343) (lf 3539327) (lf 3691192343) (lf 3691192343)) (node (lf 869299194036617376) (lf 8855392028460266979400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1153045214564909216) (lf 1099005866588143720) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 9445854497302812229816)) (node (node (lf 86441664369572064459407374) (lf 1294366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302231115) (lf 950363984375562252) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 792711603769704462) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 141303956250817))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731369614) (lf 113263120072776) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855446076609906966728) (lf 140752454975524) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16175194319)) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953526455) (lf 138551887888456) (lf 12953526455) (lf 12953526455)) (node (lf 16711884953) (lf 116010825252920) (lf 16711884953) (lf 16711884953)) (lf 139104933028083)) (node (node (lf 31337759301653) (lf 109961363914776) (lf 31337759301653) (lf 31337759301653)) (node (lf 112713432342661) (lf 8265096221399022469198) (lf 112713432342661) (lf 112713432342661)) (node (lf 133056612319460) (lf 7674512142180183867400) (lf 133056612319460) (lf 133056612319460)) (lf 2072701)) (node (node (lf 19596091396) (lf 9297978755151535980574) (lf 19596091396) (lf 19596091396)) (node (lf 59928551661581) (lf 1004396184921784334) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 96767761154096) (lf 1925227) (lf 1925227)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 138552693194836) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1062972118746890278) (lf 134704470204565) (lf 134704470204565)) (lf 62129454063665)) (node (node (lf 1225023082331226120) (lf 3309935) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35738356211743) (lf 131955623329876) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 122608700391484) (lf 1728715) (lf 1728715)) (lf 8523817079)) (node (node (lf 119307280490633) (lf 105563317338136) (lf 119307280490633) (lf 119307280490633)) (node (lf 15503843527) (lf 1004392885984198664) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 1153022668803866632) (lf 16443613413) (lf 16443613413)) (lf 14093884496544902529118)) (node (node (lf 126456052375686) (lf 9150485867354883948574) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062963875027648652) (lf 140752454795278) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 1098982773421408318) (lf 1941613) (lf 1941613)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 129754184630436) (lf 109963377180726) (lf 129754184630436) (lf 129754184630436)) (node (lf 62127843434573) (lf 122606956314666) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 140749300006960) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2885804043) (lf 3490125) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 7600977392753112088630) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728663) (lf 1098994318964588586) (lf 1728663) (lf 1728663)) (lf 132506789224625)) (node (node (lf 1220755) (lf 3187075) (lf 1220755) (lf 1220755)) (node (lf 1441187619047702584) (lf 8855446067257749012544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 1044951125180874820) (lf 1826975) (lf 1826975)) (lf 13872496543863466164312)) (node (node (lf 10805747853) (lf 8265096191712208519192) (lf 10805747853) (lf 10805747853)) (node (lf 114912455598217) (lf 950350790235832332) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 140748226920460) (lf 16040911047) (lf 16040911047)) (lf 141304358969569))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 11476983951) (lf 2031736) (lf 11476983951) (lf 11476983951)) (node (lf 7583965257) (lf 950352990869733412) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 7674728344649111994430) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 9076626847213796245654) (lf 116561118134336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 1071979318672736304) (lf 8120901705) (lf 8120901705)) (lf 9224480056519836713138)) (node (node (lf 10268893331) (lf 7379409281792660979736) (lf 10268893331) (lf 10268893331)) (node (lf 1153027619828400288) (lf 9372026963314640552008) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 876645) (lf 1099008066416705644) (lf 876645) (lf 876645)) (lf 2056315)) (node (node (lf 8191210140627843104910) (lf 113260301500446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893214411) (lf 1044951121422778380) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 1153049057485979662) (lf 136905372803303) (lf 136905372803303)) (lf 9482770506747171700928))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (node (lf 7583834161) (lf 139651399532616) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670280) (lf 1004399485067329574) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16040911055)) (node (node (lf 1006739465) (lf 3309929) (lf 1006739465) (lf 1006739465)) (node (lf 136902151184567) (lf 123158993305676) (lf 136902151184567) (lf 136902151184567)) (node (lf 761883) (lf 950373882933149752) (lf 761883) (lf 761883)) (lf 16980549875)) (node (node (lf 10330573011789929414664) (lf 131951596797976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 954875284611965060) (lf 9150593983432754987092) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258181) (lf 936836692550746120) (lf 7047258181) (lf 7047258181)) (lf 14020088513050675347516)) (node (node (lf 1351813) (lf 112160789856286) (lf 1351813) (lf 1351813)) (node (lf 100344827939109294114947084) (lf 950360685974847502) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 140749435043890) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 16443187379) (lf 138554572243056) (lf 16443187379) (lf 16443187379)) (node (lf 1098995421161226388) (lf 1004399485335765034) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13577312604388730732592)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 1432213955031851062) (lf 131956428636256) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1663131) (lf 127558314950716) (lf 1663131) (lf 1663131)) (lf 8523800679)) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259987013) (lf 950357387037261832) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813)) (lf 115457101795695841518534718)) (node (node (lf 163834346430474) (lf 9150503881753393463326) (lf 163834346430474) (lf 163834346430474)) (node (lf 100948774286038799349235726) (lf 950356288330924052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 140751448309840) (lf 68727060930661) (lf 68727060930661)) (lf 3277077)))) (node (node (node (node (lf 80273610948740) (lf 3309861) (lf 80273610948740) (lf 80273610948740)) (node (lf 129754184581260) (lf 123157516910646) (lf 129754184581260) (lf 129754184581260)) (node (lf 5436465225) (lf 14161281084) (lf 5436465225) (lf 5436465225)) (node (lf 16980484325) (lf 140749836877880) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 7822347328837284118582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023623) (lf 950357389721616432) (lf 2023623) (lf 2023623)) (lf 8892402629997261095088)) (node (node (lf 14295441557) (lf 3416479) (lf 14295441557) (lf 14295441557)) (node (lf 106115691389105) (lf 8265060189303468556360) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 1099000917779185732) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 13872496542763149099064)) (node (node (lf 10335977612) (lf 8855446045267516456984) (lf 10335977612) (lf 10335977612)) (node (lf 128107132035209) (lf 950356287794053132) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 7674674273965792755724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304358772929))) (node (node (node (lf 10000375941) (lf 3260721) (lf 10000375941) (lf 10000375941)) (node (lf 16040419471) (lf 112163071557696) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595533) (lf 122606552842276) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 1153055658179723332) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 138551351017536) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 140752455073840) (lf 14564368585) (lf 14564368585)) (lf 68727329415253)) (node (node (lf 10671546515) (lf 8264852997332330070040) (lf 10671546515) (lf 10671546515)) (node (lf 42336097181701) (lf 9150512914241415659596) (lf 42336097181701) (lf 42336097181701)) (node (lf 942187) (lf 140753864646772) (lf 942187) (lf 942187)) (lf 8523833459)) (node (node (lf 12953329823) (lf 136350046027806) (lf 12953329823) (lf 12953329823)) (node (lf 13893197963) (lf 1098994316951322636) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 8707691946493453205524) (lf 132506789388489) (lf 132506789388489)) (lf 9482761497348356702400))) (node (node (node (lf 10134560903) (lf 3326269) (lf 10134560903) (lf 10134560903)) (node (lf 16174817457) (lf 136353133035596) (lf 16174817457) (lf 16174817457)) (node (lf 1745107) (lf 116009617293350) (lf 1745107) (lf 1745107)) (lf 62129856946281)) (node (node (lf 5435940873) (lf 3244397) (lf 5435940873) (lf 5435940873)) (node (lf 16711622809) (lf 139651667968076) (lf 16711622809) (lf 16711622809)) (node (lf 679963) (lf 1062965522885083192) (lf 679963) (lf 679963)) (lf 16980582645)) (node (node (lf 10330573028832560971784) (lf 100065759117336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 7674593206973476683784) (lf 7315693605) (lf 7315693605)) (lf 141304224719085)) (node (node (lf 161635054829607) (lf 131951999451166) (lf 161635054829607) (lf 161635054829607)) (node (lf 130306155323589) (lf 1004407180038225934) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 140749837697080) (lf 16040960235) (lf 16040960235)) (lf 3293449))) (node (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416491669) (lf 105565330604086) (lf 12416491669) (lf 12416491669)) (node (lf 778263) (lf 950363986388828202) (lf 778263) (lf 778263)) (lf 141303419363561)) (node (node (lf 10134659219) (lf 3178869) (lf 10134659219) (lf 10134659219)) (node (lf 12953575583) (lf 136355548954736) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 134154579509308) (lf 6510321741) (lf 6510321741)) (lf 16712130791)) (node (node (lf 7969822190145161560200) (lf 138548666662936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57730333745221) (lf 1004407179635572744) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 8781587002582412951560) (lf 7986815079) (lf 7986815079)) (lf 141304358953199)) (node (node (lf 1925291) (lf 9150512888952648220702) (lf 1925291) (lf 1925291)) (node (lf 131405666967755) (lf 122605479100436) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 140753327358060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424537))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 155653) (lf 155653)) (node (lf 15906201765) (lf 9150666011339979096094) (lf 15906201765) (lf 15906201765)) (node (lf 8191291231262545068174) (lf 1044957719029415956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 140748628918310) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 109961364447366) (lf 3408201) (lf 109961364447366) (lf 109961364447366)) (node (lf 134152768077988) (lf 123157516910646) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777875) (lf 1004417077522071594) (lf 1777875) (lf 1777875)) (lf 141303419347177)) (node (node (lf 46730922074131) (lf 3375481) (lf 46730922074131) (lf 46730922074131)) (node (lf 17114325151) (lf 139654889193596) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 950373883335802942) (lf 794719) (lf 794719)) (lf 17114783927)) (node (node (lf 1302683) (lf 9371846792941266337816) (lf 1302683) (lf 1302683)) (node (lf 99135754527527676485877768) (lf 1071979315988381704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798631) (lf 720654015100207116) (lf 7986798631) (lf 7986798631)) (lf 9445881518900173848766))) (node (node (node (lf 4630585349) (lf 3260711) (lf 4630585349) (lf 4630585349)) (node (lf 12819243175) (lf 1572928) (lf 12819243175) (lf 12819243175)) (node (lf 62127843418185) (lf 127558315409512) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 936853181466918972) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 9372026953419035902006) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 122607358148656) (lf 6510288981) (lf 6510288981)) (lf 7852679219)) (node (node (lf 14295408773) (lf 3441023) (lf 14295408773) (lf 14295408773)) (node (lf 141300197695665) (lf 7822347338732888768584) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 1062977069569114216) (lf 141302345375905) (lf 141302345375905)) (lf 136904835801273)) (node (node (lf 10551960982613777399830) (lf 9372062965723380514840) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443769480) (lf 1004403881369075724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500738633) (lf 792721504877281294) (lf 66527500738633) (lf 66527500738633)) (lf 141304224686273))) (node (node (node (lf 13221798021) (lf 3277107) (lf 13221798021) (lf 13221798021)) (node (lf 855780697633505422) (lf 136352327729216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178579145) (lf 1062972118612672548) (lf 132505178579145) (lf 132505178579145)) (lf 16175194343)) (node (node (lf 113810124955787) (lf 3228003) (lf 113810124955787) (lf 113810124955787)) (node (lf 1405189058732695606) (lf 123158724870216) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101272217) (lf 1044951123972915250) (lf 15101272217) (lf 15101272217)) (lf 13724936103172250681444)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11953940565911115702276) (lf 9298239989218691383372) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1925351) (lf 7674485120582419595272) (lf 1925351) (lf 1925351)) (lf 17114816755)) (node (node (lf 123708011454617) (lf 7379517371482252951582) (lf 123708011454617) (lf 123708011454617)) (node (lf 59928820162629) (lf 1004392886386851854) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 140748495519780) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 168232929878034) (lf 138552290541646) (lf 168232929878034) (lf 168232929878034)) (node (lf 102762974726248130400632900) (lf 1044951123167608870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129722695761)) (node (node (lf 5436219401) (lf 3211631) (lf 5436219401) (lf 5436219401)) (node (lf 21207416893) (lf 138552290541646) (lf 21207416893) (lf 21207416893)) (node (lf 1827019) (lf 116011227922492) (lf 1827019) (lf 1827019)) (lf 16443547861)) (node (node (lf 101715094462601) (lf 9150404799263056248856) (lf 101715094462601) (lf 101715094462601)) (node (lf 13893181639) (lf 1004379691844468744) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 7010591485112017682440) (lf 16443580645) (lf 16443580645)) (lf 2089087)) (node (node (lf 15503646887) (lf 9298023791147809767454) (lf 15503646887) (lf 15503646887)) (node (lf 936861435992506508) (lf 1071979316391034894) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943819) (lf 1044939577892864062) (lf 16040943819) (lf 16040943819)) (lf 3375377)))) (node (node (node (node (lf 1161938600137375748) (lf 3473695) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15906250893) (lf 9372080983420424912926) (lf 15906250893) (lf 15906250893)) (node (lf 1712209) (lf 122606553661476) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 7674674293757002055728) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812045835) (lf 3375437) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 1062972119015325738) (lf 1777815) (lf 1777815)) (lf 141303419347121)) (node (node (lf 1243039678253408260) (lf 3473785) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738356260913) (lf 8855355995265201438784) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843423) (lf 1099000917376532542) (lf 1843423) (lf 1843423)) (lf 66528440393785)) (node (node (lf 10671579275) (lf 9298077831044803428376) (lf 10671579275) (lf 10671579275)) (node (lf 114912455614601) (lf 1004384090159480844) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 828750301762093068) (lf 15638257863) (lf 15638257863)) (lf 141304359002337))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 16040583345) (lf 1736788) (lf 16040583345) (lf 16040583345)) (node (lf 7583965261) (lf 134155385176180) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 140753058463804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155211) (lf 3359067) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 950373882396278832) (lf 6510288969) (lf 6510288969)) (lf 16846332147)) (node (node (lf 2080563219) (lf 86871619387416) (lf 2080563219) (lf 2080563219)) (node (lf 1153027620231119024) (lf 9298113886230101524552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564843680) (lf 1099005867393450088) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9187586568371679461560)) (node (node (lf 105014166282383) (lf 105563719991326) (lf 105014166282383) (lf 105014166282383)) (node (lf 7181279307) (lf 1004407179904008204) (lf 7181279307) (lf 7181279307)) (node (lf 13282196222757368004680) (lf 1153018271159943182) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 141303956119745))) (node (node (node (lf 2617319431) (lf 3211577) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731336846) (lf 131954818023496) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1008921229322191048) (lf 950352991003951142) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114718443)) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 12416639129) (lf 139651399532616) (lf 12416639129) (lf 12416639129)) (node (lf 9150593986187708924056) (lf 122607895019576) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 136905641320661)) (node (node (lf 31337759301641) (lf 112160387203096) (lf 31337759301641) (lf 31337759301641)) (node (lf 117111478853765) (lf 9298113889528636407886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 792721504474628104) (lf 1876069) (lf 1876069)) (lf 68727329366077)) (node (node (lf 19596607525) (lf 9371765731446508404766) (lf 19596607525) (lf 19596607525)) (node (lf 100344827939109294114947140) (lf 950356287928270862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 855780696961564720) (lf 7449976939) (lf 7449976939)) (lf 3293443))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 133053122240658) (lf 139652204838996) (lf 133053122240658) (lf 133053122240658)) (node (lf 1098997070630109380) (lf 1071979318001647654) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13577312605488510992464)) (node (node (lf 1225023082331209736) (lf 3342703) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 69823350956087) (lf 136353669906516) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 116012436029500) (lf 2056403) (lf 2056403)) (lf 8121147447)) (node (node (lf 101715631349897) (lf 109961363914776) (lf 101715631349897) (lf 101715631349897)) (node (lf 13893165191) (lf 950352988990685192) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 936823494652952584) (lf 15906676933) (lf 15906676933)) (lf 14093884496544902398014)) (node (node (lf 1400875) (lf 9298059819944828796958) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 116009215361044) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 140750240350270) (lf 68727060930667) (lf 68727060930667)) (lf 3178773)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 1062946280492531852) (lf 112162400469046) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5436465229) (lf 122607358967856) (lf 5436465229) (lf 5436465229)) (node (lf 16980517101) (lf 8707691962986127622194) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680295) (lf 7822338321638029361206) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 1099000916034355242) (lf 1827015) (lf 1827015)) (lf 141303419117745)) (node (node (lf 14295408787) (lf 3219847) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047702576) (lf 9298167925027583557696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 1062965523690389572) (lf 1843297) (lf 1843297)) (lf 13872496543863466164280)) (node (node (lf 87971266199692) (lf 8855392002071987912728) (lf 87971266199692) (lf 87971266199692)) (node (lf 128107668906181) (lf 1004393985764278284) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 6789194529629104635916) (lf 16040911015) (lf 16040911015)) (lf 141304358969537))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 16040419495) (lf 2064508) (lf 16040419495) (lf 16040419495)) (node (lf 7584096337) (lf 1004396186398179364) (lf 7584096337) (lf 7584096337)) (node (lf 13503584177088541573198) (lf 8560172060188781084734) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 13758472325) (lf 3408225) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651826838) (lf 123158187999296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 1098994319367241776) (lf 5973286937) (lf 5973286937)) (lf 2007157)) (node (node (lf 10671562903) (lf 7526983234382605828120) (lf 10671562903) (lf 10671562903)) (node (lf 1613893) (lf 9372081006510169096264) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 140753327775852) (lf 942181) (lf 942181)) (lf 8523849851)) (node (node (lf 8191210140627843072142) (lf 116558836432926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15772262603) (lf 1044957718492545036) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 855771900063236116) (lf 132506789404873) (lf 132506789404873)) (lf 9482770506747171569856))) (node (node (node (lf 2617434119) (lf 3195197) (lf 2617434119) (lf 2617434119)) (node (lf 167133284139057) (lf 113263388508236) (lf 167133284139057) (lf 167133284139057)) (node (lf 1080987069898653896) (lf 950357389050527782) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 17114718415)) (node (node (lf 3288457229) (lf 3342697) (lf 3288457229) (lf 3288457229)) (node (lf 136901614297241) (lf 131955086458956) (lf 136901614297241) (lf 136901614297241)) (node (lf 778315) (lf 1004417078461595704) (lf 778315) (lf 778315)) (lf 16443662549)) (node (node (lf 10330573028832560988180) (lf 136349643374616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1026932878649892996) (lf 9298239993616737894484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258149) (lf 1062937482117349384) (lf 7047258149) (lf 7047258149)) (lf 14020088513050675216444)) (node (node (lf 1876133) (lf 113260301500446) (lf 1876133) (lf 1876133)) (node (lf 100344827939109294114897932) (lf 1004403881503293454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255299691) (lf 101165807665208) (lf 8255299691) (lf 8255299691)) (lf 3482023))) (node (node (node (lf 4899151881) (lf 3227973) (lf 4899151881) (lf 4899151881)) (node (lf 12013838485) (lf 139654083887216) (lf 12013838485) (lf 12013838485)) (node (lf 729159) (lf 950357389318963242) (lf 729159) (lf 729159)) (lf 132507192107241)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 12953575607) (lf 136354475212896) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 129756532932668) (lf 2056347) (lf 2056347)) (lf 8523800631)) (node (node (lf 7969822190145161576596) (lf 123155503644696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729259986953) (lf 950360685572194312) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1153029265873731592) (lf 15369543845) (lf 15369543845)) (lf 141304358985975)) (node (node (lf 163834346430474) (lf 9298077834343338311710) (lf 163834346430474) (lf 163834346430474)) (node (lf 100949364644900102929465358) (lf 1004399483859370004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662989) (lf 1062977066146562152) (lf 62129722662989) (lf 62129722662989)) (lf 3293461)))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 11879669927) (lf 131953610063926) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192783) (lf 14966587452) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676941) (lf 7674701319752812838968) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 3539279) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 9371873831031705026614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1630359) (lf 1004400585250062384) (lf 1630359) (lf 1630359)) (lf 9445818464107209818288)) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (node (lf 106115691389089) (lf 8855355999663247949896) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348688) (lf 1062972121565462608) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956283625)) (node (node (lf 10738630796) (lf 9150593950447406153752) (lf 10738630796) (lf 10738630796)) (node (lf 8560262142083443769540) (lf 1004399483322499084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1153022669072302092) (lf 1908841) (lf 1908841)) (lf 141304224751857))) (node (node (node (lf 11074117765) (lf 3326257) (lf 11074117765) (lf 11074117765)) (node (lf 12819161231) (lf 113262583201856) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573321) (lf 1004407181514620964) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 1153055658985029712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080497675) (lf 3514795) (lf 2080497675) (lf 2080497675)) (node (lf 66524816023607) (lf 139650862661696) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 950360688390766642) (lf 16711885013) (lf 16711885013)) (lf 68727597867109)) (node (node (lf 12282159251) (lf 8855148807692109463576) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 9298086866831360507980) (lf 55531042086981) (lf 55531042086981)) (node (lf 1594336947366314084) (lf 720652915320127496) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8523833451)) (node (node (lf 15100813471) (lf 138549069316126) (lf 15100813471) (lf 15100813471)) (node (lf 1053955576194228362) (lf 1099000914021089292) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136904835899593) (lf 140747420958740) (lf 136904835899593) (lf 136904835899593)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3211583) (lf 11208302727) (lf 11208302727)) (node (lf 16174817457) (lf 138552156323916) (lf 16174817457) (lf 16174817457)) (node (lf 1990867) (lf 122606687060006) (lf 1990867) (lf 1990867)) (lf 62129856946257)) (node (node (lf 5436219407) (lf 3260781) (lf 5436219407) (lf 5436219407)) (node (lf 1116998273120780440) (lf 116562057658446) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1007691) (lf 1071972722139840568) (lf 1007691) (lf 1007691)) (lf 16712114405)) (node (node (lf 88520954929301) (lf 7379517368183718068248) (lf 88520954929301) (lf 88520954929301)) (node (lf 5302198343) (lf 9298240000213807661152) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 7674611221371986198536) (lf 7852564549) (lf 7852564549)) (lf 140754468946164)) (node (node (lf 161635054706694) (lf 136350046027806) (lf 161635054706694) (lf 161635054706694)) (node (lf 114912724033677) (lf 950367283044712462) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 104464342564924) (lf 16846266603) (lf 16846266603)) (lf 3178765))) (node (node (node (lf 83572078723204) (lf 3211591) (lf 83572078723204) (lf 83572078723204)) (node (lf 16443187365) (lf 109963377180726) (lf 16443187365) (lf 16443187365)) (node (lf 974919) (lf 1004407181917274154) (lf 974919) (lf 974919)) (lf 132507192074449)) (node (node (lf 12013707411) (lf 3228021) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 138554572243056) (lf 17114341567) (lf 17114341567)) (node (lf 8389402717) (lf 17180549180) (lf 8389402717) (lf 8389402717)) (lf 16712130743)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 950373879711924232) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 9002947931467330224136) (lf 7047274567) (lf 7047274567)) (lf 140204578824383)) (node (node (lf 11879669925) (lf 9298086841542593069086) (lf 11879669925) (lf 11879669925)) (node (lf 131405666967751) (lf 1004410478975811604) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148749317144652) (lf 140753864228980) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3473689))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 90119) (lf 90119)) (node (lf 15906201741) (lf 9298239963929923944478) (lf 15906201741) (lf 15906201741)) (node (lf 8781650092566125297806) (lf 1062965520469164052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177963) (lf 936842186350624810) (lf 16175177963) (lf 16175177963))) (node (node (lf 109961364447364) (lf 3424585) (lf 109961364447364) (lf 109961364447364)) (node (lf 134152768077972) (lf 131953610063926) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827033) (lf 1044951123436044330) (lf 1827033) (lf 1827033)) (lf 132507057856721)) (node (node (lf 46730922074117) (lf 3408249) (lf 46730922074117) (lf 46730922074117)) (node (lf 1144019871287656606) (lf 8265042170506912530496) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 1004417078864248894) (lf 778319) (lf 778319)) (lf 16577781943)) (node (node (lf 1269907) (lf 8265060162915189489688) (lf 1269907) (lf 1269907)) (node (lf 99135754527527676485861384) (lf 1099000913752653832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 6789041407241773760524) (lf 6912794663) (lf 6912794663)) (lf 9408965512754617893054))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 11879637135) (lf 1638472) (lf 11879637135) (lf 11879637135)) (node (lf 5436448841) (lf 129757338665068) (lf 5436448841) (lf 5436448841)) (node (lf 62129856929871) (lf 140750239547452) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5167489035) (lf 3359063) (lf 5167489035) (lf 5167489035)) (node (lf 135802102669479) (lf 9298276005921082507318) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 1004407182319927344) (lf 5973385289) (lf 5973385289)) (lf 7986896947)) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 141300197695649) (lf 8265069196502723313736) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564909264) (lf 1062977070374420584) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 9445854497302812360920)) (node (node (lf 10551960982613777399822) (lf 9372080980121890029592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443753096) (lf 116007872462860) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 1153011674090078222) (lf 66528037642313) (lf 66528037642313)) (lf 141304224555201))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176731369638) (lf 138551351017536) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353741) (lf 1071979317867429924) (lf 132506252353741) (lf 132506252353741)) (lf 140203907735759)) (node (node (lf 13892706443) (lf 3260771) (lf 13892706443) (lf 13892706443)) (node (lf 11511308769138242404376) (lf 131954818023496) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16711885001) (lf 1062965522482430002) (lf 16711885001) (lf 16711885001)) (lf 13724936101522781798484)) (node (node (lf 1253401) (lf 1245208) (lf 1253401) (lf 1253401)) (node (lf 117111747322053) (lf 9372026965513663807564) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (lf 17114816747)) (node (node (lf 1008911880453079192) (lf 7527091324072197799966) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535388872717) (lf 1004393985898496014) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465800) (lf 140748898172970) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1044957720237375526) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129722695729)) (node (node (lf 1225023080049508360) (lf 3244399) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 173731159212093) (lf 139651802185806) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056415) (lf 122608297689148) (lf 2056415) (lf 2056415)) (lf 9298276040563618513108)) (node (node (lf 88520954912905) (lf 9297978751853001097240) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503794375) (lf 1004380791356112904) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477)) (lf 69827243663423)) (node (node (lf 15503515783) (lf 9371810767442782191646) (lf 15503515783) (lf 15503515783)) (node (lf 1062963875027697804) (lf 1098994317085540366) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943787) (lf 1062953976402378814) (lf 16040943787) (lf 16040943787)) (lf 3440913)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 15906152589) (lf 1490998) (lf 15906152589) (lf 15906152589)) (node (lf 44535523156041) (lf 122606687879206) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 1153022671488221232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 9371810780636921724982) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728711) (lf 1071972721200316458) (lf 1728711) (lf 1728711)) (lf 132507057660081)) (node (node (lf 10268876947) (lf 3506553) (lf 10268876947) (lf 10268876947)) (node (lf 35738356228145) (lf 8265069192104676802624) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 140751649882174) (lf 1827023) (lf 1827023)) (lf 66528440295481)) (node (node (lf 10805797013) (lf 9371864807339775852568) (lf 10805797013) (lf 10805797013)) (node (lf 128106595147913) (lf 122606285062156) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 855771899526365196) (lf 15638257831) (lf 15638257831)) (lf 141304359002305))) (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 16040468623) (lf 1835104) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192777) (lf 17181696160) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 140753326932028) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758472331) (lf 3391835) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 112163071557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 1062965522348212272) (lf 8120967257) (lf 8120967257)) (lf 16443662515)) (node (node (lf 2080563207) (lf 6715326495137909162008) (lf 2080563207) (lf 2080563207)) (node (lf 1153027620231119008) (lf 8855446071655795523656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397715736690848) (lf 1071986468652433516) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 9445854497302006923448)) (node (node (lf 8191075032088930599054) (lf 109961766567966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5167996939) (lf 1004410478438940684) (lf 5167996939) (lf 5167996939)) (node (lf 13282196226605860044872) (lf 7674674275065304383502) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 141303419248833))) (node (node (node (lf 4764803079) (lf 3227961) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176328683662) (lf 136352864600136) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1080978823360118984) (lf 1004396186532397094) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16040943823)) (node (node (lf 13892837519) (lf 3211625) (lf 13892837519) (lf 13892837519)) (node (lf 16711622839) (lf 113263388508236) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 1004407182856798264) (lf 761931) (lf 761931)) (lf 16712114419)) (node (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747289221) (lf 8855446074954330406990) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 828750301493657608) (lf 7315726437) (lf 7315726437)) (lf 68727329235005)) (node (node (lf 160535408844804) (lf 105563719991326) (lf 160535408844804) (lf 160535408844804)) (node (lf 100344237589254090412032012) (lf 1004399483456716814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255283307) (lf 936845490254381104) (lf 8255283307) (lf 8255283307)) (lf 3318163))) (node (node (node (lf 1677795335) (lf 3547567) (lf 1677795335) (lf 1677795335)) (node (lf 12416606373) (lf 131956428636256) (lf 12416606373) (lf 12416606373)) (node (lf 972894631594852500) (lf 1098994318696153126) (lf 972894631594852500) (lf 972894631594852500)) (lf 13577312605488510795824)) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 138552693194836) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 122609505796156) (lf 1728667) (lf 1728667)) (lf 8523800691)) (node (node (lf 119307817394313) (lf 112160387203096) (lf 119307817394313) (lf 119307817394313)) (node (lf 1035941177416278150) (lf 1004396184519131144) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676901) (lf 140746615652360) (lf 15906676901) (lf 15906676901)) (lf 14093884496544365527102)) (node (node (lf 19998793738) (lf 9371846796239801221150) (lf 19998793738) (lf 19998793738)) (node (lf 61028331806735) (lf 950352989795991572) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722712141) (lf 1062957274937262148) (lf 62129722712141) (lf 62129722712141)) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 129754184630412) (lf 113261912113206) (lf 129754184630412) (lf 129754184630412)) (node (lf 53331750412361) (lf 116010826072120) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177933) (lf 1153035865762168882) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 3408207) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 9150503894947532996662) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023647) (lf 140751649718314) (lf 2023647) (lf 2023647)) (lf 9445818464107210014928)) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 1441187619047669808) (lf 9372081002112122585152) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1062972120760156228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 13872496543863466033208)) (node (node (lf 10738679956) (lf 9150539907251877609496) (lf 10738679956) (lf 10738679956)) (node (lf 128106595131529) (lf 950352989259120652) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1153018271025725452) (lf 16577781927) (lf 16577781927)) (lf 141304358904033))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 12819193999) (lf 2080894) (lf 12819193999) (lf 12819193999)) (node (lf 114912858317001) (lf 1004399484933111844) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541540430) (lf 1153035866567475262) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13758472325) (lf 3440993) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 1099000916437008432) (lf 8120901657) (lf 8120901657)) (lf 68727597867123)) (node (node (lf 10268893319) (lf 7600770210677578252312) (lf 10268893319) (lf 10268893319)) (node (lf 46734412161093) (lf 8265069198701746569292) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 140753327874156) (lf 876647) (lf 876647)) (lf 8389615731)) (node (node (lf 8191210140077751713934) (lf 123155906297886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758980235) (lf 1062972117002059788) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 1062937482922655764) (lf 136904835915977) (lf 136904835915977)) (lf 9482770506746634698944))) (node (node (node (lf 4765048839) (lf 3244349) (lf 4765048839) (lf 4765048839)) (node (lf 1581233) (lf 123158993305676) (lf 1581233) (lf 1581233)) (node (lf 696403) (lf 950360687585460262) (lf 696403) (lf 696403)) (lf 9372026984762366017742)) (node (node (lf 5435940877) (lf 3178861) (lf 5435940877) (lf 5435940877)) (node (lf 12953526425) (lf 136353133035596) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 1044951124375568440) (lf 680011) (lf 680011)) (lf 139104933028069)) (node (node (lf 84628054252196339615170568) (lf 138548666662936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1026937276696404100) (lf 9372026969911710318676) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852630117) (lf 140748226887688) (lf 7852630117) (lf 7852630117)) (lf 14020088513050138345532)) (node (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 116008006680590) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 855785095008075832) (lf 7449960491) (lf 7449960491)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 3260741) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443138213) (lf 138555109113976) (lf 16443138213) (lf 16443138213)) (node (lf 974937) (lf 950360687853895722) (lf 974937) (lf 974937)) (lf 141303419363565)) (node (node (lf 1812127763) (lf 3506545) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 138553498501216) (lf 106115691372703) (lf 106115691372703)) (node (lf 1126021966727823514) (lf 130856044576828) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 16712130803)) (node (node (lf 7969822186296669536392) (lf 131951596797976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729796874309) (lf 116007604027400) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455)) (lf 141304358985967)) (node (node (lf 163834346430474) (lf 9371864810638310735902) (lf 163834346430474) (lf 163834346430474)) (node (lf 100949364644900102929432590) (lf 950360686377500692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 140753058922600) (lf 68727060930637) (lf 68727060930637)) (lf 3375385)))) (node (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 12819243179) (lf 136351656640566) (lf 12819243179) (lf 12819243179)) (node (lf 6510223439) (lf 122608298491966) (lf 6510223439) (lf 6510223439)) (node (lf 16980484301) (lf 1153035866164822072) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091763) (lf 8855392018564662329398) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 950360688256548912) (lf 2023575) (lf 2023575)) (lf 9445818464106941382832)) (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 141300197744825) (lf 9150503904843137646664) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457315920) (lf 1071979320820219984) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141303956283577)) (node (node (lf 1302559) (lf 9150666008041444212760) (lf 1302559) (lf 1302559)) (node (lf 7969930299079227113608) (lf 950357387305697292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 140746884087820) (lf 66528037642343) (lf 66528037642343)) (lf 141304224751841))) (node (node (node (lf 13221601413) (lf 3162419) (lf 13221601413) (lf 13221601413)) (node (lf 16040583335) (lf 116561118134336) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595529) (lf 1004410480049553444) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 1153051262549065832) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080497671) (lf 3539297) (lf 2080497671) (lf 2080497671)) (node (lf 66524279136281) (lf 112163608428616) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368537) (lf 116010422599730) (lf 14564368537) (lf 14564368537)) (lf 68727597867093)) (node (node (lf 10671546503) (lf 9150296712871999160344) (lf 10671546503) (lf 10671546503)) (node (lf 46734412128261) (lf 9371900864724097204300) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581)) (lf 17114833147)) (node (node (lf 12953329817) (lf 139648580960286) (lf 12953329817) (lf 12953329817)) (node (lf 1679437) (lf 140752454778892) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1153025968144105492) (lf 136905372803273) (lf 136905372803273)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 3244351) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 116562057658446) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1004407181648838694) (lf 1728659) (lf 1728659)) (lf 62129856946225)) (node (node (lf 3288440841) (lf 3309933) (lf 3288440841) (lf 3288440841)) (node (lf 21206925373) (lf 123159127523406) (lf 21206925373) (lf 21206925373)) (node (lf 614427) (lf 1071979319209607224) (lf 614427) (lf 614427)) (lf 16712114389)) (node (node (lf 84122774184073) (lf 7527091320773662916632) (lf 84122774184073) (lf 84122774184073)) (node (lf 6912860231) (lf 9298276029010826690656) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 7674638242969750470664) (lf 7852564517) (lf 7852564517)) (lf 140754468946156)) (node (node (lf 1324114369164140550) (lf 138549069316126) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130306155323533) (lf 1004417075643023374) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 114359947362364) (lf 15906726091) (lf 15906726091)) (lf 3244301))) (node (node (node (lf 900803497552822404) (lf 3293511) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443187349) (lf 112162400469046) (lf 16443187349) (lf 16443187349)) (node (lf 581655) (lf 950367284923760682) (lf 581655) (lf 581655)) (lf 132507192074417)) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 139654083887216) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 17181597756) (lf 6241820749) (lf 6241820749)) (lf 17114783987)) (node (node (lf 2080595987) (lf 7527172385566955733016) (lf 2080595987) (lf 2080595987)) (node (lf 57729796874249) (lf 1004417075240370184) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1153035862943596552) (lf 7047274535) (lf 7047274535)) (lf 9445881521099734106334)) (node (node (lf 11879669901) (lf 8855392005370522796062) (lf 11879669901) (lf 11879669901)) (node (lf 131405666967695) (lf 950373880517230612) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590604) (lf 765702100633337892) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p30719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19642e04f0f89761282786c6750b853c2e0148f098aaa0742783c06903d5179602185e49e0b09046a247318cce0952394c72909161cc2468c90311a13c0e1868eca9e03207c4148eff83ba3bf600381f29df70c4412a4ef98c9e152a3e1c8210f8620ac0f74ef7905a3b7c74c4ef38bae35ea778c74d1af11ef63de800c91c33b1c0288d7111c207723e0c7c100193bbe3f8890310ad3b660ed81dd052a01446b882371a8923862c188e09d8f0a4c0ed81d90b0601446bd823b1a893abe48188da9d571a146bf47c787c20d623dfc55d08c60d121c4c7f112061f7a0fac7bf1afa07d46b387c7071201046a587bf1afa01146b98463003a07d46b3826f1ac603d475748ff922620fa47dc30d05bd20060ac87d98fb220021c4c7bf1afa07d46b383890f8f1a943e3438983ea359c1c487c784de358a1c4c7c71a96097c07a8eab0711238611c8d7a91bb1b1c08587cf12010e263df8d7d1ada23746bc874d0aae1f1c6a588d711f61b1c23084631ae615d41ac83bf071217fc2e98d5c91bb1f1c6a581f51ace1efc6be820504de35746b186a501ea099476c8843120620b23e5c5cd0af217ec29e88d7122623023e3c1f504f6359a171c7c710ae0b7a0facec71a7e0b8c1028d5d1ada07d44708d5e80cb019425042e391fe01140fa8d5f1ada0c443df8d7d1af21d340ea85570f960efc1ac8ec108c212ec46e82751ac61a9417186c691bb2df423847cb83ea357c6b683110f7e35f46bc874d03aa155c173885710b21f1c3e588fd11ba17fc300853b1ddd3ba646e87cb1de10e263df8d7d1ada35e43a6855703ea357c5be8b7f0bfe18042e586590cce39146bb85890a9617042e186f707121acc27887450cae08ec20248ff83ea357c6b683110f7e35f46bc874d03aa155c7638d3f1ae600ac1e58ee91a9609d46b186a511fe0d041b88ef30f96237430086590cce39146bb8ef58b12170a779cd790f7e35f40fa8d5f1ada0c443a68ef190b20b8247fc7bf1afa35b46bc874d0aae07d46af887510ee1f1c3e588db11fe1804777c6c50cb2199c722870b1aee16242e04eed90ee23a447f4ee9879600ac3a6855708c60b9c1a28eb110ad3b1e0fa8d5f1ada0c443df8d7d0406083c6ae8d790e9a3b6476382e09dcb17ec12a8ee911b11efe6b687bf0ae607d41028ee503ea357c13e8d6706220b7c42a8eeb8f8620dc12a4e9d846e3a72774c915106d23861888eca8f7f35740fa8d5f1ada3b64414827d0f7e359c429831105bd1f4e3e988e09dcf244c40f4ee59af2357c32c86671c8a35dc6bf8ee38b121c742e04ee183ba01446a24edf8f8e208a465c53d0fa6232a76ec5d303e13b6e31085dd0bbe13da0f4c54b003607a42a5801b0e0e050c15a4ed99db207c469f85d3041e35e276cc08f03dd3b5e4108ed5922a20aa171c8fd0f8e215c1714ed19da220fa769c0f504c13b463df8ecf90a60b7a766c7cb10893b2e04782df1d9307bc763cebf10a53b1675f87dc9d8720843e1882b03e53b06022857506a91fd6022857506ad1f3e3e787f49d7f244c4144ebb904224544204d539a7e064c6a94eb7891a0ad275ace7b033507d675a8d730aea082c6bc8d6d041234fc0fe8d5d03a6023c2e98eb71a9607d46b182771afa155c6be874d1a96009c04785d316fa3aec2ff8ebd8156237c3f0c8b10fc13aee1df835506b23ae625d847083eb009c04780f503ea20a43df87dd0fda02ac08583bf08c20d6275bc5d304f609d41408d671ac635f42ab874d0d4a07d4414882d0f7e1f1c42988fb10860b8436282bd04c53ad61048d3f03fa3574047820b1af2174c1e5802b1d4707d441487bf1d453ace3ef8eb1920621d2757c10b1d561fb2756c08f01553aae3df883f04c93aa646d8ea79206205a752c55b005a0742751c7dd015523163e388c50a793a862fe8e9f9052244c46b4e9d81aa351274dc4b90a513a6602881dc967324844034b298906202c48588a896332ce458c8b1d082a2ca258cc42d08422c6274bc2bd0582251274ace1f1c560c2c71b4b398866109c20d8b389d270134748c57f03b93a3e5398a710d7e29a2746c1d3023e0a2a744c6af0aca1b9a290c50d0a4614843bf84f108051f5e74489ae8fab243448787d50fae22243ff838508fe055a745c8f511113a264dd85a71371172634885c78b9214fc2e34e878a1a116c25c84a09d0b143421c83b308093a0e0c281ae9d03143c7354395872a0e242504cab995632a42504bab97562eb42504e7f8bc6195a1d3ce57036e06360c6801a87430e9c24483a08bcb11ac2b883588bc717942f184f69cfb13240bb4e7b830e062400d4e79899205e273bc8b50b63246c45045af8b6214c42d74e75831a028a739c91b116939c61d583ce9cdf1444250877509ed11ee240847b0ed939b62878365076610dc2024e6b86ca1022734c50d0886149a733c3b307c5399628584b702520b040d48e6382b2398640389210fed397e16a84cb02f139763b6817b901e22f4494417182f612340b84e5b8ba617ea72cc5790bae18ca72bc13b031606da30cc6090c32152a72ac60b0c36152a729c4b7057e1c5a728c2eb1c91393e28284a509f2146a726c1850361392e27d842b0a39392609881a49c8f13ec21583ce9c8b35ec6bc865f1abd390e28284350962147a28bc4fb0a0a10ac04dc4b10a2d025e04b809b09ed) (ReplayFast.packedGroup 6 0x9fc6be48258a72357c2f08d711ada0c3476846a785c6205c6ad80f91ace163c0fa8d59005a3a940e88d790abe35f43908eab0b810b8e2f08d710a72357c6b6830d05c50b0e0fd854a81f317846b885391abe35b4186859d03e6358c1478f37102620544898915107e21341318ed304c20b0c16286a70d4a03e425b871302a6207e48787ff917a1ffa40bc1f31ac617846b882951e6e204c489881f107e00260ec800904c11f0e47f88128e4b158c2e0453983e6358c29c8d7d0d4a07d46ac855f0f8635744128d5b044e1c946a2809303ee20b4481881710862382412c7c31aba07cc6b185391afa1a942f08d71052a098c42288e9104a20bc4158d45045e35ec2eb85831c8920ae04980511e5a07da3e1c1f31ac614e46be86a50bc235c4110821d044635146ad8d7b052a01442c182631d76078229cc1f51ab21f0c29c855b1af208043e185390bc235c40f98d631aba21046a282271ab63c9414a882d120614d441548418bc221040fa8d590f8614e42aa8d770ab635e405d824f1e663c72420c7c30a7214c42f08d7103e6358c1118229045e35746ad8d45052a01440498ec303c11f0e2f08d7103e6358c29b87251ab60a544208d7b044608bc6ae8d4500a2024c3e181e090831c946ad853703e6358c2f08d71052a175c6ae82211a8a01440f08821122a210429d82628e4b08741148ef31ab914e62f08d7103e6358c3928539052a0a3c6ad8d67043a08a41138d5d1af635142bc80931aee07dc390882d1e3a240c6bc88171a7d14e629c8d7b044608a41178d5d1ab63514028809303ee208e41689031046076229cc53903e6358c2c18d5b043a089c6ae8d45012607dc41689031057210c13147259d8e35e43928915102a20ac4208edd1aba07cc6b185e11ae208746ad829503ea3564130800503a11c964108ec71af207d46ac87251ace3a74016827f1a951c960fa8d591e5e35743928edc9d8f3c5c74ec1f31ac607d46ac85e11ae207444098913103e20a40f88ef11aba356c11082951e3e3512722cefd03c134fe0fa8d5904fe3a946a548e183a2001413245e18bc234fc6ad45e18bc235740fa8d591e6e3ce44098d451226090c74e45e183e6358c11c8d7b0b063b64798881e83e717846b38f371026244c40f81f31ab639146b88f051aba08dc4708d449c8b07cc6ad8f371026244c414881f0bc2359c1498ec703b607646ae85371df907ce0f98d711a7f3cdc4098913105208c411f823d1e7a35720f9cf371026244c4148f151abe391469f80d51a8a09041198d7b1aba175c0f94e459e2a357c2f08d67061e3cdc409881512262454414883704aa39146ae8f231e6e3cfe4098f19922620a47934e459e2a08d41038e449e0b3cfc79b8813122620a478c81ef1ab6024c7824f3f9af6175c0f8882d1206205c79b4f338e3a35fa0f9c08f03e53cc648988131e6d3c7634485630b1e170278ac5e11ace07d46ac8f151e62357278ac5e11ace07d46ac8f151e3a356a78ac5e11ace07d46ac8d6d044e08946a28d7101260c2c0f7882d1052240c489881710a63c5479982e11a7e00b41068d4b1af21d3413c8d7c9e7b35ec6a28f3b8bae3cd279bc1f51e6e356278ecf1d0456351479cc0511e7207742988537039a3cac79a4f39903e20844898915102620ac0e685331e693c760fa8d591ae20a4c78e891310263cde0e68f010396156c6be8f171af11486244848b0a41216647488589e6b024c0f94f3383ea072c6ac4f31840207fc6bc8d3f0ab600a40e888131226207c797c21d043e356c7638d709e3b207c4148f1c9e5b14dc0f04f2b9d7e204a792cf211e4a07ba43cc8b110f13ca677388129e4b024c6bd822f1a890f661ec84f69e3f01440f04f1d83e207bc29b800703c13c6e3a682e49dc3174c2ff45e183ea35641398d7d0abe09c46a5802d03a2204c48988290bc23b846ad45e18bc23bc6114821d1af63c846ae4ee184e2352c0fa8d5904e635f42af802d03a2204c489881f0bc23bc47708583044635ea770c2211dc13c4632d8f1a8f97196c3e54eeb86d2006a5bec46306851c964168903102e07322f0cd5f0bc20a845be8b7f1e523c9400b806900ce018c1368d450a861ac46b684a11e3a204c48988291e4e35741188f1f1ae21c947888eea9e53357c2f081f51ab216542c78d7b1aee3c7c33085551aba07346b68eeb102635c4489823d10523514793c09303dd3c962f082a103d53c8e6a282411af63c862eb81f09e3f35dc6af85e1046a08c46bd8d710cc235b4775cf1d061a3bac40a45e18bc2244c4098f1d83ea356478082731af93c5e2b581f51ab20074018802d005235cc6a58d3f08d61f1a780c55f039917866ad881f04e209cc6a58d7d0bc23bc678c8d5c9d3b35ec2c185d71e0117860fa8d591ada00b40e588171206236c2af8e9d0bce17847788f1c9d3b07d46ac8d5f1ada00b40e588171206215c3ef8815122a20dc78f8d3f01aa351474e821b047635c46bd830d0b0609540ee8661000e35dc2b18f169e3f07d46ac8d5f005a072c40b890310ae236c2af82071af21d3478e82391ae20c341734f1d9af235ec7228f1b8b9a17ea74ece9d1abd3c66414881f03e207bc29b800703b90b8e17188169e2f07d46ac802d046e081c6b88d3f1ada0c3417380ab04aa1d2c1df86590c413c5640981f51ab23c4e01481ca9e23)) (q (ReplayFast.packedGroup 6 0x200640088be8b671e7436d85b30eba3ff47f350099f2a1c5a803c03300f940162b286e72007151c2e04d5d8e0635727d1c45b02463e8a800c6031f253ffe2c585c49ffb183c37087629ff7143c1b284a09d5f118c65a48f18a1a110c29448759d5e21d2443c8f1110d3fe648e8893917a224a7fbc8a512393dae2868f6a9feb15a42e14ff38df20b6c395872f0d9e16e2444c8f508fa22241c24ff18bee38ba28dc5050a353fbe0ac881f0e313e9e1668fa69fdb142c09481a49fd71b6c395482b90560c5a7f4c1031eb13f9e3a187410a953f9627a87609fc7242c4434fe18c1e180c2a54e6b8c9639aa7efc78b0e7e3d02295c50d0f4614aa48fc9210a12247c3b64f418a223d02421c90310853d3e37e86db1e9d358e6b1847908ee39727eec6fd05aa1cba7edc45f09413f6637687189f9f12fc7e741f58a260c0c0fa4e6b8a26033c735446788ae119a41fc50b107d3f5e2ed8f929fab0d741c24fd38ce62424478c90b11e1201e4038921120a1c627dfc4bd1f7d3f4637c872a8f9b003445887cc9d8f142c7634fcf8dc63d427e6c12902a9392628582f11c913d761b28f5c9f973a2c3fe48a5917a2292437c5c71bed1fae43787ea8fcf1fec3f34895924222520adc03500f905460ad847902a13f263d18f8a9f8f1fec4334fbf88b63efa236c45b08d9165e22d85969f8b22fc7e1c86d063123ce47a88f28b671bec2d987269f8314443c486f90f0137b66f6830d1bc13efe36c84709a7f34fc0bb4fbd90c60c5a7ddc43f1d01246636a854a9083142c4204829859a20a2157c2af123139762848e5c9f5712dc7d54fb99f3a1c5a755c5091d5504960818152822b049408a4fb78b4e0e127dac7a51f67096c1964fb1814a039a7d7c6490f753dfe28284fd0e6a3dfa7d6c5730505228628088a09f57055440f8716855f246c48342ad855a127c15748a18e6a1bac22b84a90d7e22827b8cf710e25397672e81a49f531c147c34fa7823604e425f81749f0f14443c78f869f4b115c35f84689f471b8c2384fa1898a3dbe09c82cd1edd20fe0d2883f062d228623488a1114a246c45e890712462474389876b1f3f196c3a84f9d8b62241a6adc505095e13f46ad4eb988b63ae27cdc457066e1192423c921108d3e6648387169f2f19347c94f959e0e2412453c921114e120a7c9c6ff0e06152a7c8cf25062d3e3e2708ed89f1b116c08d84bf08e13e2e28684490982149a436c86f10d93e26493889b91ea226a7c3c73f0f013e1603a81589f071b8c3ae417b8a160bc40bd4f8185ae05c27bfc76d1e2a146a7bec7a70a553dee25985a70e313dd628681bd1ee90bde0c282f69ea3116c7a84f7980ea03e27bbc09700353dd60a082ff1c993dce3a0875c9ee311f41c24f6f823205d27b6c7351db13dae22385269ed311fc0a94f6780ea054a0bdc73502f639227a4c4ad0862146245dc86310d6248445e880711763d240d24ec79d8e04a445f81a5102321bc4084849921621227b2c1551ec722dc3fdc90b0ff53d8637d86f70a9505ee0bd8ed8822b045400d4841908206927afc91b12321d5a74ec86310d6248445e880711760694269851a91fb0bb474e8efc905720ac48f46c58d8a215c48188fc9ebb191c2014f379e6e201a7adc7470e8a152a791c45d0e8a1aca407c80f1e460c527acc45b08e111b61a3846c9eaf375c1888dcc9eab116c2364f53917a22ea7a8c11b08e13d3e167872a9cc339840aa4f4d8a220c143248784810f3584042c085001e021a6a9c511060a1e022dcc5b91aa53c362c485631e193d2e052819a9e9311e428d4f478b3a0ae43974f458c9a19442a54f438d9e1b742a54f418c921dfa31dc63b0c82152a79ec4cb02e9358e2848d629e6f248445942f78a260bdc0a081b09ac7146c4598921100e247c6b14f338996352a798c1c1032d359e25584571acd3cbe7278f2d86263c9645d8f23917a21aa78fc4c70b7e1cba6b6cd6d11413c760998137003535ee28684c31af53c5e39a8e4f1db23c564598f079242247a782c6130ebd3bf628486f505da1db2779c119032d3bc608d81969db3142437a82f10ed935ee0e18d7a9d8f12c428d4eab8eda3a7648f892110c60c4a74dc2531b99043e08b810f003539ce286852a9c8b0d941d24d599ab21d526bec91b123135ee3d6852a9af30e1c450891b110935de22b84a508d235ce73b8e4e9ae3142439a88250eda24646b6c91b1245359e23481551142246c3fc4d63834a12043b64d5f826a05d26aec5890efd356e3aa851b1ab339cc48c4d538df214442d9854b0e8e18ec3bf4d4b827205d236bc0c101d51b2e36586d70a95351645e880e9a7f01b407548e18e2e211645d88bd121d2106189883f900e20ae4908862905304e438282b0904b1cd43aa48178a1a3a6a353c031039d178625d846e8b2f0d1c2374539858212dc0ac42e38b32165c25041f58e0a1e020f9c5991e0d03e629c8d5f03e6358c40b8d5b1e6e204c4898829107e03e4132800b01ea07bc4208d4a81f314e46af80f91aee3cdc40a8915106e204c4898829102e356c2f08d710a7607c46ae82351af6198412a830d1ad903e60fa8d5905c603e42a6856703a200c46b940f985c603e46b386a71a96209441548419aba08cc6a280d51aa520ae0f98d6303ea35644208265000a07442af882a908307cc6b186a51057) (ReplayFast.packedGroup 6 0xf9a883c1b7220b030c064801aa2073f940cb51018176415e21d83b320ad43fe73d8196a1fb0d7485750b9a1721d82733c43b1ccd43ee3408786a1f31e4437c872ea1ef3cdc28c50f58f121cfc879c6f90efd43c6244849d02ed43be37a9046a1db0ecc20550eb8aea0d62874c2831d120a2a873c89b1171439623f83f2a03f04dc80f50e38c5a43861fb83f508fe437e26f81a2a1bb3c1c44a87350c5a1dac23e83f6a0c3418473e46cb8ca2193436550db8936102a6bcc33709fe35e423350d99f7211a286bc7cd0b3e22a286ac6230ed5434e01f83549fef3fdc3a850d18a1204ac37a887d12521daa867c3f11f121daa866c1290182054c865c7fb20fd41ce21f9072a19311242608528836306140a082ff0361431e1ae80c120fe43167f183849ed30e1c1c284631ed1430e1e990c189ba1d4285fc27f032d4186263849d093e0e8c830872ca17b21643e45079896a1ad42398335070e41e41c150bb88fe056285cc4f107d142de01c807e9aa71cfc6a950b580b201fa859c735214f1bac85350b1825242be06088e8a15b226c40650ab8e6a1daa854c4810e2d429e316876aa14b00e401983ea8d671c0413486b2a14713743b550a189c21db27c7cb391e0e39267c78e48a13f12e47d1509d8f1a1cfc84dc70506021e0284cc4b90a4d425e2a5863d877218f420150958b9a153c2d585fd21272304467509191360fd2847c735211b1bac3b5508b9db23e547295089a0d6207c7ec5087806a01fa842c4e10ea1420e3ec892aa10300cc1f2503d8a8e1b9a09ec13d207941b6057906ca0ff202c44c88e8a0fb41ac40f8e528be717cc3a8505f85e2417c76c507b90aa0b7a83cc47f0e22056283bcf930efd41d6375876c9fd31ad47f444018bc610041de4fd9857e3f62839c365080941c625d8fa2a0df0cdc82a50618d6a4182836c3b707c941ae09582bf02b141a63758f7ea0cf0d741f9506580720d4a7b8c5a71ee1418e2b5872ca0c30cd423248ed828623b282fc9291a8a06a282ec4c30f52149a82dc4c30f3e149a82ccb391166146a82bc64b080d415627c86bf1c9e39de73b8464a0a72ce40d1505188ce413e2d888b50a35224644888a2a09b119c2d888b50a313ede1ae8fb6a09704ec00d50498dd6411e39a876ca08b17dc33750438962147a820c06d070540fe2ce872ca07b099c080503b8ae20d5281ccf9d08c93e661d984029acf12ac35f850108d2359c2d884811f3140de2618528a06b137c1f9503389f21afc818c5191cee11a2817c13b020140b62398ec1051540ae3e688a886eb1c641ba88a6a053159c1aa4f119e221c4a74ec5f70cd9248644789211d3a0cd435a8472a01f1ef43f64ff38d7e394a7aec1590ff6392a7a4c73f0f013c4623e83809d3b169c38d4e4b916e147a6bbcb391166147a490cfe3111e169c1c0847d0e31246e1d583f0922b159c1a8491382fe3fb2485c3650739242601a803908dd240e0a188f980be128247ac5eb0ea123b609e801a91d3141c80748e38a0a392a46cc4cb1fe523562828e9c9177141445d47d5896a1f521d3c513074d16e63c885b8919313e46bb48c7887e3d72461c5051e911a9e2b086a6917b153c78841a78a16069a28fc5050a3d0fce28383f288d3115c234446588ae119228ec5050a391db6284876c8357142c0d541a38a16068a0d4c50b03511dbe284876e8ed714243b547738a121dca1fcc50707f10fde28383f687e3141c1f843f58a0e0fd243ec8bd10f9222e45e888a8f8b240c3e247f192061fc2427c903109d220648a88808f8324543e04873922a21ca42ac91510a91fbe48a87ee902b245440a48c1922a2362448c8f511211fa647a87e88907242c241488f9216242243fc91b10fd218648d888e8d53248435444e39242138a401c861100522c643088ec915f218446a487b90c221ea1b1c8b106c5060e45881828fb722c43ed485191d221423f9c8e90fe522ae48988aa8f7b244c3de48ad9226238a354c8f90d5114f6463853c9157230429e48a9919214f2440c8c30a79138e45684e290ff22bc27144839152120a43ec8ab09050d8e43f8362900b21f41b1480391020d8a0c1c80503051f464018182801b1f4400647c98f9200323e2c7c50019409e2bf81dea04b04c40d2c50b0349408e25885198a0a1462236c4bb08d940860c281b9026a06c23b8c5090ee1394e3768e529ca3142c7284d5d8a2235727eec4cb1fb939ae21f8e6a9f4307047d04f3385aa3cca2f0c45b0bc13df62868f7c8f7f00bc3df4e838a263a0a359c45d0d65040622f81008a5b143429645298a1a14a2293c50d0a4d11ce22d847288df116c23744058a1e1012297c50d0a5d101e28784068807143c20144098a1e1022205c50f08151e1e28887868eff14443bf47838a221e0a72fc1391cbd06d628981b49c9b144c72641af8a2606ba0d8c513036106ce28981b28f0314443c047858a221e12478c4c111e10bde0dd82f69f831cfc7e04fa985f23ea2791c6ff1e4539a62608e689caf144c72b501f8036043c0998172a03b0d2c1f2501b80720f92320c7470e8a19042dc8f430e5140660c2814105fe06de28981b688e312f422d812308e1405e134854aa02b0d9c2505013866e0e0a808c5f71b01403e0d184df07e511c636f8470813712c428281591ec6026a806c4b11002393a805c3b307cd))) (q (q (ReplayFast.packedGroup 6 0x49960608a2a983330646844bcb81b22f2a931c8af104d498602c80d0a4bf07f41018b9c985b13a40cb4c27892a125c24c8487173a2ee41168baa983334bc11f8c6a8b8307542738b8f0406083c1048c13184e307460a925f18320c449318c2924c219643338c25185e16242e0871d1859498660a8c1d18320c442e99260a4c7174c32f926184aa482c41a525f983a309c273827d185b30b492ec76124b71d3451a52599e5607da92bc4c51ce5495601181cea4a7156c9278ea99d5217f2928c5790aaa47ac927c029039d49361c98ec0a49714c429b85fca49306fc0ce4feb8f423faa923c0c1083e35dc0d341c5898a07140ba50878bb618820afc05b02be421a922c4bd0db23d52321c64306d6100a921c3970ace00e41ab524183824322448c4a7112148fe2b1856b0e4d48f6256851e8f97153c3e54f3788ea11fc28c8f37034948ee05c819aa23312cc2d3911887e31074316923b0ed611dc23e851921ce0fc291dc9271252226c7a983f108ea146291cc0390ace0e5c1aa523784da0a2291ac11b08dd4836257920d0a3d48ce47988b8a41b483445c52318ada15c43b1522f851603f607e826ca45b059c03e522b9d4e0742818c4a5206148a63f588bea44f10e429350f781aa038c87b81a2a35346a438c5225897239ca911c58b0e11488621584351311487e0dd91f4a4330bec90c521d87ea486e2678518a43306ec198521789f61462065c4fb08521462062c0cb018a006a90ac4b1086201d428f8f6320d5484e45b8516a42348442265189a3120d0a908c6a107fe1a628d1c1310dda12bc17891a322eb45d428d500f80423fb40d4818102fe012c807810aa41f3e4c2a586510efd467e206851e9fd3223c3fd8fe88b2f12ec23685970d6a040c8cf520d91e619ba905cebf03e146d68da88b4a40f203444d880b0a16481a904c4b70b4e01d40ac8fcb070d481e060835d0906135c1f95205896e0552844c4b721113fa625b8fe91ca5480e26e83f09fd33fa40aa4893875618b41e988930ed5467e376919e8f07040c3c1520181b236c23c1c6490f0a1e0c245870308de3d642b88f5aa3ff0eec00d51fd8812101c24e84f3036d47ee25d85968bbf177c1de51f98202006a8fbc03b007e11ba8fac1850331063609d81b5036604fc0c651f39f261e128f8c0a5230710b48c14f978f023e5c3c151ef887e191c34f404f89ae0eac1d688a71152013c1b1518187a60f541d69181068547b6258851aa3d716ac8f4c8af1039456e8ad9024a3cf3ca40ee51e58dea3dfa827c4f9209d478e0dd91e0a05f44cc1a0418b831640ba09dc13b1c9947860c2819691c3238428d51df8c3e1d7a8eec3ff08a1476e20891d987560fd28ebc6b51f55475630a875ea3a713c43c1504b827e412a4c0c4a9096626028e8c6230efd3ee635f8fb88a5f1304224852ea39f0cdc7dccfb908c947363cd8dfca3970bf43c2489189fe0cdc44851c985fa0cc2730c1311cc24092866c35d2199471e37690d8a38b3a9c3ef51c38c2a086a0a2c0fb0289264e2578992a38304a47308feca37f010c1ac50cd80ea43328dec4d10a3546ee3b88f159e2a14628dcc131025624fa4c9c4a9096e264a8dbc4ff08d1420e2c6858b0941055e841815696a7265c2588b52a36b21841e951b3a31e14628d8cf650a2d46be0958154a35b0cdc23350098e6a40243b651ab8e2e46a64228518a34f12dc44787fb0e3212040aa512f866e44ba8d2c4410a59468e26984d11cb946860608db0a1b312a435f850121b1467e0958faaa33b111c2964da5919620726c2c4c11ce5350e6c28d4301be36928cdc4350a394666175813111aa0c4a8a1d1430a35465e1a681210bc1465620484890a4d45c68b8839ca3271f4c2fe519185a61bf478f518f923e22ca8c6c6bf0e2d190637c87810c821e128c5c6230f05462643d800ca30f21cc4265185813e006a8c1c5f707a546064558870a2ff1104325869ea2fb1c148b5517b8e6a422a8bcc2cb22ef0bd47da51759f1e22ca8b9c43b080d183e307863b0efd45c601c8358a2df15cc373516d8b56234442b516b8c921e127f9cff3108a393a8b4c33507c9459e3d5916585a6096c89a5163917e1fac0754f1f8f563c7a8b0c2d90659457e27c8518a2bb191c201515b9e6e393a8acc2df0ead455e17e86550f09455639787810f0a1b748a9c5891eb5454624f81b6a11301d42d39088a29f078c00d514d8b1215942a5513fa27e006a8a5c84b10923514724c9251c913e1e37587169007200c006478fa2921cfc3c7875f0ad63e1c7ebcfd70f0545263c7873f0eb9451e2b591458bb6152a8a1c8451ca54506008913f815e3ad289ec7350dd61d44389865b0ed5437e06090df07e944ee07381a3014a05f40cd51398182068a89bceb1068144d617a832ca26721ec40e51318ada0d52833c0c120cd2246232889107a944be27f8e7111221192449c89312513e767ce8712a25b120c492512b866a0fa2872d0e5034544a61b680cd1d09449e4628856a24b15c41a84fd18f263f42891cf530a35448609b8080a23f434c0cd511d86ca100a88dc4dd07a544664478fe31e2143064308d7d200317dc86083cc8c1f183c80051178756138a88ac03f06a5444e24f8174a22313cc1f3510f8ae20d5a886c35d1235442e27c84a508460cdc826504fa09e11a2884c3570ada) (ReplayFast.packedGroup 6 0xdc41df8baf00620d025c6c5110a1a15542af8bb5177a2efc38e875b0f6121662af8bbd0aaa2ed42b08baf004600b45b28b99171920ee288850d0f620b643db45ff892a125c24c848710b22e742ff81ff043e2eaa2ffc2e1173a20ec4098ebf10b217fc60c8bcf1e722fd45ed822f1a152fd6116822b17c92f3e5fa8bce983331f41168c9097eb024c0fb85d3184e083460c45ff9076204c75f8ee70bfe175c79d81f7000e23ec5e7cbcf045608945e34bcf97b6089c62f4b9d90b20b842e08b9d194e31241098c7317ea204c7738ebf189632cc11f824318a63ce45e74c4b8bae3cec0fb8bcf000e08f447d8c52989321646538b9d05c2081c658855b039a311e4098ee7046e08c411c8bcf18a632cc61fc05111f530e602e801a90b30b8461c885903fe20ec4098ee7187e08741108b951712311602881d8987f0a3461e485998720b845ce8ca5040e32c42ad81cd102620647738859187e314c622829319420a5464e82731e3632da622c1db03b2160c0288cb304762f3a61fc23324ce2f3a61ec5110a262e864d58ba1146d30e617085c118722e741098c7317ea204c7738ebf1e4232cc0f881ef0a6e001c04981dd179e09046294bf5892a125c24c84870d4e072c7808cab005a32dc1f085e517e930ee12e87b090771a9c0e581cd004600b42aa855f0ab620ec5e2820d175e2d945c68b99177930e6288851304ae30d651289ab18130bbc51b4bc5970630246998d17173311ac9214b9191f631722ffc25904ae143c2868b99041a32342ad85cd039a20743e98b910bfe17ec1df865d08a232125c8c5110a1a1d2c3db8c989077349c1068bb487df174c905881285c317045c883ef10760b846238c35186e08bc9338bc4986b290412882129483162428785110bb619d432b42e185c2095c5208c3d18923032618cedf03b92906311850f0a260ba452042e18a1e14441708c31186e096451b8a2b0c5a28c2618c6230a1e144c1288a418496091c3a7c09500c60342170cc350e9e0b8461b474f844a1d3c2c18c3085c330d42eb81f11d7e20d441788591876144428682510426290412a82e10cb21d2c3db8c4a9483144428683111872312c39186850f7123ee2c181dc907720ec2888a36907717041f78c35172230fc622820d148202e4606819310760c9c625483b861230dc61d828b0ad6312461e832d11f61d6c42988591d7e20ec7908255188e19648434c498642312a616c119037e30b2621c60d0a9529062e08b91188a29042e08c450a2214342898c0d1896071c16d87b5188318543dc4a41841a30dc61d850f0a1a1264289848718720c4405680b9135a290451e8a3b082203046068c41178a071c0c9844d01a201e40bb4c3f988617ac61a821304ae312461f8a24989308b43a78579188d30fe2898c3d175b0bbc4d5474f844a08b41158c31188e2f1474c8ed71e750fbe2e08b910a221434289820703fe30ec6228c3703f60fbc3a78309061a0c446068c3d18720c1c460c2cd038d1d3e1038c451886153c0ff8c370cce07ec287850d04aa20e441b88d11dbe23043a78bad188e1a6c2e685790bfa16ac1df8bb786e211325d6c23b046a2f146188b6b80a23a423a7cc450cce095441c88d10a9e30ec3a785a90e16312c3338255106e2154288850d0f621d2c173474f8a1e14442bb85790cae311a1f7c74f186208d411882330b1e311c61e8bc50b9a197c1868255189620d441b88ad10aa2dac31983ef18821a4417085110a1a1d2c3a687b10e3a31225b5c255106e2304288850d0a62492c77283bf0e961d3462485650e3a1ec43488c41078a30fc01f891906b11d3e5b5874f17892dae04c850f0a2608dc11d8c3d188e0c3432f858304aa20e476f81dd009203423a7c50f0a1a036406e8b6b18820e6c2298691189517062e0925f040608143a792690e9e2d942888a370a2626ac24b849901b22e241198237056e2eb45d0c2f1141d1d3e287851324ce2e2404f92608b831704289874f00da2e84081816724de26ac4a381290962054c3fd88b70246393c5164ba1a31e49da530c50f0a1a298420a8a568e9f463c5db8b9d0b82125c2888513090e2ea410b9275177a1d3c93d8ba5062249dc13a8ba124de1a944d58a37146a0b8451288571fd6210c51991a304c549ee8c78bbd03aa074c243827b171a3d645168a3508c6187c1ac8bae8e9f13a43a7927984f6066a3a7cba924ea2ef43a78499090e2e941889279023205da93ccbbf092e144424c851324ee09d493789ab146e251c51284b1064245d41588a0ea4ef13a40cd527596ca1264243827d050205dc5d28b8d24e7053c4a34bb7a31e13a41058bb7175249cc51a874d24e22ef2939c4e909ce1d84938c281033549a65d48bb716ca139c24c848704ea09dc1378b8d0ec22ef40bb9269174949be2868a2ea4db025493052698e9a49a276ac8211daa3b72934c14f12ad463e933918f24d1457e252915ea31f144451b850d145e083c0ea81d30a1e139c27284970a1a12648c782e905de0bc45128a2b141e0b2c20f82b1056a099c13481e503c6152c00d85e9012a02c431f845117bd463e287918f090206a459c88b3145611dc935c41f0a3d463e2878a2b083e49ac51a84fd0e6a463c28e526b8a1e28ac20f84e70ec21b6c3718a33145a12bc27c924709c246ca934c5131355499e28785131356)) (q (ReplayFast.packedGroup 6 0x2f0a2ffccbb0b8303545f54497814a342467384e909ce066c140876124b63432243c1f903f609e412b8005014a121c2e0821a890f09e412b82e90a660cb40fd84970a22143424c8487187a0ac415a826903ca39542a5856b0c22158c39687b08b8309e40e981d50a6614d61748497093230f4158826704d207a2299c2cb18790b867948c3e84f3001405282e104f1125617782ed13810b86274819b0a1a144c14ac119038d09e600284e9014a0662085c2f1139d007602688fa800b0b842e085ff04a2001400e80230396204c40a8ee71d7e20dc24a810b04362ee452082791769042e2e082e10bfe001400e80230396204c7738ebf102a20dc24a82070132143c273851301b2039408580d1047608cc11b804919f231b468581d9052a0a4c1868cc919be095413986590ec220ec69c410b8a2214342898be517b22f0c5ef810b04aa0c2418881c717d62f5416d86810f711256128821304221254299853514821d3c06c8be11d262f1a3a7c0e504861d3c32c867904aa341c1868cee8e9f144c287809501a201242ed85110a1a195c2bb81dd10b2318a29acc6d009a077429b81f08a67143c289874f0a6603645f245338a1e14442ed85950cae19e406c80e517bd12566488a4119123a4c62782411795007600285ff04a20b842e0801d0426084424a8c91170a14cc5f28f3918da00cc29a8d290aaa3cfc0e6453580ba02041cd80dd1a3d14ce287851324d912562878513148214cc6448b81092a49b45f0449594823ce463384951e3220d2299c555039a204c40a8ebf106e14cc5b78b790a6a3c9c5b345358a1a14d432c866b01f221661ef91dc8a6b0954186824316f514ce2aa81cd102a20dc2878513092a21649368555039a205441b85330a6a095242cc50f0a1a0f7c33c84508a6b19ac6428bdf1e72318a24ac5db0a1e144412085950cae196433c853304a9007600282e1003a081c5dc8a41176a15540e688131dce09e613c8235172909e62bf81dd00a208ec5c4401d800a17fc1708535102a20dc287850d003a095432c853510263b9c0858b851a5e199c3348d291a3e0e6c229410b8cb2143c28885e7046a195c11d85770b12042c3338be31d3231aa085cc671d322f8200ec01d06121444289810b0a6a0c4440988c1164e3b9c11b830704722f941468c44821733e411c8ce6803b0c242868513061a09e424a8b78800b17fc170850f0a2621645ce8005040e026400e810b04aa2984068823700b22dec1868b7894c30b842ff8859173a0014103801d02160954184850d0a2629845b48b37061a09e424ac49518392cde085825506122d3c59b4b6986122de41868b4f86222302085c65f02162e0a59bcc5d0462339a530ca611e5214d2460c5110a1a144c5938231060e31644608c0e964f14342898c1f16f612546674a618c460944288851303ae160c61f81db049a2f8c146865f060e0c2412a45358d4e072c0e68f01005a15542ad8b8c8a6714cc5ec80dd19dd14ce184850d0a260c4429980dd178612545ea45338a1a144c6118cd5092b05b40e3410b8a1e143432c865f0cc2042c229839b1a4d09e6186830f199900761038b9d003a042c12a80d901ca2f7c677830d046e341a085c6630cbe347200ec099040e2e7400e8371170e02e401181cb103a1f4c4098ee70a1e143428984510cb2095406c810b0ab617342fd874b04f22f64068823300922e4213cc3090a221434289830d062209e43da8691184a2e6466c427997d608dc688410b9a4e1a4469b401d8172143c286844c800b0b842ff885904a2170410980051026206c7738ebf10f2007408582790a1e144c53080d901ca2f7c04a80d10092018c47d8c628897175c0fb427980da143c24a850d090e0e7c1d183df0d0e1142085c5330062158413c8371170e042a13cc53506822c9c331844b07be09e2593c5350a1e14345308279083610c45a78617166d2986287850d07be113213cc50f0a2609e229ac50f0a1a144c1df844d04f2143c286842b082a109c593444b8a1e143428986590cc6112c13ccc8516fe175c79d81f717be0224930410b8a660dc41a083bf1e422dbc644839b190a10ac530401d800a00fc1f0856d0f8e0d541b8801d170e042a002c1cb000a0732085c56d007e0f841aa810b0bae1f1c40988191d7e1fcc0fb800304f2048c5b4401d86e22e1c08585d70046007479581ca8217322429a810a970f1554330857923d6073200ec3710046072c40c881d0fe622bc00e85550abf19842a6c5790b55007600e8c890a6b0e440728c84803b118400e80e5024630141c88c008a673c846404279807e0f843e3835508c20074085cb6f072e322200ec1f70016042a002c55f0aaa158429a85330a9a00740018005004600b45c781f7105a210c5c38bfd1a3609e41328cc2970f0f841aa8b690bca34b491c8b8696d32da41cb8c04973b20e441a8ea71d7e1a9c0e581cd0006008c016854d0a6615542af855b171a081c0fb8b8f99022fc464a83e108d646fa5c6cbc51a4d21662ff825105c2170410d8ba9171a19648e18b8f10723a9c0e5885903992e3e288850d0a2609545df830906221ed45d28b8f17330b6c0e34b8d9752125424b85110a1a12642898487171a073440d881510f220dc5df8b9906120c3418887b917562e9416783069733143c28682550cc62ec4229845107b6) (ReplayFast.packedGroup 6 0x3c3e0dd91e3023e487c17d813e9c9b0afc09591b0827f061472681b3012a04fa777c735095e13ec282851b184e356c45a833f0b6232247d2817f05be3bbc0844e91921e3d4c7484f03837e04647c04f018ada46fa778c05d01013b2e08c8ef0991335f42d8850309521afc2328ecb191139de21183371cee1462778c4bf191a3bc46398e7a91c31bac4704ee589761f5a771c40708160d9422a4ed984ae0cb276bc07520f13aae7558f589d970f043a84eab897640b2748c42b242d3a06102876109ea3986101819a9c8b04a4081814f2275389609186e3205938465c0876c9baf3f346bccf6323d935de2f586b50ec135c666790fe999b445466683529ac70bac5464495892a27826afc6b50d7e313c4b14d538e220c5a69cc4c1087a391269bcddd0a4a3892699c86710d2223c47987170cde1ba48e84d2f9bae149470e4d2d875603040d190ad07e534a635a86bf189e28b268fcfd30e3133be59c8f0719dd345e175812905823114729890512222ce44368d169a3b04a416082ef123e412449289290ff6351468dc53901b206a2420c2ef108213847554d178352036418b4d118f1a343639f875f0eba182c30d86d3241d342e09581551cc21fdc2708f071db134262818129120a241c4878b3910c235f43ff87510a72138467c80d30345341e35a86bf189e2a0a67cc4d12235247e37582ef062e20fc43184e1123d33ce2fb875299df0bbc440d07509c23fb22fac5f50bde2202675ce130a4a3842673c0e90fca337e59c8f07034e138483a4bf589722fd266cc4b705821c6224bc4b7092d33563c68f48855f0abc3a84a8f8dda1bac5474ccf8166333608f819c999306240568198998708a4112878699772ebc25f903b1ea132de246901e9967087c10e82b4996315042a285c4995712142498174994f122c8894ca583ce07aa0cac4f5032932860c483bb0145327627a819899330e941cf856706b1325602c8c9180660202646c119175e12fc7a8857106aa47dc0ce4bd597aa2f4c2504c8988ae13fc43f453d8d821ae41328ecd0a791c5638a84770e3530de21285a7186d3216325911c990318b43b88f8923b131f627f84a90b4e0cdc81c871a972312a45c846af85160a0c357826c98e704dc03c817298db39cc2458d5298d71bac1778d7098cf048c0cb4c638c963a0262fc4c1087a14a262ec503066e3ee262cc6b5189d314e2448528989f12e4625c1231eb1312627f91ac827f04fc07d801a988f169c4a54c45896e41f2620c4ad20dd30f6098905e986f129c6bc48d98f222362085c2ed021530be2b28ee2985b13e48184c298aaa07325a9c99316a5309e2529054984b12dc7ec46a9896e41aa22cc4590d512e262b88b8898471cd477e4981896e260260fc4c31fa1231e28888c6983b2ce47f64c198a12228260ac4a509f24132609c4b908dd303e0e09256981b18b4901876e980b1cd41778d6298031024203836d23fd100622d8f0e814313dc050840097fb06e46af4bfb85160a0c35786e697eb048c2374bf19eae0c2c1868dc897d70bf43c74be58f422f8e36d876297c3140c3a884dd07a62f7e052819c97b70b5c1954bd982323cca5e7c923179735f43a848938826224a5e3c4b91ea92e4635f8b90978b04640ce4bc389ea065a5dfc4f50ebd2ef612b913497731db45dac48103492ec62138890974b1c145d24baf897e48d25d5c4fb08220eac8da915e975318543b14ba5827212825cec2c12409221e20c8fd5110e19ca5ccc79121e52e5684386210bba1dfa5c8c5011fee11a25c7c42d2089242e21f890a971b167434c4b8988d60d5a3acc4c30f261be48aa8fd08ea71d4c2688758970b12bc8194b839aee06a25c0c4d109c23b1a3e3c03f0ada1f1a322c6450c7e152a5bfc5e90a952dee8f485a896f3235418b4b6f9f8a393a5b4c6a504c92d9e17789d2969f02cc3a74b3783f607e40f3854a964f214c75f8edc94c316540f54a4192e624c478b897c87e30eac39a83f082b7059c0ad47258d0a1c92460c39b0101079e0f3801a90b3017403e483b8b1e07aa3e1c05d00b209223a7c0ad003517fe0fc914e8b831d7462087608a6b20b42c181e180a23b7c0f045339e763cac0e845138b1e01740f544e58ba607da24bc1291fdd121e3e181d085c317342fe427989ce4752002c2790612001412b82e1092e121c7658c72890f121c00280a504f2095c170821103aa074c10b84e909ca0354299851301462f6c12585db0a69144e13c8257090e001405284e905c20844299832b01be074c2898b6f00b248b40cd453389d249e2289c00501be125c24380a504f2095c170821103a63c0c5bd8059185a01f224bc487000a029413c825705c208440e982170612143c288850d194a339c2998ccd06560cb406a80df01c62f645bc8cef00b21a2c916807d010211445fd814706e20e6c1c983bf0c3e009c6798ceb0f62154c3858341230e0b22243c279090e125c1908c1c892f340c243c00504f20b841848ecb19320c8460942e1890e07e413c8257000a0b8424b8513194d125e18e831f185d0b8624381f904f2095c002849705c230dc6538c471e250b8628985c105c1144e287851301aa2f6c06f80d100b22dea2e0c23706421702170c32b181a08dc11882391e262f0c60782e11851125e243827904ae00141028497046e17fc1908c1501aa)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c15585f71bf60c9418f81c306621e6c6aacd551faa0abc2548db7896e253a6aac6ed0dd6288a552c5410a921b9a155c2b903860aac3cd8e730916472418d878085572a9428582ab12b21c5c4838c89153e26548458b56954b12a425b899492b31bb455246a3945e3ed412b86a290b736dc0a78d548d47070c385874b032e061c0be83bf183a3da4184833306561e6c1748fd90bee3fbc13b85730dce1a8c6dd82f50a1638544a789590e6a216a70ac2bf141d36ee6dd8e191c2a03d476882649fdf1d2c3858bfb0506150c17a826c9fd7183c38288ed0036078c15a4a678d7e299a1acc571007e0d627b4ce4d1ed13ed628183bf145e070c25c9225102e3d64609879b081a1ad419a8571033a065c05290d302fa317c7ec85f707aa3ed44468735167225f4573812922713f6660e8a309fab1cd451b4fb58a060f547fc875085571cd457f42a985560aa42504fab8e0a1e1279fc19d041a37ea5e7cbcf20913c5e2b5856d08e539362a185490c41357e12b832a983b0c240cf86590136070c3d790c9244a318c15c8d5f0dda30744c0894f18ba252a60ec1c30f5e065c0be825d06620ba460e89051a52394a6afc309033e196404d81c30f5e43242969225033a318c16580a5130210348d28e4d1abe258c4ae912f12c13936184819f0cb2026c3d781c32192318c04282cb1c4a355a631c25b0665026e518809b0a2e27644988c63095e040c726810302463c5c4de89a902461e9425784fb02060b2c28d88b3116a3c1c2d88fb505d241d4399875d13ae1ad48db4f179f563cfc3d2842b1e2e30b279fcf3f13953eae50089c91f52280a79fcf1b1419318e08181231f56275a28bc09b18c63cfc0818517128d3eae2158b849ddf1e6477745178262145c15f8f6324093cfe4ba8c63057e12dc04d8f3f02063eac7e88af89f570afc09886ed1f561ad48a48af69e7f3cfc4ba4fd185e2342a79fc6ed02060afc86c812315d1318e04d8a31145e3cfc4ad8a310136318c51742af855e1c5a47ac73311e9318e79f8c63059645dc4bd4c639e7e048c78d8c6312f93cfe7e88a0f095e040c28b88b70ff63f3415c88b31e0e3f543758e1105d2096c79f832c9fab3c6c28b84af020622dc3fd8fcd0572096c17a832d0f4a2c127e9c12315053f4628b88b50b6212bc27d81031f4a048c5164f818bd6085a7b4c56b0dcd39264058e489e930afc376888f1092394c14c86b504be0a1a777c6471ddd3ade1b6840a8137026c5174e91819a006a04dc09b14623a4475b8931242a26ba79cc8b509ba21841e74eb7928e3adc27d84af22ea48545664f2b8d32192c2264eb78a2e22dc4478e530d6a452475b86bf1fa13ade3cc8517116e223c72986b5057e04c425787fb02b23f344598b39201e28b41748f59091645aa748c09b14623adc74889309ddf231c8f784f1077216ec83b4e9182560afc25784fb1dde3a446128e530b3a1ad475c89bd0f4a1d743b184f50bd6066c05287c70a3622d445b88610ff61aa4902806d0742103421f83d507a6118c1d589f89ddf12bc27d91430d6a1afc75c89b48fdf115c8db8465114e03d419f80570b0e04243f788049d6f251c25784fb0a2e45d445b888f1ca61ad475c86b5145a1afc51a9149146d389603a8a7c98c73bbc4b9485b9912248c82445a1887e318a0a4c0bd1005026e4d58a310136052450789470a2e22dc44784af077e0b2c81686b51d6e1bac38988b31e0e389427d8895167222d4094842b0dd635f45138a3521fa168439a88250ea21dac16f85f10c6622c442d4eb785ea096c28b842b117e1fac4598b39077e0b2c1968799025240b436a86e50c1e021452980750c8a44ec07c80bb0d1617fc0598e7183a6086a475c6070a950d8e2458eb68293026c75c85e1066a052478d8a37128e1bac25786b509f6146c45b888f0e2604a427d851b11662ce41b88363014a066c0be84f3034602ec06090731455183e0c3813c8293026c75c86b520e20dc425784fb0a3622d445b8d7d111e0524375871315161cd43a8854f1e550d8e27d851b11663c1c09488b510c22ce4282842b1c8e39c426f84dd09ae0eb40d1876b114e02fc2bc836311d618ca0a4c4fb095e146c45b888f0d6a2a340a482b90e2e1ba43cc837585fa45aa0a4c2fd0f323eca04dcf4913ae3ce47a4860f126213ec257851b116e223c45986eb08ae14144e8910b013605240a783748c1f183c78d89ef1ed2250a307c4af09f627144e68e770d7e183a7a4ca2d1f023ce425784fb141e0b2c7a48fd312f625b43d28f171ced3f4e27d84af0a3622cc78386eb1c220ba47da8fd19ed22b2a7a4cc411e913e0679c8fd105963e027e8cf391f023c6c8bb8fd112fa3da459a4fd198822b327c0cf81190a310453e4f81952225a47b4c07501353ce679c8a0e9eaf096c1954f5185ea0caa79ccf39145917fe12685ff04953ce678d8f389e9313ec257851b0d7e309c19e8f2a9e73096c1658f39226a3cfe3d28a349e7313ec257851b06e21afc613833d146e3cae45b888f116a35f44598f070dd61cd441287130ed60b7c2bc916c9e370be43cc917c9ddf1afc7774f198f32472278bc6b51751321617e8c848c1f1e644e591490e7e3ff4369860f0ebd32163c78a20884710fc642409b895e13ec2118519116e1fec7f18e77066e3da41c1871108fe026a552c6eb1549) (ReplayFast.packedGroup 6 0x419a694c4b91eb1345e2608365087a0e7a66ac7a323a92ea64308d7d2185227621680c1113929ce1ae90b08c0712e48fb83d480230044512860314e613045d4878d0e7e149c3ae875f081a1ad42b585eb0e7e1e3416084b704a634cc18b82e91fae33525d4c2c10252094c48f8a3694e7180c539878d0e7e1d7435a82c10252207c68b909d14f929ce30182c10252427c5398253123d29ce5668a7315e1180e3018fc91461180e84f8ba90f1a1cfc3ae875f0d6a1b8468b8d290c063e4c7ef4ba98252370c177819511021ad43fb853900ea2b1c3d18ba89b8704a41df8aff159a2bc43d1842700ea0cdc6e185391c721fdc2208b39112a43f45734d29a13a2a1a44ec62d23b2227444d8811124e068c270908c9a0f10f41b284c122e234e2539c42d066e4822008c01114691dde19b8aee855f094c5394011944a004481987771a0e34a416082af1461341e3bb82c10252341c21e90450d7e2bac32a8253223a13c481c8a830dda0bac829c849209b219c18b5045887a345c32a911d09e2283c81cc70506021e1a683c7770252341c5138503058201d429c87f90ffa16c447990390d7e2bac2fb82530b4e19ca81cc4b7103e3e6c5754d07885a109c56347778a0604a469687970a421ddc68386bf15862b74743c07501820d7486585389a0f1ddc68b8d0714fa3426382830122d5341e09484b700ea14e43fb87f9167222542d890fd1f362b723bbc427082a2b020cac2c1096e1bac1778d0680230b0422d8c4f17ea12e409186b50dca1b5419a90330022465c0ca8777055f17dc21682af14551dde62786b517ea048c37286d50022465c6968d17150e3d1418087050f0e13d47ad836703363a1c31dc0ad11d9065668b82c10a0604a43bb85f7085a342438a859d1a7201b429c90c10ff1004635a8d17058204a41df903b21a6003c00880390c7640e47a28194a07329f440f8a86832b0b040948195103e289a0cac705158e01d4213830101f21e143c38525032918ee0cf87970a42034431d8a811c4a03046a4463b8c761e5c81650339a3a28da818c79722d51dde6968777150d2226325869a892f056424b88890ff914863cb86470882469429085268eef1c142868ffb06ca10f40a188ed0a4e39ec1dd84f70eee100a696c7971f152f2e19a83cc855f140c09484b701822f2c23e82af0e2e13848298904979703041d585031a5a0fcc2708bcb112d207e25b80750b4e056440f8714a05b1c141808784a0531cd455e405380a605fc0c087c98f921fcc084501f8dda0af438b500f84a620fa7fbc5a321ad2126160888f0ff621246128e53173a14e414c829d0d4a03d47fb4ff98ec21acc72a4ff784ca3aec7494fb582463ed25fdc28b0ad62fea3aac6bf0ea93d7e43284e11ebd2ba6081812315d22bda7f7c4f303353f6637086d31e893ed63728f5895d3359c5744faf8f023ebc3c3488196723c1c4404f518e7e1e2c8ea4eab831213da747c6b51d712ad655a82ef15f1393627a819a8137026c0df8a2f098a046416b8f0302ea3cc49248033026e39ea720c4eb081538fe2fb8be09c770b8c0f54903831213bc481810e9c4331cc6b84df18b8e37c270cc40b0d02101270ac1390569355e2648c7302ea04cc00d409b813628bc6ab8a350cb2070c7be84c10f4e1c2c2e38df70b4e289a6fac04521d5355e4a381c31bea3df43d384c1010a355c6fcc075144d37be6f78a529beb29cc0e187af219202145288def80ea355a6ecc79b038647226e1d23106a136ee0e187a7066536de0be8fec9b0b0db400d4d0ba2960bc414c4d078e2e241459c8f0721423fb2142d22f050915062a085430e9130762398eb91e2e447a54fc4731d72067478b90d294db048c75c4a6782463aaa4cac53f0e112286066806a87ab12e47ac903b18250d561c9890906a90f461e884cf07a9179657c82f115090be63718eaa8137026c694899514ce026a155c3912051026e1558995145e0be40e191cd0a06040c04d85f70bca0ae4536850b0dd61cd44508db7055d29b62f28103057229b46b3897c8bcb026c17c8103153e1e6c2f24a9f838637f22f2c1c30bee140c6af82e9179e2a7c53642f98386026c2fb86590e960efc38585e51ed24014140827f183a1e6c6c2832f1c4238fc62382f90b4e0afc5094c1d8bee040c6f78dc31bea169c4ac8a9f9faa2e42526c4a91f49265609182aa92b300c42b0834310f2206c0e7409b8e961c2c0918c1d1d1e2a7c0918309033e026c4ca8c1d0572070c08183bf0e160b2c4ac879b1b0a171c6668e411c7602146c1837d149930760918a9f05722654184819f0136070c08187af219209741988dfd05960bf417486bf130225cc5368d0b15052a7e184819f0136070c60e8a30932b341c518495992b243644ca8b5722f62a7a6aac2571ea1341e13f8309033e026c631c1c3183b1ebc631485b8d5a1d22351c0c107e50aae3a583bf183a3ed451781c305563f642fb819d032e061c42d82cb1b761a8c0e1819710b60b2c28185f702fa35541658dd902f6341a6ecc6bf14d9355615c8d549b7739341079236929f016403e485b838606742fb828b007a083c143819709de08241958df90d7e253c2868dd910b6021403e805f1c2a13041544bcf8e6a2f3a351c79b1bf50aae51781c31f6a3074281874b077e1c2c35a8f69032e05f427a86a30572)) (q (ReplayFast.packedGroup 6 0x309c5478c7d0e2e1c5419a8a7f08fa1674620842b215e29f471f8a810992242c54345c9999e2a3c765448784e628dc08c811d06121c2c5e1834d8e0a0c047d7427384e604741a68975023a0b0404d8ad315d22a3a1a6c34d12b612bc7ef88b31672014c728897302fa319a1a6c4af1fbe22dc50781290b9109ce1398487069a28dc16084b71fbe22dc3fd85391f990d36160811d15f22ba41a6448784e604744ba84af09fa3f7c45a897d090e16c4526853982060d32243c97302460d365e18de484e70474184870b0f7614e4139834d17c2014c4ad42738e160c2408e87bb051a304c23086bf1bfa314c1608d671bb6041c139827d200a374c6e28df7090e3b4a629cc130a0212a429c811d12ea3f7c45a85b1149a040c5474c138a72047460982c1025212dc5188a2f1fbe22dc3fd9205020628b48fd8981144d304e29c8be192e6048c547c0b90339260621789209223040c8d345398e160c2408e87bb0a72118435f8dfd1ed237ec51485f7146114e65148a2d0e160c2408e87bb146217dc6fd809b024612bc7ef8429153e22d435a88611afa2f821a6c2c105ba376a08ec539028e04740298fa1141d04761a68539098a14a421c840d11e23e8408e8ac315ba342c541411d869a14e42628529023a453c609434d8a2a244429c811d182632341a68eca9223026c568431590da0c52482c253062921be223852880a71afc28084a908ae142c37682bd05d604c480f8fb921b224140178b39114e394402981a88fdb1fb408444878aaa121a38dc2cd1a9514e629c8d1d0a72417c49185b10a2a1c6c2808a4d0206067404d80b912dd1c6e29c876506121c2c38d90eb12e51c6e28a809b12dd14e65478539233a1e5c51b4539951e23c4184870b0a721ecc38d80851bdd1c6e38589a1130a169c437453991e245544c089470a721c6c16086bf0252207c3ecc8f1144d1c6e478870b1586169c2198c908a730b0409488f1158e2bac03a85010d7e14e43fb87f90fb22ce444a85b11222119438d837306ee42c46298ae09be302ec0d34c91992237c421c8adc98a719546294feb86023faa8aac81717ea048c8a7c3dd0339452e2fb86bf1bf63da46fe4a8f951e28a28a1c253062d203e40781a4a21b103c886512f9e8a40e2677c4af05de1bac0948cef170242a645990a91cb9447e2578fdea23714045265113868e2eba875c817244a111c3d94c538872314c7cc50d7898a14a2864c4312479430637681310532212c7a98d452181430e80f8905121e2ce47a990c19ca242a6269851aa11702e40cc500f8c2e02e41f34fdf89fa146a7e1c8b110393a1e27e8e35895e46aa6f2c6492071342e06084b30dda0bac0989207035132460948e8699033f0c4884c7d88f242a21fec3fd094131ae32a9038951f145404d4a798252068a50ec5030eae13741e648a38c961a623e4c4251145172637682eb109114f625782bd2331026e7ef8a2f098a070429483bf0232026c5d78f59191a465c1c98c7302e239ec85f409b945a026c29e8a2f1fbe3e840e08c7d143a051c60784c50a521f241df84610e1633342e48abd0fde067c1838ab7155a0cdc2d38e348f932a3c2208aad0f922ac250ec09b0a7a31f45178fdf1f422a3c0e090c918be2af455b87ef19022ac23f7c2f114f514f650e8a2f1fbe070408c84c50a7a0ae40b88175026e32440ce453d94f2287463e8a2f1fbe3e8404d819f03820c1c08c8461098a14a460783bf0a7a065c666817d0fde04c4177900f14611fbe1778de3066e29f229ec1470f461a44340868b18d604c417786eb0fde36d46f28de91bce342c2bc85cd01ea14f2635c4a9028e31ac5104a7998fa28bc7ef8fa121ae31f45178fdf1f4207046b18119181e29e40cb817d218129e63d18a8d028e1fbc35f8a78943b3f7c51781c11f4204648648c5f032e05f486186eb05de422c15e8a1719022872845c2ef1462422c17786eb19022a02861cfdf145e3e8463e90c321af0af451150c398fa28bc7ef8fa10382358c08c819702fa4324860caff151a422e098900e914713fc19b85a7114531f663e809b144931f67ef8a2f18fa3e84710c2bd141d31f65178fdf181e1e5c3c681c1211631f435f811915162bf4175813104a620fc0be819698fb422c5178fdf181e1e5c26281c1028e1fbc08c8a8718fa388453e508b945e3e847ef47ef85d60af437684a909fe473c3f74dad895213fc23247ef82621bb428584a909fe1c5c48289071672211c2d887ef03512f4e6698c9f01ba2f4a6cbcd971ac2034c6d6507d859a41be8378e7ca02b1c1c80a4dc381820eac6e147ef853a0a6406087eea0df01ec03c906b8e9e3ad269dc7bb1a75419e25f8cbb121205da819c56d06a1228e25988a2a06304e416681769fbf026c8198a2e912f1b84369854a8f9313fc2548457082a0eac285835d066e34cc44b889910c216c424183cf235a04b409780a9014e1f22788c4c1087a149a640c42d018232026e1c1a9215a370a673c705060240c2451c465114616c474589071e213226129831898d71afc281850b0dd60bbc39a8fdf18d6417c49189250b6232244478a4d08ca05fc0c08717005e04241e583c506221fb467387bd817e1ef282fc2ef209141560698382a08b096410d50338022251a7efc2ef179d3f5e35f8bce9f9303040744dc3882a0fca699c4270756) (ReplayFast.packedGroup 6 0x217c0d185eb018202fc069867302b2167c2d1870f0682229c43988049303095c25784351c8626043718c8505ea0b2c45a85b1065a1d6c51684f908ca0cd46f7c85f247526064c0843510ba32160818c2d1459217e279819107d107a617986b503d210d472188b71fc61fec42f812308da299e76b8a7d23462b3242fc2f303d210d451a8a6709e213d442f8a6d9506468c5784a678d6a1f3a4c0c12310b9239e3b184f507c2066a42ed18d0f9d07a617a885d09e228d43a1874106c20b2c35a861f0172095c7468217232e07e40f4485f8c3e48ec08181932256305242ec6b510ab1f3c51a48038206064c8b484668f9f187c3b0462ba36218aa3c7c4fd095e115c7d28c27114e00bc2a9857d06e616ac1a0875390e6233a31cc7cf115118ae20f90de8c1f215441043f3818243821d8c8ed05690d86089860e85e70d841f683f30eca06fc28a83b105e618ac5f5897a8c5712bc21a851f117223cc45b888f116a35f44b784fb061214542fb862b1bde1d4405380a909c21ce439b875321ee19cc5c7859f0b46231447386388ea71204097812d1fee1c4a315c4af0d6a1afc4b9812314ce3ae415c898112d90bce28a81bf07e60ec41b08e4305e622dc447862b1ca632147d48a348c5714540df83f307620d8417986b5229228d21d8c309033e0ec2179c4af1fbe22dc44788b51afa13f41f6876506120bcc3158e53145217dc3a8875320f62e02315c435095e3f7c45b87fb111e22d443084fd0d7e1adc35e862b242a3094354859f00e2034c51485f7230118ae35f86b5141e0b2c5338a2c85e704a42578fdf116a35f44598b3909fa1d9428581a90346136c0c0817f05e622dc3fd888f116612bc90a86ed184a1aa4453859f00de01c440142f386120bcc42e8855145213842fb915886c30fcc0df83608c4f0b2c5334361861214540cf83610763145c56a436185fa1e3c51a84af086a147c45a8d7d10c222cc44a8b390eca0c2427e862b12de25c42fb8b5107560ec485790df09c206040bf83d306c20d7c313875101521adc35e902a8c5713f425784350a3e22dc3fd8fe3111e22d46be862b10be3dc455f8ac10bee42145a8462b895e10d428f88b70ff613f444788b51afa22cc44a8b390eca0c2493281290346138431587510bee2b3c85890df08fa3e7a315c129034605fc0c081a90d6a1afc35b86bd14da42c486f836106be189c3154a6d94da2b727b8c0751ee146c623f83f6a35b39140a943f3837e0fcc4a351a7837e251a1f9cbeb146a28c40df8beb07e6195478283b305fa469c05d840b09360dac3c387850652465c7ad51a7895e10d428f88b70252223c4598b390eca0c240d181a909c246b472991a6a35b12bc21a851f116e1fec7f1885f8d7e289c8c78a2c87e71d9418483f3146a12bc21a851f116e1fec184876511662ce444a88b51afa223c27e885f1455469e6ad907b85e641ec42e485f8252030485890df034606a423e836106be189c270818102fe3e7c35b86bd0c572314815885f00e21aa417943f3895e10d428f88b7111e22d46be88b3112a2ce44bd897109fa03041d881a321fa42bc86f84e112da11f47cf86b50d7e11b44b943b1818213f425784350a3e22dc44788b51afa22cc44a847f090204c41f983f709be13741d8862b248e3e7c17986b70d7a231442f51978172187410d857507d1463e0918ed69ba7374c0cd4f9f9f3e1c4a8c6c4f524753c161d9843722392e261d9861f01721d7c3b183e7086e2e22733c613076610ec73386431e0a48c47f350e5901a2ce444d88b324360fca5c4c4f509e22e240cd4b51883e13ec28c88b3167222541d580c121c92cd6206841f08622d4459a83b3230f0d1c8fd819307c9408e0d190df09a6225445990228c8f457424d8646a2fb203459c889b11664872323c647239545761d9843b22b9231e1d988c69fdf3fbc1f2517b8dc6048c7c1876309ea30728bbc73f20713e767ce84689eef124c09b8f76a2e30dac250516d859a04640b8466d8b3a19b28aac73f0f163c128a7c7ef1579448e35a901ea22b008c884c55b039d40168028ddaa1d701b41c24b8987d2010c5c44ae995d20c4a80dc42f0a3d40166e883111bc140068e08fcd09a635e2458c8b1104d3ee6891886a9f5f1acc30cc6190ec12ba62578ae89ed304c417581a895d3218c4358f071ea62ba26b1c2ef1ac525fe04d897e9d8f074c1084dcb86160c3c6e54ebb822a3ae271fcbf11bb9103e1ae840f0705388603181ea8ad715b42b58f549bfb04649244dd79bae243a6fbc925111e1c4a6f7c4fd095e067c28b85f7085214645d488b49adb41246b6911a9baf3d4c88f4dd389e6406c73d4d4b89e6066268ec4fd1d8d342e53f8ff315a1324627e8dd698bb016400d4c53895246323e4c6bf0f9131062819000982712cc62e4be1825204c44b3477795961ddc56c4ae9a37a41d2526d10907c9242e1ee91148e2b0bac098883e8b930bac545448788620e0a029c053146909ce072851e823b13d41a64053823a014c82f89291ea6447c517405384e60464029811d01362a3c569405384e6121c0294265895e3f7c45b888f1166211c59c86ed057a0bac09890c12186394414e871903521adc0bf80510afe099475d81dc80a7046471085c9028e1c540298a2c8e2b12bc7ef88b7111e22d46be88611166225459c8a830d7e))) (q (q (ReplayFast.packedGroup 6 0x12fc09c84af05de2cd423684af0dd622cc45b8b391e0e223c7f190750e2e138415c81a502ee11fc0368486966b12bc37582ef1efe444c5654b099a8a37c2412c431086a2c22403c3e907d60ecc229438989fa2092144c389051205242578515033e2a6c13282bd05d614f486186b5100e071c5528f8d1c9e29a2403c2bd095e04c417588d5062e14f413286ed154a146c28f84d30cd6201c7284aa58dda04c445988b71672211c44781a9053a1c6417280510afe30c442b4a9b82922892536c4350a3d299e35a885c934f05244c0c515033e071a304c12917390e260cf85150292071c08c83891f9e0a240a484af0e16145430f885d017248ec27984f507ce1d7c20687b90a3e22d42d88608913b0d0408488778fe621da3c7c4f908c9182654184f90e7e1ad436986e108ca3d1419a885f0c121d6c83b438982920a240cf8515038e04640a383bf095e1c2c3dd8a7b150e10d428f88b3116e2ce44478253017248ec0be84f5030e0e243c787810efe188c11c822d1f0248321c4c19f1ac60c1c0d381a51b4636fc05e812d004e04241c480aa8f1f1ba437f826d113a3e3414382b90f1e1c5a44ec4af0a3e22dc44781190e161ad444e87170dce0ae47d6489d895e147c45b8baf23f60cd488c8a7c8f1f2a2c35f8a82851305242578515033e0a24309878f113a430c35a876109ea071c488c119247522763c78289029214540cf81c71f9e04648aa8a8d22aa358c30984af10ba02e491d86b509e622748cf83e6913b22cc44e80bf19bd239620f8fc8913b1bac32c88b3116a22dc59c8f0719be16c444790750ee202ec06080bd0e261384268873d0c4615e431981a511ca04b442d8a9b08ca11a401787c08f1f1e3c14481492346455455e478f829229ea144c19f0a2a05240e382890dda2a2c37686eb09021ba408c84af1fbe22cc59c8a8d0c2e02e491d817d09e613d40d283e71e820ba487d4289833e14540a481c7023212bc3c78abb15160af417590c321821ad412f8f8d0512185c05c923b03aa074c279885f07ce11141ab43d988b60f645d7478f833e14540a481c70f1e21ce1328a0e8f1f12bc7ef88b71fc6223c45988951672046432c83bf0a1629ec09891a30f1e2af45598baf1f1a47ec19a86b5155a1c5c21882b921fa2ac48ae835b208243c2323c31101d9145e036817688db10c428f4149a34e06fc0a4846d0a2a0c240cf86590a2e28a2236c1490c8e45e4236864702921e94309876310e61ad48d186eb1506399c27c8e4f150222cc45f841f01822ce43f58c2d1c8a38d2439c6e30ec5191e23681bf029204a48d186eb0a2a0c240cf86590a2e12bc285864715163f7c3c788b3117e2a0c59c88950fd6048c8fd8a7d1c4a10c487e913b22022a02323c1290dd61454184819f0cb2145c2858a350f1e28b43758735095e3f7c4598f070ed6188c09488b7111e22d46be889516723dfc17484fd0c8d216e1d991728c8f048c8fd83610596096c32386b50ea21c4c2f5859d0d36103421d8a2721fa28aa323cf5908e6122c246834f056a078c89f446d837e11b44be8beb08da14540df8309033e052432c85170c8e25ba3c7c4af1fbe22dc44788b50b6222cc35f878e8c8f11b40df897d10b606fc0a487990c8e12bc439812323f625ec7ef88b3167222544b8895b12da107c09890fc90e7216c0df8149033e145418486590a2e12bc2858a351fbe22cc45a88b70b62223c4b986bf12b604c4376878f8f1e1c4a211c3b3084511b62368a368f07393c28f8b3516b511b65f5885b0a2a06fc184819f0292196428b8799025212bc17e825b22d60cb437482b908da2b6464887831a1511b6257870d146a3f7c45b888f0e2e1ad435f8a2d08da289a42dcf1b029305245184805876610dc8c3470d886201d47ae46278182438a2fad1fb08da040c8eb42f3895e169c80d842f116e24444904245a346269a0a4c1bf128e0bcc0a4824485f30cd4620414982921c2c28a82f30e961ec4439414985e60524122ca0f03d3468c51b414983d20b2c1798a35086a091464282f9145a115c27c8c2d020e041451b84af1c8622dc7f18435111e3dc409488bf0fd622cc59c850b0dd6229c8d58713145239142cf889d017e0522122c25703d21ad417982f5059604a42fa8287051609a47408a371452227451583611d1a0754122824b818e3a42122c2450496079477c45f58252390c45b87fb11662ce435a8627145a1ae427c8457117223cc45a88611e0e10d4257850b02063f340a987110e1a01d403788a7146e28a444e885b0ce219cc31485f51009216e06c80df0346137c27083d30cbe42320f4c2f3037e1c2c28a81e90e961ec442d898112b621ce1658bbc90b712bc0f48fdf116e1fec7f1888f05e6216c21a88731ca6283a439c6bf14da048c8fd8a6690b712bc0f48fdf116e3f8c44788b51afa22cc783870b0a2a0bcc3a587b109fa0b2c21a82f5065a094476b8005227a3dc4642885b145a47ec529485b895e3f7c45b8fe3086a223c7b888b911e622fc3f587fb116a16c445984fd0e961c2c22b84611f4a309c083887301da053c7118ce31c3e367455283d70322216c27b4c858246321276bc4af1fbe22dc3fd8fe30d7e28b409191fb1dae289a4c0d1a312f907a68d381e91c8622dc4478e53141e07a44c08a3490e70cd459c8129077e142c052819b02fa) (ReplayFast.packedGroup 6 0x2ce445b863c8c9b0cd43c7463f9ea6351431ed1ed09a63fb231cc4b102520bc437a91751702134c72e46058dea39722eec4bd1eb116ee2588c9080e701cc08381528b4b04a445f87eb116e1fec4598b39235a0562200c895167203040d481a708fe40d21ecc12903510cee2588fde86731eac8b04149970204a425786eb110242a2097c49d056904b639f90391fb219447fc400d812e04b454d8149001a14540cf81c7023204bc19c8361027241f219ccfcf0e9612bc19c84fb0a360f64507412f895e28a427d851b0e960f6419d84af09f6146c45f886d116a16c443088b316721cfc2158381144e0cdc2d284df025e069a1c0cfcf14590cee25784fb0a3622cc44a8a0f05d21cfc38287870c46289c32a910d14550ce63028ad0825b2a6c04b800d08020d844d3811902720b348378fcf145204b451b412f9e6e0e02096c4af09f6146c45b8fe3111e22d42d8886111663c1c59c874b0dd60bbc66f90750ee2138426e873b0e7a069423f812f025a0ce421582ef1e0e41d439984dd0b4a0cdc513433989f612bc561842b017a16ec19d83390f9a40ac48085790d8e1c4a2ddc38301a60f3a1c0ce4f116e3f8c45a85b1086212bc3c78383070203646a945a59b5a35dc1e644019536025c3a5800d029212bc6b189811f9e100427d851b11660f6478385bb0292003454d8981012e18e4264874b1f9e100425784fb0a360f6421588b3167204640cf83071ac61c2c28a85a50f721d7c3ae8e371a1e17ac369845106ca17740cd817d09e606940d3812701763fec20585918b221c222eec0a50bb916966b184af0e963f3c20084fb0a360f644598a83167204642d2819b02fa13cc0d39247017641cc54045a5814a169231ccd63095e1d2c7e7840109f6146c1ec88b31e0e2a0c0cf83070e1614542158a7d066e39dc35a86390b771ccc2dd46398eba1d843dc90330d1638ca200c4010c0b393c1ec8a7e8bbb12bc27d851b116a21844598f07085633e42ddd07514451696511842b095e13ec28d88b7111e22d443088b31e0e2ce437590750ee2337c27084dd0e761cf467c80bf017a069472385eb0ab204b419f876120561ad42bc871287b312bc1ec4401952a468c59f42958b76100204bc097029214540cf8294882f123415b44018b6a152a04bc19f0a2a05240e3800d012e28d451284010e1614543dd8a2910e60b3438283010f0a1954228842b1d2910062008a3485f31ad417c4097833e14540a481c7001a2a6c04b8417059a379427a819b016602b47f54417895e21cc56c8a8b08560af4175853d154a147a04bc4af0e1614543da809708022b645828aef09f610ac37582ef2366393c27084dd116622d445b8b511e6e337c4308fe315ca02ec3258fbb15b210ac3bb8acb20aa391a200c4af1fbe22cc783905f146d0f6615e82eb154a14f204bc0051f1a12fc5d786e507b204e4166817720ce0d541c580792472100438384bf059a04e40bb890906c23e34372845b123218fc75a801b0d2e177404b43d9895e3e3435a90c315162a346b1906885130edc051411d817218741f383e90692114a006c11d051200340a48515033e071c39f830120721934414865104d2152c3708fae823b1c2c144800d134e04640a48515023a48ea1a7c61707cd003651b83d9069e269c54d86050232299c17786eb077e12bc006851b1c9e147c26984d10eda24a46a281a7017610d406084310c722caa006c2ef0dd612bc45988b5116e2ce47838cdf0b62223c83a87710e26138439d873d0af20694097812d082e169c2d28aeb119623243c780bd005e0032302ca9b07b20d3c4d3811914ce0bbc37584af0c0a146c727851f09a613443b689291a8a069c21880bb018218e482b8b248c7339b452f460585de1bac0a383bf095e22cc45a88b716723c1c66f85b1111e41d43b880bb0e26138439d873d0c46216c2bc81a5025a105c2d2851711921e3c01786390211145e0608adc882f051c51688c90f1e00bc2a9889c87b30d3c4d38a9b0512105c1ec8a36890f02e440343d985de12bc3758f7f0a2e22cc59c8f0720ea13840d2847f0ee2188c66f80bb116e3f8c08c82cd0c0a121c1ec8afd0766102c21790eb21e1181624385a715f9145e727851f086a2d52243c2ef19be02ec1ec8e6d1595105e1a78a9b082e28da236d16f0505105e25786eb05de3dfc243846d05de1bac20b4487895e1bac1778f7f090e146c727851f09a61344596841f0eda2d3449483b3161241ca243c2ef095e1bac7bf841791663c1c66f87710176188c42d83d981822b921a7c289134e2a6c1a78fcf175e0cd47c686b52226046c25f84af07b2105c2438fdf20362d82243c4bf0236444c7c686b5175e0cd41ec88b715fe10bc88c4417897e046c8898f8d0d6a2ebc19a8acd07b312bc37582ef1efe0f6428f8431086a2cc21ecc4af0dd60bbc7bf8139116622dc59c8f07111e3f8c83a871709c20ae40d2817708fe01b42438a50869f269c7e789a715360a242578b35069e3f7c3c1434f9536269c7c68baf05122cd42b8834f07b22b9c1d9843b0c860f9c302891887b3046c257819b02fa3024923434f916e3f8c54d89a722263e345d78289166a2b341a784af032202bc1ee841715ce143c1ec83610daa1d246c2863c882f2ebc19a811b097e04e420b835d07060b3428b4b35975e0cd47c686b50236)) (q (ReplayFast.packedGroup 6 0x12bc28f4911912a3c1c1fa48e58d7e065246ac4b705821c5a412c79b2449200e2618526836706140d947738e7e1e343ae429d8dea0a723a4c2590c8a1a62351c50709f6445a1fac3f707ea11f485143f98ac617120d5c3f90eda249449484831a8a136c0d543f989c2136459481aa835322dc375812b05da21220d3c1a9034e11fc24084df09c20fe47c487728c27070c739447b803e153c1e5846d86fa0d02211c825160e10cc58943f389861e4c739437584a63f148cd42e388da0a1a0aec6bf1ab50476177847a80e701cc0df8a2480d301a41ba861312022364034841f06ea184c4808ae70e92244457240eb9eb644ba034ca2b12422404351837505d23f04034915f0a3a432427e8acb22262bba034c9010d460ba47e0811d05d61be42888375099622cc45f83f3134e1fac31187910f0e13b427884f501d62a2c0348afc81d724041ba86a3023a1be445989a7117e1fac17483f30c461e1c45a847105c6129427a84f109da1e442d888951672030428884cb0a2a13f40ae80eb02720b5480a8aa51eb61b7439640eb85d62a1c129811905b62a94075806d20c105763c882e90996114c401842302720574737442385d603042658a7d150e169412982db024e34fa171c4f509e213b43c882eb05d21be428884cb15062bac034c13905aa0ad41298e6f05c601a44728f5b06de02942de834920c60fa20aec6f90a22132c16a82b502ee0174171836e823b0dd40df8901023a457c55988d522262aec2118aac823b0dd40df89010d461be42658515116622d459c889508020fcc4d385b105d2188c3c887890f0e2aec27684f109ea13f453d911315661294552815d1cde0d9c08e415d82c605840ae9060954b16f42db8f5a94f71be42658aad0b4a049c0988e6f14f60b5415a81e503c60dba351c6a31455244626585b288f73c1c59c847a8e930dd40df8ab10e9205f44884a9b95620bbc5734a73957a18b455b46a394e6457c1ba81bf12021a8c2388af105de2aca539c375037e29ca1f9c89516720fca539c8b314e6100254ace7b1e9529ce6048a2488eb20348be889b08ea0fda52fc4fd0a39269e0608b39112a100417487850c4643824c0c2ef12db107c490c40111661a8a48cc14700e701cc28a819f038e24043ca86f922ae0dd2436c78d18d912566b184948f1f12943c7484d894e3122402c4c918e5135633d8c2e809f135402747c1857e3fa23dec4b312411d2627e8c048b2f0afc2cb46d98836481a320c7910c81169620d90fc86eb0dd403989010df2067c28a81c70f2a145417e87850f021944278811d823a3d6a1bac19f0a2a071c03989010df21e541ba442389fa230a1d0d0db0f090b4e726875c80e70e844808073146e251c36c819f0a2a071c31c8423081a10d43098a8715d60ecc7368f0505a61bf4727862311661e0c17480c704820ad447680b52039108e31c84b10252067c28a81c70a3e22cc59c8f07084639b478280bb0c46068c270876b0dd222cc59c81291cda02ec0d482e9086e0d9478284b1098e1694036839f0696283c16980c704820ec236cc805068e4914309842312ee25c44bd80c109fa43743a44613886a107c57044238962147c4598b39112a28c43138a2a80e728dc4a383a10c26297c4598901033e14540e3812908461b6403987a1171101ce006819f0a2a071c1d0861314be29cc4598f8f0252108c36c84b1116e1fec1848a2700ea1c340a985a5017a02fc3de8aef00e604143e047bd8962184c03a85a5017e02f405d88b3076622dc3fd8fe3116a35f478383090e6a21341c18129096201d40a9802f145a041423190bd0f7921361ad847d21aa102a3dec2df07111b66309851508a62b0403a808501f1193605e87bc8c2710d42188ac68847225459c862721fa2b1a1d0c4231166393c480819f0a2a071c30983a123222bc44b986391505184e864884d12da184c2588fdf1595108e53989010db2108c3268e4f12e62b74258926a8c9b11140cf8515038e19344be819f0a2a24640e3464d8b7e225459c87ab025219347c78ae7083e21b486f464d896222d42d8864d05a6283a326c4c70b7e1eac78f872909361bf435a839d0c9a2a0a426ce4f21922b0a36cc19f0a2a071c48086d912fa1eac7c7916512b51b660cf8515038e2404426843b0f561b642188075010a35fa426c981134e24647c78981109a459c5404a7388e224021d0c4bd088a16fc1a391fb07420e7402f815a8db32b347c786d894cf0b4c89a46d98f56459453e46138f56184c36c876294bf432428f84b112d9269e44a8b3912fa2b345398ae69303107c2188ac092333e3c3d5895b12e20b4c44e82e91f6521360948895167243f451347c18f8221341624901801a28ca474cac9110301d44bc460582621812351c0c1083e220428f84d3099e11d40d390ad0d45235608d8fbe8c57030420f88810a3a0ba4459878716722254311862a862b0c5445f48cb9f1e1d2244ec41f080111ee0d381a909c211ea440c41f0a3a100445948738c2e11141f3486d8c46096c34f4829883e030425688c306ba22cc872889511d1201e3248b988f072ce4783876f0ee213845da477785de218c43588d51e0e3d4c8de847a8e9322cc28e473d9eca390a389c5b70e5d1c267b181528dc31cd43ab46d586d63e62363c77108fa303234bc4b10576466231ec7f70ff6) (ReplayFast.packedGroup 6 0x6fc168832a90d7094c38a831709a621ac7a9919a83cb079415a502f8ac240bc353499ba442266c216898686df0dc41b750038a86400a73cc6551cf11dd61828655019e0e8473c877518e541f620d90cc8c2713043094899913224945fe507b8dda04ac45350799eaa0a0423741a78842069a363c2bb0d8d408e45f87eb01cd0fc627d83f088eb04a4060841f08ea408a83bc2e91abd2e962648ba4967f050459f506f8c3e2f9273bc4a51ced41a60be8d1c9db30bf476c5067845a1e02831cec509c9418626187a91ed53d3637c87911e9935d619b8d74a0af1d341e65055897e11ba63ec4af18f9139e27684e70941414e6fc897c8c6f29f428c46358c6a14dc31b500f8252403a475c61111d51c9e26187930e4d413e06a8db09a7b035469e49958d56265437348bb883a18b445d4fc782563be2424c84910cd3ef618b8fc716b53be603a84b505763be40ac46c784a60bb43638fbca09b0afc09586ed05da414a745c1291f1e0aec8264bfd86ba106431692032119243603a85a708663dec486890f1d161ffc23c46e38da61b8a304c1030c11046e08d8f8d097e06e40c290bf17f941363fb8b5a9a131e44684504185da3e3c15d8fbca03b108480e4f299e52007281ac6df1a511b1e78388950c5a1084363501d85de069a80dc4130bee1cd4370862d1236245a74ac1351d290fd69208ef6834f18b41fa80c1034d06ce05d82e903653ca67949254875742cc1d5862d1126372c49380d521211b6636c848309b644e27b3c4b51ecd3a461ae8e90a02b030420d835d0252432c5ad500f896a01d486350098dda3da409886d897bf0e6c22a446d82062f7a012c02508d93fee37c84c7154a1cba7fcc6f9185e454c3c04ff7887e44727f5c5470b893d8e7b18b889fd30e442e142ab87ba0aaa7f3c4a1054e38ea7e4c57f1f913f662bc8fa98b563ea44664fc98b56498c74c4fc1915a18ca7dfc6950f752df60178b7c90ef118c43b416580b6059403e4faf845630125b4c0f516d13eb601c91309f533b9c749487790ee04327d2c463005e07ca24bc129096e0b042d3843300ea125a424c6ed109134de69b8e2688f311e45ad4f1d830a3c727cfc74b012d375e37682bd1bae314a3e0c12b0f8124ae1778782902332ec1a9480d8382435a1fac8111256203444d80c10c5a0fd27ccd1330d4d3e1623b81589f071e948ea43f786ba106c1fb48bb9176457a2dcc6f90f2216e43934f8189521afc375900898a3327c64d829118a1239e651874d19691b8e3a086b288e71b8c09184731f06239c8bd4c7d8d7e413a5cec2c118fa2e727bbcfc702a10e868e983a09ecb12e421e8c5f064e149a2eec6df0bb93d763a683d09e7b10e41f2414da0f2040c0a881530e22053279bc4cb05b605da78fc33d07991b2e36590f49e3b06e47794d0b8372342a78dc6db0e7e1e243ae4f178e7e3e0a48fc1290582247a77fc88f18a53be63fd904c9def303c3bd87b2996f2c4c2024179996e05e2776c61f21713b5e6a583e888db154c2364eb38b06175c77f4ea39dce3afc74c85371e693a560dc8e829d230bbc0948dc29d03003404d4e79860a033c3c384f109ea102c24e81b69c67070408c8e329cdf0bac5444e67805239762e9808f1d45391676281f69c7f38fc05284ff0bee314c35f8ba9120d38fe86c8103033932360e08c8c8ef7070408c877b033920166c589ac8ef704646078797098a070486b85111c7e201409b8173192a017c5478f31089e13bc279840b0ef6388a71fc1190382333c71bce7b1e61362e522809b147535366c580d31a9938ce09b8d709c4b3acc0554ba58a222e92711c13711f1027604e818501a1387e35f89d68b1704cc7bb43bd8bc60fec1de43958b16420c1ca8357097a171a6f8c67d0b7137960b48035129d37562ad924e9b9718b42108735171e23bc48dc8951e0e246c23e876a8a5f1ebc29747ad89861eb416c8be50db631246484dbf8f5e467209fc11f027d36b617d81bb0655368e12b833297c718543ce8be29b3b12bc8344d7783a63bc26b1c73f21e61b2c3b94d5b888241726a9c4c30f3e2e660de8e728b7316e43a28b989a7f0c043ac4d0f837e37f467c8ccf015a3c72685c13519f3046416d8f3c917724444594097812e014a3bbc8630eee22ec78384772141337e261879f1e9d2d4617f8b5099231d74394872b0b163f9a642c13700f239e20aac12b057e055247ec2bb11f921b60de886c98e745443c34c6d92120f52624c6dd0ac61ca25f8ce3f17e2372c6ea4c319dee3cd2617c6f90f092dfe78b84731eb20f8425d90d29653117427584ed16fd1b262ae86c891bb174c79a46c988c62df477686c883e71a9407a88dc83d7051c594406783e607ac03384a097030e5c5c04c2d8816113a606c65f05c1197632e82e0980b253c02c902101a1209e41388331dfd2ed61828655019e47f25c4c2bb235d2e062b385c496c313042934b5b896a3e125aac7af23492d460a080cf167f06140db4b35823e02cc0cd4b3182ea44840b845719f1a2ebc2b8811b097e07040b88355102d2cae17f9020965303d40844b259ade0df47144b13898e130c22a4b09902a1a9a583c3b908152b361e59252958712bc8d44a7da45203a221dc3b30876403a09fc193027d29ee0b6807c88ff0454694447988f211fc1c2414d896a11fc0a683849243))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c0ef848f090a216401c839d09de124c11281b72142071a0e4c00918ee012c0b6810d179200b40ef8c870392084401981cb10263b9c5b58859189904360868c930096002463b81c900b20a8c608816d0526401c1084293801231dc025816d18fe01640ef84ed08ba123c248822b064602148038371172e08bc11382590b361e1c7d283cb1916325c72a871f0f65043601681df190e15540e888131dce043463f8293189a077c643857f05463a645e442a3809600e41514293809600e439842158aaa15fc2d5410d805a077c643855503a2206c43c88190fe6012c231810c83bf077c10a8bee821b2df41b88085028e04320efc04b08b6490c63f85610062002463b8169010a0dc41cd81d11906206c43c8341078e077a10ac04b001231dc10a8c8307360a4c0424215839208546388211065203745e44329809600cc151c00918ee0a4c4a742158096116c9218c7f006215840e8881d0fa6206c43c8103001231dc277821503360164277803314f6065a10ac40d18fe13ac2478bc9080a035c5cb820d19160f8c1e283410cba0dc4647867f163101de1b8808480972db40258c830e4a2a6a025c21518e22db401182a3042a31c40048c7706522db45e4804b06fe0854638869310a2008c275848f1822072c40d87db0a6231fc03b837108aa114c20585892122121a03bc02309de13ac247849300ee3e940a383bf038e11440db822d081514c634984eb091e0e442b38fe908a61624205437f96da0724643853106fe20dc6418cc3043114c66438b6d0046072c40e88af0aaa08546388851001231dc27684910ed2323c2bc85ab0b5a196432d870b192e322c192820d0f722e5c29887868ed32db401181cb10361f6c10a8c7110a2002463b84ef09261c945e4804b00ee30440a38323038e08b40db4725842a31c45b680230547072c4098ee7121508565b68f1316da085406c8bc8842b2db41288725042a321c151867d06e221441ff845285472db41288725042a321c1b880230396204c7738c8f003a313406c858f17924244151865f19151c965b6872501be2e5a392cb6d0046072c06c8bc910263b9c428800918ee2e1c64390a30e4a0a8c348c67d23b90a8e643840d16da008c0e588131dce21440048c7709da116c647801d189a325c031883b0d221c8c53482a3207229bc53a8a7109f231ec3b48ac28e4b19648ee8c8f003a197c6268c971916163c3918724970f008c0e580d91792207445788131dce15542af8c8f04823a4c6264215839220dc661821490a32e1c4288b6ca1470efc1ee8fa518fd42862928c9690a331c44288f12a123158c34385c290a3214464b4cc388b60dc41be8c7f07b640ca5c3cc9710a22db401181cb1906204c773890b1537036c5e4490b845e089c647801d189920862c4882090a31494608483788b6242a398c00918ee017453d8c1086530c8c60842c989de066a149c16d182100260e48009189a0ca439882931032205442888370591208622e856322890c861908c9685933044638882117920b2464b482181aa036406e8b9716da320c331c03300ba2302164c23d0b1e31e4638831109da117424882550cb220842b1854b0bb6323c3c386631906149463c8c71062211741088e55211a064c3d88b6d17de1c2c0a782c8904331c463c831104aa322c32f90908e630ca46388c790622321c2aa81cd102a20dc4108731191520866088a9b16da0ca46388c870aaa073440e88af0fa6116c41090a107261f1c64180e3172d208654d8b6d0652321c0e48c7f042242340c98bef170e0dc41bb8c8307be208464b4b87865231c42aa81cd103621e40048c4d08ba2e1c5be8c8f192616548a34a9b990e0ca463881c908b6428c108837d0f8e31fa194ca9b0652304254dcc79001231341128c7b061613bc2768493044e06dc5e4848f09d608a42058491198626b40608a9a92170dc41be837f18fe242c64150a3801231345c380d9191e09045e450a18072116c887906506ae324c1df856d0e22322c333924b0b51424e6388b9701be2db2848c241191d2086275848f0a4a113470c8454801300241488c7508ba0a3484840098526204c77388210011409e5b68f1381ca320a410c1db03b2160c0288c8f04862f22298c0d301be2f241158c7085270a4c22d8f128013116c0048821102a14c4789c5610ab631fc64587c71e262e5a298c00910422054149c1cf005a00a45f781df972e01360c98c10801331ec149845b001223fc409804d204e077c6438531039e00c40118c7f24862db2026c45b000201340e78f0916da1584643924318fd424622f826c801331ec14984910572124c0eb82b508ba117c136800918e90ca61948c96a11b00cc22f8c5d812a317258cc44f1632320a842cbf3029e2dc2458c583187e22c43194b1d886210d458e4f9b894e3e6a58dc42d086a2c6a761c5d71d86007283ec3771f493c5627e84af1e2a423a45ec54f0af222f484985aaa05f1a0c8ee477785de1dda364c02f0d911c3625a870c9f4b00c48174155896e05527cec55d1f493dc625a907c98db12e46364e7789f639da1a2c56106891c9e37c872696fb15745be40538e96014a7a4c4b31ee1240e0958f488f7b13a4481442f885e1ef2313c4210c4d12a62548f9ca00312c48004f8989623f323f7c2ef0fdd0d16018834487ef1dac7c483f685a3) (ReplayFast.packedGroup 6 0x246a539cab315721afc55d41e58e0e0792197cc3b065d18161788604941b18b46df489980ea28e240fc90d0902207a338ca731561135e39a8b028833106425a86f50c5a0d7426b43f78b4e12cc21986eb07ee22641ae86711fc603641c2432d84ba1eac19647c9941a28244fb87c913dd1c6637682bd0e3137962e2869a83170444133818a883b18b420e4c81857a31da338c5a70ce12ff66f2886e8e2f320438b46718c5a19c447788951e0e2ff2424c12b10913c2603a89469ac7140c80d4c718b0618ca1dec4eb0779242e37e8c7085c3153c170475b80463c2229fc3cb12150aae3c9875a802b00548a0403f807e0aaa0a6c4b302990e5629f83948f7b1e346b141ab8a1206aa2c5c4331e91126624c858a82d705ac3de4d4d896e41ea469c57911a5350e20d900e9a7b350c6a680d91a79126e383849a9ef33bac1d24de584b2185c6f24f5780ea106c07c449b89361c0484b4d4981aa35227aac3050fb53d4e287870722e11f6e3ed8f9687170e2c0404f2d857621ae175886a9e4b10ac4654f23860e1254713482b85da20aa789c4331ef13bf67918f449db33cb4471441188223b648ed4ee98dfa0b3c3964ed9a1ce1472731c5f71cc5170627a85c09da30bbc4ee4a938856107c54948fd857623f2763c095049102de05880b71d87412c8834ea9a07e19ca752c2211c113a762b385c298871e5c7b5461d8c3a310a70dce27061e386a74bc439201537b66f68dd09cf30c1409d8424836b0c1473c80cf093e06d26e4c7851b921e1a0e6cb7b039935666ac8fde9ce33d6c8794e63885219ba1a7c447069d38861768fc69bcb1a6c29286989b931cfc3dd4dbf88264762661c43311323f8c25b80751f6d32ce23e90c485631c041584c979bf608346c949f993f20eae375842d0bee1cd428183aa99271be45cad23f17291e563ca8ed8991f162439742fb85f63d5a1fbc62d07ed1e9e3d38bbc98ef12bc63b4315862a466a533c25714cd322e06f8dc894cf1e845334c87816e39c2422c845203d320e2b485730e59244605b8ec6883b1074488460d8c1a07ec10b4c7b82063d9a47ec2ed09620c4c63d88fc84e712c477e82bb105604ac49289290ff63d4c139815898ff398c1ec4c7b89a23ee263cc1bf1bc131de5368f2522850c56129831498eb094c7e24c7182720b54659482b9dfa0aec4154c4d9d8241e226bd0cf09ae4342619cf99068930a60e18dbe8a87150c7f54c118b1e38822f2c5e513b1301e39085c489ff13fc7cd4425a20a06321e8c425066e0f425f7d0830b892f26249849105612e5e29f903c970f10e42964b6d82ea04cc3574b6980ea26ba5a9c43522c6390a53ec43514fa390a58cc4350ce52a6e3578197002e39ea53dd08b09ea477a52cc435085629623c0c6f90f0129d63768cd88efb13c43be840a94e32da4749829a8f1310a474e475f8e7e1e243af4a6fa046457a535c7fb1206040c0aa4a459cde2772508c14105fe441a4c9c4b51fc61fec85d838285c3196c170490b8ab200ac1a048d38cb6425245ec817064e4262428c85112923a5c4aa485190a2284415f8a4490a30aec74b8a1e9077023c761483796a6264c25284ab13391f6e3a287471e8a47ca2b5c56b0d32159c2b28f548ed3004c040475b8df2130c60f85650e5d1d4e1208e048e63156c7548ea48e4b0a2c3ad8bfa8e3f05b4042453187264192243c4871a4913566038d3108c63452243cd310e22336a1bfc74d1a550d66275845b1bea1fd41c883e6865311748a641ef811e07ba190c5250f75076e2c181da8547074440981ef9d7e07ba0b4c58f02d1077e01b8a7a821b21e446f88d3249616aa026c7530b550026004804d065100261948c79021a31c40048c3306b2077c1888c7704fa121c64941df86b21d2c190800918660ca401e8c79021a31c4275845d08b6117c247820f19161d346498c9703aa09f413b86e705461c74643866714861ea405680b900360174031902703be3864226435986420ca463c810d18e2002461984ed0e3e322c1bf8c770622075452387610ebe09dc15184d5190e199c521835903be2db441b8a3886b304346388c870cce0024619803d08b6117c247848500ba006c04080b106e20d641ce88bd0d02323a26ac4d50b1e2ca21bfcbef001230cc1378c7504fa324c194800906fe30ca190c00918660ca41078bef001230cc190827719260c24298873118fe118c276845b0e491cc60048c3304ee324c1948c79021a31c422d8df50f8e0efc1ee8c8b1906155c3348ee90c011c963b08a6a8e3f0024619820f065114c66498329001230cc63c84878e9a083c645432198f22fbc184848718ee31d4190828f851e3b447694487801230cc137827d18ea324c63c8329001230cc1078c8b0e9a0dfe22d8f9d18fe02e46fa4329801230cc1948037172e043463882c91822059c4a780d517910ca60869092864330441908c7a854731dc63a8491092631341598293852228420efc45b091e12141d183a507ba37d20e5c0a5059104360048c330416322c63c84ed021a4974649416984522ca2086c009186608242779270809713bc104819a8013002463b804b03be321c0868bef02d200d46f28859179231342bf805123ce30a20e4c68b0c410436608810d179200b40ef8c8703920a4c626857f00a2479c0e542938096002463b816d010a)) (q (ReplayFast.packedGroup 6 0x3de6b78d9f009a0dc407b8e2f068b0384715868f03c214541008e0901a611446d883ff0ea503de70083cb1f4902361138db0809b367c0268e1308f602347149065007232ec06a90b51b61023623d804d1c26367c4f2808c812303544d38db0811b24cc32c89831b3e013470981e10a2a38042b089e71026206c40e8ea71d7e22b43f08879115e038c71586870cf211347168e3107da15e42af85a906e612b406a8db119fa34048648de1116622dc006808d09f60f0c053844b1c1208dc71386350dd61d9c24184e301ee1f42046c02b19fa34040558345011a024427c84e30baa18ca4f3ce010ac200ac0e849839b3e11ec02689831c26279682789e3806e269e02c80809307013410d4933926638ac0f0851508a925fe2c48ff49267367c026890581c6384a458c0df1c2520462e98e0888f7013470984131b3d0f261198db0809b01344088fad1c5201346cf847b10221a3c71583c90d1238b43e4802b06ee154c411ce250681204623d8659009a367c0f085151c5e208c7158683089a38c42e689051c0222c4714803910220212482c037010a020402f8059081613cc0cc8167033522c65668d9e908308bc6d8482383c20f242188a4888f701346cf81e10a2a115471583c9163901366cf8841009a38bc6b7868f1045013632c8d6f03c214540708e2b0d261a0c718804d07da1132026c5cd1c5a15e46b7804d1c523b0470091151f82204a0c1c08d030501362bc854f06fa013423d47c9811e022c3e4486981c235ba420cd6f1b3e078428a845510470384715480f8ada434a1e4c3c9078e38bc7d68e288f933a946d847bd87920f2c7158757872638a23a9c2271c6220ec7024717847636c235bc7531c61161e7188e050b9a22c218cc319126507362aa81cc80af161c02b81dc8b93039471541e183c2172451745ed8066253a2e4c1bd1bc1167e0c2877483c307845178c0f1f1602146b783bd9bf2251a18cc97f1305090e0428f091add087e2e489b683c307841de859f1876087c18c82431e36337c183914f1c4d090e12183198f7a337c79142438f7a337c35b421f83c20ef42cf8c3b0486087c6c5831915f6094c7098b0305de17b218cc09b15b61bac4b781290582210210fc9cf13b60c645058ed104a6389c10f8e12863324c416084b7137e1bac129890d06321c5c4e888630d6a3c44783875d13aa1ccc85346b793ce0c1c4e1810b1c4d1726569809b15e9167e52b8a2e8ac70bc40d34541845238121decc0f048631e40f083bd0996276455a8e271e9e0c1a1decde113b22bd47408ad2848734340f0c24318f20782121c24303c2303c4ec4243848607846078ad301362bcc1de8e2f15ea132c64943bd8bee2bda121c1e1181e378455a8e27043e384c579854104a6367c5858b15077a3fc20f0cde103c2090c0e189d883c3090c0f08de10386158c5ae8b43013610b45af8e2b0df2455c228456395e62b4c04d85f7085a2bd47178e2b0df22c4c5ca453593da0cdc500424383c230ec29a856313b630ec4e989df0bee38bc12189dd0bee38bc1298e1304163804498842d04a6140c2fb82c10632219443488611afa23cc50e8cf30eae19cc2b086a70d6e1ce42cf8da48ac7158c04d8a310ac61f2440782e90b922c043828fab1a7e094c216865505722b9418c89a710c5203e713897b04a610b4094890510c610045728f1115960c0477c8a8a8f9317dc71782430f920ba473787051f56094c21686230caa2e3c57189a711dd1f2628185f712f204a412989051ebe203a2b1cad50ac60ba41758a7f04a63eac7098655045e468456745639c4e25bc12981291c2608ac6d880c1159e3c441808abf1df229fa29ac9cf18762abc04d8ab7157617dc7178ab904871be42618b94845b1f2450141e19b7e158c6f081e11c2614d479a825303c2384c1218e2f0a6a3cd41de8d9f19fe340c4d68ec5013608b481485030eae245c59c8abd0fde25ac55c812901aa130c37e81a3247e05f476d45358486389c183853513722bfc7178cff1a062b5404d897715fa2bec32f84c30dfa245c91f8b391b6e3b6a29ac24303c2384c29a8253135914d670982531c5e0ef46cf8abd155e14d448b8abb0cbf140c3704535967225ac06a83d88827037c6b7424383c2384c1218f350a6a094c4f185f713c9090e0f08e131c4e28c4183828d0cbe38c4121823f047236c47028e0900a2208c46e41e183c2087c2098f351c4d104e10f8e27082602146b78d631e133c244e84d6398122c5e44c896a88273c4420989df13a627846b189d488273b14604822d0a0640a43ab891708262af2116c22d162d14d676285f70a693b167628ada83c307842f68f3593b62bfc1778ab68bdb087c71341e183c2087c71389df0a6b2c14116c2ef1575087e183821f045a08ac112828d1c1238c46d88e050a6a3cea0f0c5f70bda274c56d8ec51c4e0c1c116822b044a3cd41468e311b623814416862903c13cd610f822b1c123cd46d84ec585de2aba6dfc56314af070c6f045639876295c6f082571c262bcc2a083bd1b3d150607180d501be38ac6d88d6f08aa47741cd8e310cc238b21deccff1a0602b40c88edb0a82158c27b8e2d0cc219ac71883bd1c55295e7178af715e617dc52b4c3b838e37824cec2371c4d261e762844a9237261c49d809b13391f263e48a0a88272adc55886710826) (ReplayFast.packedGroup 6 0x1742ca80a11d76152c3688620814333fc681805d01420f221d7c5550afe085446688cf1dce20540ee8001039d02862ca8e7b11d63aec35680a086ef3eb4714837703bd0e4671685551c2638ac718869f0a9a0dc42af88cd119e3afc40a844b0006073a1bec2071c1248e4714837d1c6219d42a683712472077c714437d81ee0dc40efc42b1f4903de35388131d7e3cec64a8db0811b38047098515081a17ac05282071c120234718867923ba11546d883710726024c71486a712b23e9440984f922be3afc45a81f710c217641e9408d81ee38b42aa81df06e20e4c2af808d1c51077e07b8e2d0cc211347d683ed1c5239647e186a681ef1a1c5ef403f841a00fa065d233019500fe1078d6f1c2617246b78e131c02008c28a803f1c5a155407b8371039e155440e88af01b21d9a07bce010aaa384c22a86791c62203c7148b250abe023658488ce807f3804709803f1c52158428a868708aa0dc420685eb014a49544ac8fa5102613e48af8ee71d7e22d406c88611b620f4c3a983af1c62112c00e83911c11018e02681e100c602341048e011c5e145407b8e2b04b2296207bc1ff1c12156c2e980f71c5a077c1b883931c5218d43538e31103a22bc1be41df81ee38b401981ff1c1211543418e310af232540408db100ba30c470240f78d262f7a046c04d00c6078407b808c82cb0594040838d07323f9a07bc51501ee38ac0ef86a114b1077e7158e2f247238a452c83c50d3a107c3258a5481ef384c717924d1c5215641018e0901ee0dc41cd85411c5a36c433388dd1f9220b475f8e0511a220d402e8de10abe09540ef8e31047e386a07bce2f08aa11341f689e31b62228c32c80f10cfa01742c340f180662302046ce2f1c263804031804d03c203dc0788e2f1c02384c07b83711c56084c04683c981ba36c2046ce2b011a38a491c8e2d0856234c23d40f186e2156c67e8d01081a0e4c1cd8e291c5a00c435389590cce206440e84a522be1fcc3e988af116622dc2d585af111e14dc2bd857d0bf6229c5c28c53029603c408440f79c5e380407b8e2b07921a842a6c42b16390f2691c8e29078a10c47d240f79c5e3804019851508aa11341f688a30cb248e433e8e291c621a9c2e68813115a31c47788e0480c7013407b8209009a03dc0f08e131ade145403185c91c2635bc1e48371240215067178e2d0a9e384c33382031c12174c29f8e05048238c434c855f0af2114446683ed1f8114fe2bf85ab115e209a1e4ce131ade4804908845480c7384c6b78e2f0b92384c6b792010a2a35bc01e80950d2238c41018e0900c63b5400e40639c0a018c608834586c2006a07bcd6f1c5e01340f08e010ab603dc7099115103a22bc1a2837101b236c41e48e2d0cce157c10a86b68793172488a80d91b62204c75f85150d2238c41e484139dba38221e4d11501b236c44098ee7003a0e461198e04868b35bc0f0804d01ee14541a283911e5611521c8ce011c5e0d141098e13222a204c77381e10a2a115433e8e31003a381406c83c8868b172470940f79c5e38042ad8d6f0a2a03dc7159115068a204c40e803f115a22bc71681ff1c120e441b8837d1c6240bc6d88ea30a810e46715851508aa113432c868307da3964718437d8cb615321a2ce291c5614546b7855b0d4e2074457834508aa0dc405281ff1c1225648af88bf0fd61a9c4098ebf04a20df4702822711ba36c21becea301d10d1632c86930d0638b4718837d0a9903de700855b1ade445440e87d3085610d40ff88110bf902361e28fa4809b367c02680f71c5202341a283931c560e4410589048723380407b8e29068a48e47168d9f009a0e4c71581e1120a15546cf80290f920e4491587de872310ac05543459b3e35bc04688b11b3e0d146b7408d81ee38a402683711b3e38bc1c8839324721ef47158e2d0cca153c0468df5120a07f47048123011e174c6de85fd004e3af2046ce2d1c5e38ac3328d9f1c02104c702821b01ae0232209c21523d237521c8ce2f1b3e35bc45880f71c52367c0268413008a37d46b7837103c2145429f8e2b072238b42a787171b6240bc718865b1fb2381403181231d691c5e0698d9e8a7f21a46cf44139ade22c47008d6f06e2078428a88691c560e4471680d31b6240bc718865b24a103de02680f706e2104c38b8d9f1c260f0c717853f073638b42a981e10a2a0814704808f01aa36c43a98e31089620b4468855e8a7f384c6cf80e31c550f0e1b887bd0ab214fc43c80e30baa035446f8e2b011e36c41e18e088e2f104c38b820b1c5d1c5e07b804d06e2367c3de87171c560e6c716853f10f2237c2ac81e10a2a1754170808b1c6240bc6d847178a7e21e446f85590baa1974047808b0d1f38c438b8e08882703dc6cf804d06e2078428a8e010ac2104c717868f1c26038c715839b1c5a3c2c40e88af01aa1d9e2af8db11c621d4e33c91dc8d1f367c02680f7082638bc3e48e010ac20dc40f085150baa0f1c71582011c1218d471885d724b21a9a299c5331b6118d681782291b62381475188130d4d17560158822882700ac1b887bd0a7e21e443d88df0fc602ac047808b1c1236c41e18e2b01c6088470943c3873608ec71682e11c6103de6cf80f70826384a07bc0f7041635bc6cf802b009a0dc471783cb0a7e21ec3f183c288f708ec71843c381a602ac6d8808f1d49))) (q (q (ReplayFast.packedGroup 6 0x88c70485890cfe08bc6d88ea3102644543538d6f1c520e5c74e4007800608a400040038002000c1058e01000638c4000803f077e08341008d9f1c121f242eb8e450045000e7188e2f0b9a000401f83bf000e38b42bc865b05c2235c75f88ad000600946b7803703fa382479d844b0c6636c404483ed1f5d00960018e31007e0efc17088df0fc2235c77380251d263812012c001007e0efc10e8e090412367c047801f0155000e718803f077e0b8446b8ebf1dce00040018e091e7636c41138eb31c09008e0148eac800700fc1df82e111b63a9c700875b1ade234446b8ee70cb6000c70282151baa442461f86a706e2367c0168db11c5202646de8059021e42da003ce2f1c62000401f83bf000e08246cf80231ade07f4704808f089620c43f080ab004e00ac6de8e290502490c1cb8f8d0109008e00082091b3e00fc1df801f03fa0152003ce2f1c62000401f83bf1c02001c6b780231b3e00a401280559cba3822018d06301550096700803f000238c471780071ade008c6cf8029077e08846d8808b01561f7c7538dd4804738042ad85cd077e07fc70480231c0a160c0128c311b6100962ad8059192a03c41b883971c5638a432e803110ea0d02011c2270cc636c47158f3b1d3e1972003ce010ab638c400080251c12001c011855b044e14ca012c55b0006001e7948e0480070874000ce13000e38ac00180570001000e7008e13000638b40038e2b000200fc1df805480073804709803f000200940038e2b00060efc1f08e291f4a0dc47864025800e38ac7098001004a015e107800280ab038c6cf83e120fa38a2012ce01000e38ac7098e310002009401f83bf01c6367c1f082071c5238247d2837101ed001e000803f07be367c1ed8e2900560efc0038e09011e02ac0f787dc800f001c7188001007e0f7c6cf81091c25001e0008007007e0f7c6cf83db1c5200ac1df8055040a382202ac08f130e02aa003c001007e0f7c6cf83db1c52001c3ef8ea713cd001e0038e31000200fc1ef8d9f07b638a40158e13077e03540558db1011e01f2003c001007e0f7c6cf83db1c5200ac70983bf13ce204c40d8ee70fc203540558db1000e023c704823311f63812000ce1300aa38ac00180551c5638bc0318e2d0a9e384c333803f077e000402b8e050afe0374079407d8476382202bc0a11c5d00067178e310b9a01540318e2b1c2638b43338025000200dc01f83bf00ae0b8404a805911ae006c456807d1c0a31c420d88d280fb016401b8cff1a0602044a78f05099204cc068818b1c75015671780631c5a153c70986670002009401f83bf00aa367c03e80911c6235dc702857f011a3824084c23b209d0246717803f004a000403180551b3e01f47098e2d0cce0efc2e6857905c2235c3e98ee71d7e22b441e8d771c0a2dac75981db0c6209546d88e0905da267203ec0251c260f0c3ab40559c5e38b41df83dd00aa153c7098667077e01f4702857f011a080c704407d806e33fc681805d14c20904040807d027211141c68399174a08fc2508e27074e0a9c5de8f3480ab38a47178e2d1c2633f46808e31012238142bc85cd0a9e199c46982e106f60dcc46b88db0fa63b9c45688ab11a220f40ed81dd0c621bc439d85a904aa0bb402a912d20e9024601b8e2f00ba02041b888d280c70004012803f0ad2018c10b80910b1201342f383eb24862e042a586cd0bba12f47b0827b0e5502460318001004a15a401b803f19fe340c048869d07d6490c1cb85c30b8e0e540af85dc8123384c0318d9f004a000401b839b012101361cd804c81e736c411d8e09011b174c8c9882680a30dc404040019c26014471580010007038c6cf40019c5e384c0288e2b0cd200fc700855b077e023470280011c6203746d8823b1c12174c2fe88d711b63afc75384e500064422000c55b0cba235c46d8ee71d4e23ec0009108811b38bc70980511c5619a4700855b007e0efc04680a1848208d46d88e090ba63a8446e408d804a384c028803f214a015c04a8c95047a3c146024057879238aa028ce2f00a2367c70080291c26156c01f83bf03a2204c40e8ebf0fa63b7406a8c0d0d1d01467178e131c02156c012803f077e33f4680803307ba38a401880511c5a199c8848fa51866204c40c881d06e23b9c3f987d3115e0b8492586010bfa38c42d485010ba6173c2e88e090eaa08ec48b891d1b62138c4528b6b22363814079810900ba051c03f40519c0200c47178e130ab616743318e0522123e946198813103a129c77387d3181a38c402883ef1c110146206806d19fa340411d8db100a23a6402b81d90b0a0e1444188a7052e08e47134025804a35bc70985c9007e0f7c05040259ade384c0508d6f1c261724717808d1ade384c01f83bf07ba38a42ac81df1c5a199c592810d0049077e7098e2f03be38c42b4867d0b120f5c1ee8cff1a0603646f08db107fe217c27b8f5b1cfd077e1ee8e290ab20efc60688d71d7e080c209408d9ade384c01f808d014238041df83df07c238ac71483791f49028606f8d9e811b00fc1df8e131c5e38042ad8d6f0046442440e87d3181a38c49008e011ade008c88488131d7e08ec2094063817200fa026c67d12fd00fe0f0804d00c60834107803f011a38ac7008e130066081c0568e0906fa38b433583910bb60ddc1b881df1c521f1c2b683af1c0a) (ReplayFast.packedGroup 6 0x10042c784cd049a420c05d8127125a3c240ee80e68663076c3d28615177e1d8c0e190be864f13ec27c8ad0854f0b6415343258c3e02e476b908b033a11ac7f242a793560cc416b81db0596070c7be84c1057228dc4a38a3114660a9c51342cb864a0cc416b821f05961742192c1db0172187c1928327064615b2192c1db0c3e02e453d908b033a0c942e445d795da2c0c25284f90a8117267f2852f8502086a198cbeb03b50bce05981172491076e78782d9146a076c12e82b905ae0b2c17985d703862d5429787af244a0cc417485c9137626fc7c089b48baf26ac51785d1941e251c2e7c639146d0bce12e8dd905e517264a38a2b202a289a179c2d7059628cc4a380f305e516be27e897d12b63c944b7458392f215f6006893085f325e4498895b23463c644be41db85b23c3c0ed42f3941e28bc7f98a2c83b70b2c0ed42f183c227b20edc2f315120bcc2be82d72372076c0e1882512f20ae457d89dd16060bc47c781a70fee2b8c5ad8f651591076e1798b0105ae0bcc4bc91b90afa0ae42308af515f6160c258843502063f7c38688b503b62b244308d7d15ae178417c8eb88a3f1ad4620442f82460672179ca0f0afa0bcc0e188bd081a10bc28f85a982462fd46278a8f066a1ad44ef8e53120e35f443089db1882274a28fc1c30a2a026c0918a8f145110be16b8931038615f428a82d70136048c547896e85e728bc2d4857d05e610ba1ffce43211222dc1ff89ec885f0ae44dc8123085e22dc721442f911e10bc7298e8f135d0bce00684b70572048c5478a3114b20bcc28f88b70f8216ae25d8a268b530b5c496857d05ae048c15c85a9151e00344ba45a99236266c376897b09fa3a1c56186b512a63ae46234587838623c43098c5f13e61e6c4fd8dcb141515f651985871382161c2be82d7128a16a40818a210572359c50c45a98136285454781c31435161e2be85868b1707844f445878dda0ae42c389d913b6277c4eb81c321b2040c54789d3085a38fa2c3c6ed0572026c5148a2d146a43640818a8f0b0b070c517457d8afa28ca2c1c979160216ec4ee457d85ae0ae428a8837141e1bb451a8fdf116e223c6298a2c8a6710ac299457b86ce0dac227456d8ec609f410d4215842a26921bcc0c106f111a625584688ad735e47c44245848a268a2b2d11f001a22dc77f89c88ac3273404d8a988abf12c4094870923d9156e0798a868aab10a43c4923314bd0a1e16582868a83146c45989dd1f1e2a22161c21b042e07541614537802e1da2299c43513e114c635a874d0cda1cb2283cae5118e2b2a271c431083e27b477789fc894f00dc01a828a892b092c2ff447b8dc6187c3068c870436085c0ea81f90a9623b40f244558d8617ca009c01302e1113620f8b1084db09b4171401382ea13240408013006e1aba225c2dd050d0ac613482b08827210c76f8a7086ab1ad4081828a84e70bb4139425b86aa14c2079c25b01e5104638d8b6c851f0c2c147440f89f61042200c565180d0ffe25d87c087df264c45b43e185de0f821f6cf9f16050f86431877716723c1c26984d117710f5e2388978879313f46ac43c38d9e1aca1d7c4570a0221fa1d3c303167d03ce3cc864905fa45ac07987da829b10cc03a888f1fc61fec0a6858a87430c1432a80cf07410e6632a902c872b449448a87288723245481986a086fb35246a0437b86ba34cc6e1889b0902249c8234345978e34a419a8103068a103a1bcc35d0966142c09886ed0db241fa1bbc4b30182402214bc075096a0b0414b4373a02a3d1c6a1410b892a042a1a2cfcb02a10b861ae841b0a0e12dc09480c1202a350c83f870f0db10a9e375890c852f10cc644890d0b4e32cc4334241a16e420211fc05f1d090436280810c807f30e401f418b8316268a112c76f0ee21cd437a8a8a844707e4650421d88421b5a10ac9430136263a0f7cdcd1b1e037c6a841e39a9e322c6c6410b957a1fbc08541e18866169c03a87d51ef5077e3768c528217042c4e141dd8fce05620edcac923f62bb20dbc1b7133d07662fb865e83a3108420041b7927a026c4c44191940e026c5a2418b931a026c4a040b1876e02c41a7416581822b8a0afcf9511a904362818ad0821331644eb40f7815a39ec0c991f881e7122c2b540f1830a0c1a057c0af021e43fa068c73f23bd02ae1b8845480b7016c47c40a18df2419c879409984520894617409188662c6a046ca4900ea2532044c08f0ba901f62aa8b7b0eb5019611c87da80c7412c7414057a09606da02ad2250326180a026c03710b100fe47682b28063027c012c0d1004a0192016c49109da1dfa014c1cb174d009e04080850996388a012c06101a1008e67d8ce908c62fe200fc1e30689001e02e803302c9000e0c884f680030004003820b1c02001c0018001007e0efc00f8d6f005a38241068d9f0052008c3ef8ea7039e1a9c2aa8e291c5a0e5c786401f8006000400f8e2b01b6210200fce01000e00fc1df83db07be38a46cf8561005a382401191c524a9001e00080031c5e001c71682291c0a15fc1118e090ba630c442040079c5e000c000803f0cfe16240038e05004a367c0268ff5004e000400182231c12023c01f83bf003e00c2026c03f0002000c0038e05004a367c71783bf1c0200b47338e08805b00041118002804f35bc026839707d5009671782091c02)) (q (ReplayFast.packedGroup 6 0x23c462f819113be026c5a485631679043e0ab80131af629dc0ab8013038633240738c6302ca281c4a082f3098a052c0bc89f50ae201b4500810f13da30dc0818b3082cb055c009851501362b640ab814b12f5055e00981b71af6070c0f0879b02ca055c0f189dd02563db40bd892502fa1fec5648c7b032d078e6bd8b0282af059400981b7028e039c6318d7b03860afc0ab81e3032e05f40bd85c7010a1f5c5b48d6883c712dc15f86ed01ce318c08191c71fa2048c2c589fe82af06dc0b2801303c21e6c0ab80e718c635ec0e1851503c608b44fb8a09085a16a20f1c09b168e42245914165802606dc0f0879b02ae039c6318d7b0386317c0f18b030dea1cd412b832b05d243bc493889b02ca27cc50289fb0a0617dc506858701aa224a0b2c1651879078e00981c318be06dc0ab80e718c60afc25b81e3048a040c8e38fd102462b444fc89fe848b039c0098c63036e055c0e18c5f03c61304294840d03c21e6c6648d7b032e06740be8187016605ec3578d710b520a3a0f1c1b7057e004c0f0879b02ae14541228103238e078a122c1c3098214a42068c5f1992039c6318d7b032e06740be818701661abc6b88eeb0412080c19582e9048a240c2d4880b1fd909163578df504d9078e0918ad10136280a0f0c1c30849055e0e180b9033a422c279817d11e2039c6318d7b084a1e6c0ab84d7160605ec4f58a05083227ec6678123087229320abc1c301720674081812b01ce0afc25b81e104ae0cac0f182e900da055c87741e1838602e40ce8103057e12dc37688f1084a1e6c845817d01ce318c0f090772381078650481e113dd06de00982450292039c6318d7b0386145413c8215036e1cd414c893f13163db428185f71246249c43085b11afa226c3a886b5189e265c165899118be0c641e8846d10990b2e0608a0c8533091400982790a2a25bc04d8930851f3bac6fa8209040609b613685470a92400c32b87c3074509e608c80e70026070c179810f098a2cc2087c0e703863324642810f05e638da122c013029235ec0a58979038635ec0738c6311e202e40ce82450206422c0be825706560ba46b6812302f624e2122c103130a26944d085a70dda048c4cc85010d7e12a20a5c0b91bf905260e1879b0849004e7878149150a05240a58013048a27040a385d084bb039c05c89191abe06641749068848b343c4ad4105820e04143e24149945e05240f9cf0f135505260a4814b0b9d052600981491a1e25ea0a4c19f0296004c23881f30f56052452041f38026095c0a581f31a1e16ba0f9c4fd01ce0c2405c807321160cac0be84f305d205ec812915b167222cc461851d081a10d41f28b57068e2cca0aec4ff06aa442a0a5c2d90025052607381bf099637f408c83330412104209acd9706fa036406f8d8881e7150458140218172100491d401394663c3c0098a85002603cc1224013804226a4010801301e6003426682e90a320524555401381e6004c073892f12d2259c0068d9d05d209e2010c0f30296118409a802102ba48544f684bb0b2e1f0490989f482bb12bc7ef88b70ff61f0435484bb16d1008609582bf0dda039c0068ddb0f62097419582e90c7a18fc80086a9121e212c0818021184a394c14c81970aa205f468e81f2826b004c498801301e6052c073800d0246333c0ce8a9b02ba082417c40f3826a286c009814b026a25d409582bf0dda03cc10f8af30bea2434562413582960a3c09a82cb1396048c2ad84af1fbe22d46be8861116e10d40a689c50bc247ec75c83350a3e271a147c4af0296039c14782cb05f60bf43cc8fb305d20cc47ef42fd895e3f7c45b888f0f823b9461242fb895e0ffc90a8a0713da097425d84e30f82392a165c00d05950a3e00980e704ae0bf42c1832a848b004c4a889b701ce17945358e4915f1052e51780e70296095c6d6414b82960c9c2eb42258a822aa20a5c327029606ec07382fb02bb039c3d88da282970c9c2828013106e0c24122846b001a08944e689cb13921bac7bf873509fa3f7c2b2845718fa309c35f815d116622d40a5828f1e0e229c6be8459211e1d4416f85810ab217348934225844a26f2235c327048a004c41b80e708d610943d8825d06560ba428c8aab0292272a28cc2e91b3a2a32235c0e7099a0ba4535880b116e447c28d8e4f09a63fb450042458026256c1938013048a11ac2be84cd81ce09e2235c2e91b3a25f2212c0e71b45091612289408803185c8884327864e06ec165432794660b2c00689bd0596003409a89a9044b3fcc4da4135859615f4009c1bf05e637f405c8ecb04ae10040df80e706661ec45ed8dfd015a02e4781811905e6004c10f82250bad004e08c8e95026a01640094225895e0c9c1748d57084a020429b86af04061f0c311864b152614644598a231e0e0892212c2e91aae020429b86af04061f0c31186ed095e0c9c514842b237628da200c1bf05950cc653588b6865f1604241431f8df6131c38942d981ce1e5216bcc9504990b2e07382fd1abd0a9e0738d5484f30cbc19541dd8dd61afc6fb904883b717444d540e781ce076c8f1827f037647d40ee8763041a48620eed1e3022606ec8fa80b3063e1092073c2d905ae0a9c19882cb03b63e0c3d286150ec61d043a184ed177e09e412e82b908e63ff413f90bf106e066c18e80a50c8a1a7434c840d052a) (ReplayFast.packedGroup 6 0x38c6c340478e6a0f22018c6fb191d004e00980470db61e8453387ad0eba1d045f280e7020e083c16980fd0c362f8c837874b0612324438584bd098e2c4c01883951c2e38ac71c8e3d0d4a0b9c2ae86c4808f004c07380470f4e01cc0dd8a330026011c073825705ea0524087821e829301cc090c00d1355043e05c847a808f01cc0e18046820f3dcc142404780e606ec0838047021e076c4ec410f821e1614039410f833e041c0398013001a043c4b284b112322a5c27d8beb0449043e0398107033e00340098beb160618e42c14107837e01ca048c4d10c0901ce0f9801300e61e84212407381ce355400980e70122041c0398af4820f01cc5448073008e067c00981071f1e22cc47185d7064a2b5a083c073008e2c0a039c01301ce01cc048c2571b7501ce50780130122026c12b807315a5024602381e880e702e430f8c9d033a14bc3b0404797d6004a018c54d0121004e07380310026070c6aa403180260bdc01889df002600c408782f7008e039c17a832d13b9011e018801305ee27640398013029200c417b80e709fa12c40a5825705ea146c459804706c21bf40b58179038a07e410b821103aa421c2ff8495017626e44df841d1365011e009803105ee26e4018814900e6052c00980e705ea095c17b836108e210d405c89e1008e041c4da4047817218340a3808516d203e40238452820f13f4258851b116a35f421a88b911e6131c09081071365048639a84fd0dfa22ec31680bb02ae17ac37085310ea101ce018801305ee039c0398121127501ce00981490dfa00c417b80e709fa052c039853304ae0bd4168893d128624d452f873507e217dc45a89371afa1d4435a83611d1a0642039c01305ee01cc496409181222cbc2138b408323092c08281c482f3074c746821104361b740fd862082d702cc0568165003e0ad20b2c0b30c7504160568222806300c451740478766465c37e8085008e3bd43298f430a960414396404786c202e424a811f03a6321c74680471e860f6c36a41079e0a39b411d89110495041624682b080e71bf40df8f331cbe05ac8454031946a142c0878013051a0c2427e814908e201cc09484b123da097445988b5116e2ce478388611afa095c17a833903221cd40b28ad515d610ac22b81a100621b843a882df0d861aec42b8105118a068c1d6817f03020f4c1e680a908c61f14037855e8063142c0398129096213f48f688b711663c1c0c8801305ea052412b833908e20594575845703420bdc12e8ad5085622d46be85b116720d84002810f01ce0c242fc85f102f2068c0bf8181020e1ad43a686bb1d1a231401841a18de60cbc85540318dfa20b441c84e50342092c2288ae119da381c4148031098e2b1a0d0c2551b55041e215838911921e3c16f81070796215c3e2806f14dd05e621584fd0e6a039c17a825723da22cc78388b509620d84285828d061202ec060810515c2215c16f83c90d6a3a342ff86230c9e194c3b781790342040c1d783c11829059603984fd03221cd4073801305ea052412b833923da22e447988b51afa22cc44a8b3904ba0d8423886fd021e10d431381b715a22b742fb81d90ea21ad4746824b02ca0eec0e2c01f076106de21a84fd0e6a0bd412b91ed117223cc45a8d7d10c222cc7838b39096204a41b0828d01ce0c2422a8a290bee07643a882df0d6a215c74688d1109e06dc0d184df058a0f3423185ba836f17dc39a84fd017617fc311876f0ed62e3c2aa81a10de643dc1e885ac8323052c51b417981ce0a2c14381d5202d041605e80bf109e041416285ba80e7052c0a4801306c211c437e84fd0a16043c14680e70612095c17a8d5506720b44039922114be22cc45a88b9167222547838d7d11e625f439a897312ee25bc31385f703b225c43a882df0d6a215c746884f049617fc16381650c460fec1d4876f1b5e06841d741659dc6188c2988489196d055e64382170bfe07e411a83b082970b640a4c10f146504860df8d54821f28bc087800d00260bdc4d5410f854e004e7878013021e35ec544810f1516004c0738c63021e2a1c09081490a2a055c0c8856102f214540738c63150e05242b084b70386067430180a5021a059412b86bf06560ba40ee814b0cca2f3a0c8c0e718c62a1c0a481c301720674081819118323f4a0c8c9cd152204a41708f67153a1fe421c85b1102e446c55141578026039c631810f150e04840a481c30a2a23c42b0815702f3040c60c812302c9055e28a80e718c62a1c0a481c311e215842608529081a0674052825706560ba4824892310c235f40a58d290bc21ad419a8c4114fd052e82489270fd212dc086816518321afc7c081dd179e053c33380ec8243043c00980e70242052c4b3412181ce004c0878d7b024225940a5c2f30232055a090c013021e039c6318a8702921454090856102960bcc2b881651832040c0ab416595a2026c4e44157838a04dc71b414b925e026c4af41218026043c0e180e718c62a1c05c819d0206055c60c814b022e04844b1414b8e6a070c845818711e2039c6318a871992052c4ae801b07ee44a44b041578026043c0a4814b12d1043e7878157002635ec580810f02ae039c0098c63038614540f0879b02ca05e40c889df013642245904179896e0afc37680b9033a040c0bc82f1140d05e67e88b0482cb039c63181c30a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x39c17780671f16021c5139047124e24a444d80671f16303c03982590212262c4cb8d33084e0cdc08389908213351417780670a1212d409483d91fda02ec26d81ef10fa0d74571410788820e4471c40fd9da2411a073c067012a2774043c067181e01cc28a80870136417c49289290ff63514073896e810f019c60780951f16090c0338c0f012a3e2c12c874b00e6274c49889d1020e01d4186808680cf018c03380fd0f461ea45d68a330a2a026c49881078582145404d89df020e3e04084406781fa1e8c3d48073101a490434084410d161a5403181c1191a3334262876506123e84085830702323cc4277818900ce37ac6ee8de31bce05d46da40678a1a2e5c4ca8067004a09320bac74d08c62a845a68b2d0a6a0ddc5ac415f91d6096416141078dd6057c82440fd80e603f43b283090cb2041c0a3880d03824904340868b0d2a333403181191f42087c1838bf11bce37a46f18db50b9a00bc0ee87311bd609f46e0408189de03c409c817302ea00cc04082a51c45041e031807301fa2b443d187a9020e27cc4fa893505822d9c7c0410780e603f456887a3020e2b64472896e820f01cc3d48ad681fb1ea40398ad701fa49040eb87a30f5201cc28a810713ea062c62c8194820f075c03989d301fa49040398107129903f63d4807303ae07ec07e8525024632346368d290d6a274c1038b1f13163d5c59d4207832a25ba0fdc083097201cc62681230c06096410841ef8882192c8ca406383de076408981bb007606f403141ef815a06ea0ebc185037a319a04ac1bd1ce612340dd8e83012a0764064810081c31c041714073888e2034039406b80d6006a039c44700e6130425c81ef0fea02c605c861707d501ce0fd81d7088e008405c861707d607bc091827b04ea02c421d886f037a30a48308259042e0384921926117fa08e4156885100e5038605c84470c2e0fac0f7802102461fd4089827b0502010c1a783b509e202c443781bd1ed6310c614906101c107ee05c84470c2e0fac0f7802102461fd40588101022609ec140827500860d3c1da84f110de06f47b58c431852418412c821703f603867bc82950d662144183810b1b3235940708d2e83f7310c830924300ba2ff411c82ad10a2042c70141ef8172185c822411f98d231bc3a68c5a81ff13b4275829f06fe33c206bcd6f1b061d346c0407380e636546d480d71c1903ee21383371eba13fa041c64b0882020c8ca8407077613cc204836b06da216c2d0880d0f5e1ea407d8b3501fe006a080c11f0226006a07dc7a30f52096459a80fb00360404089872521d21a6a080c11507a903fe1b082dc81f709541028de4811b3c24046809b11d1038e52989af149e247c4a5409f9472109c51d40839ab6020c1108233046e033404f864b0882038c07d8611040e126c07f88eb06d6190c2cd84f30d0a066c293836304e2090207fc4410c22126c07f849d04d20ada07fc45d0c9603fc22086110936185c286840309e6066c0ad81151e02345c2a1917f0a46128459a88ec81ff1104308849b01fe23ac13482410a5103fe1b5859b0d0a469207dc21b01660d848c240e383f6004c0418221019a192c22080e30d3a1a6c10d87a301f60b7407f881721d200ec089918481ff143429180b30326461487482830516117c37280ff04d6420c2a540fb88822032071c221019e08dc10380130a42042c220880d00260b744288d991c16038c70e40838442033c11b80cd0c9611042908255040a1a7434d87a90f5e080c74b8261080613ac27982670216080c04f81d3230a020c07d8eb48107020c24592230d561ac47ff852908fe04040ad8c988107143425085230982131404181ee84cf1104110864b013e09541198237019a126c0e9918511da099c15b42618a1a122424e848f06ca2fba12ac56f04a9002e75f88ff04c2098c005853b03ed0a865b18b6509ed0a7e6938d2509ed0906245841683e716240f941e38dfa078a11fc371028e0ecc21c8f13047e090403f423f80b208fa10ec21d0fca2ce444a85a4806b00d4476429d8a22178c879429995a210ac20a8b4a851f143c1fe424785420a7c1234287860e091a142c5890b1e091a139c28504e6108a142c42b085a2bca139c28504e63c1421a8b0c84e709cc226428595e62c2c782827284f3092c0828d85080909ce21a8421161d09b632485b884bb12640b94047895e011a12bc5591dc109562b4869a848b0cd411acd730f1d08b60c2908a844b11cc23887b88447083c0cd4063a20a018a05ac57f1f5102be05a80ae81d704640d182b101d5087e0ec810a83e7179c2a541e98a023f5a0f1c4cb0e5907866548eaf17e5077643b87be83b731d45364191837a06ec0c881d9837a47820e1c7631892130c64841bf83722f12065c0cb1cc506ee0c281bd033106de39a882a836b0f7c29341a9895e211488f41a38dba320c14540e581b203945c141a19ec6393a0c8c03b1cf1013e0278e4682f30f84177831282b309cc0d491bc803b129427c851b116e1fec4598f07108e0bb437a801d0ee1055e2d886b508d1052e35a874d1d51007625891e502560aec47e829d02b20b94307801c82932ed40da85250741043e03a90c908620fba083d05f032a249435a87fb0c1234a207ec81702462fd40ce83dd0c05039e17781291a36247a039c07301aa03746cd40739b5e) (ReplayFast.packedGroup 6 0x316c5bb883b19ed02265d18c5716ea20ec66e404b802628941888c51141d00a60ea802304ea0a0413d837109da1244249820903fa082c0048761005205a4159804b19b6331c6348291141d012e0258ce901122e9a025c49109260acc02580930e9a03d40448b9f01ba2e4a07accc118c203761488a8a812734640448bba80972e8c0448cd080930464428402980460a04276820b0ec209d40fe8009041209ec0c6837100960124014404b891e12141d1802309de07f4104804109d6117c02e801b044e028a024c491090a1cb4024804b01122eec5d18bb303de1c44580404b8922124c15984850e5a34646688cc118c2344c3a682910e222a9a024c491090a1cb46748cfb199633c45d383cb0e22296a014c02304f6336c13a8cc718d20a44248849305660a04242872d090e287a011c02304fa124c0248e7d00520b241048c9f210a251a024c4ef044613bc0248e61001101260118029006e09dc22f82c9041242345f98ca9193632bc5e680f5005e024c272882d0f8a01243a74029804609f413b8371009603740048029211a083c08f839b03962fe46748bd719ea33b4017855911ba0f1489b882c83970944009827d144a0c445e9411f841e004c846811f039605b45fb41cba11a072c0eb8cc1198a331c62a85530ba6199c29f41d78026123c2488493090a075c0b68bd483af004c793882d10863b7c76981d702da2dac62b41d799ae0a4463241cb806e117c120416d8622289208fcbf919d233c465f8bd719ea00bc333854f11ba174c29f882d18b61fc40f5804c8053008c0e5827d174600a418880ff8026289206ec4ef1cc1012e0e5802304fa13bc27684eb092639f40258203174600a45c582a10622053c0098948809713b4277802304fa124c73e81cb09d6012c5d18b8b24e60a82025c023090a123c1cf83a30ae6083c07f40238096008c1648203196a083c0ea848f090a03741d1839f01ff07740098a2504a628c206ec04b004634641648203001232d467d820f1a621564605802f06e242345f388dd105a3afc758883506860d041e28d21073634ac333811f009a3bec670816d03ad008e1648203001206341b8845b004607846548ad100262fcc5be887911be157465184ef09da083c3b08caf0e9a174c1e286c90bf632b4385865919720c840cb40238592080c00484ed091e12140118ce90026083c0ea87611a2a155c3a680ff1cb6235c75f88dd17ba423406e839e81ff094c52340dd891e121484682250745008e164837101fe2fe40118b7d10e23afc2478485040e0e7c676908d01ba2f5a103c2030012116c24784850026083c0ea8cf5040e23740ee8bd7211a0e8a07fc55d0592080c00484ed0026083c0ea80ff0ec21354231874d0ba6090c8468bc111ba20cc3e982570bf60f143338bff0736300a121c48f090a0e8c1cf822583ba08861578a4681ff0b2401e818d06e213ac22d845f0026083c10181d5044242341039073044a0e6c07f824180ba1d3a07fc009091e124407f82338b362ca207fc6590d0234d407f8be8844b13b4275845d08b6123c242839d052a17a433d85270532348a110c01308b6123c24283a3073e0774103ca3f04a629a20fdc1ef079634643a68ce883df2e9c3a68bba811315641e5808883bb19f42da8b28823f346469885591a62199c5f380ff8ba613bc46e88330fa617ec08f8fc901fd06360c68443088a13bc275845d091e12442498485002602e41f4861f0c3a48ec08c827b050209d40f783a30e5a01340ee41ef8922124c2c785b703bb0acc3dd885119c5063627583e3041e0f92097c707025e166a09dc13b018a06320ebcc2117da118c61541c382322fea035c493091e117c03541ab815e06aa09fc13f03b106ae73d8198807700cc01d8170834b23b47ed801a832b12c47b1833a83171e4437c84c320ba37c4397418985763e420bac33f1c8d04c632687ec821b1e4c879410b9eee0c5a084c12905de0c5c41f886310ce138478387fb1f0a1db2033c13100cd041e3a3829c820b427c11240f78f3e070a073c41b06f1038e0638104813b12d41a24095816603da046c0130b81021e19b888d113e415c27f406780ce136c26c860480cf142437a84831c910156073808700ce303c02a80730a2a255c4a6809b011a2552043c067181e3e2c0428055012a01cc0438f09137a26c44d78ffd08e60d446ba89b4811b130c2d9408785de038c04e805500ce3e2c04a8c0f00e6145404684c3010e2f8c528408d81820bbc0468e65149e3a4452d40e380ce303c7c58085012a01cc28a84411ab6149c251810705de04a40468d6f1afe038c18880dd18fd038e3b2891f01c6109c52d410780ce1104293848900aa0254325840309e233544de409d80ce02540398515013a26cc531809b14a902760338f8b00aa0254261809d1366285c7458a4a813b3d3c532405580ce3e2c02a8d5b144e027407382ef06f628aa073c067012a26aa04ec05500ce3e2c51384c31ab6303c039809d00ce025403989b0813b25bc1778a55010f12d4094837306ba030437481aa80ab019c043909908823e2c03980550972313c5fa81231f6a40ec12d819b001e027412c8134810f039c0338f8b010e289c6078073021a041c240847708fa2bb444082ef15ae0cdc21383831106221459c88610b620694426817d09be040c7a583ce820f)) (q (ReplayFast.packedGroup 6 0x420c2c7875f004a1be410b803d004e00b491d804900c22c5c51d82212022290a030c793077a35ac1888d6e8093383c6dc92731ac100b609b81331d8e006a001c5110a8a1d1c0838e7109e607cc0018216800301040128793005a01841948049000225fa030c0410f261be4261872f04fa1e4c016804d042613b411c8780809b01040128793098601340da807c809b0184108804d0f26130c37c923f00820194086827f1c9901f63658c9280d71be44a48a39147a0dcc7aa89ac809b018410887930eb208dc0268c0f010a1e4c09a404d8eb2130c37c87930e5e2a940264061808201841408e4c80c3018426186f90f261cbc020810d1aba176c7a1406184fa0102026c239021901262f385db042501063bd804900821c9c03e804900821c9c0128793098613c4293804d183e0fcc18e82e90f26130c29384f509da012402087270ee600942888305060201ac6499091036a48ec841814500c2021409a406b810a251c03583bd01ae2bf45658a8b04a63f1a035c085162e01aa03ec0250f261e040868f0d12fe08e4109404d985e3fe432a9197089d01263bd8041183e0214026879309861be4024923f0ee60fcc4a38323113201ae06b8aba809b1c9c60f87930092159c26186f9247e094402082b90ee6009405084f109ea0fcc293871f009a1dec025844f0caa0e643c282e9128e0ef406b8acb13be2f847de404d8f26130c2938025060a0524617844f045e0fa472b80b6809702e41f44049983e1c9c1288041057200943c986f909863fe42e182e9063608ac6ae858d060a13d4273877d07e6149c0938163089e48ec0818045808a251c02580491355012e7de8ac080933dc45134045939e2ac44b58373155901063938793154a028401287270b7a16dc3c98ff91ce208e460f84c30ee639a4649821304de3bf2012cd2d0f26130c4018b99181e148437c870b0a22062c6f88f410e4e13b43a3827f1e8639342bb8041008a021432c80ad004a01240e68d46809301f46d940458082130c3c98b990df23d040c588031be21c9c13f8e4d04fa13b42908511015a00946d340418f26200c6f884c317321be47a08727031609fc72680a50d6a34b40398471081a148402085eb008a01244d88bb11369012628b889101822952022c9af0182292a020c793100637c437c8f410e8a1c9c36e8748807f04fc0dd402b824648ea014c775060a1cfc28887610bd648343118dc918e6124437f8703018613dc30c85de801713bc004c05b1cf5000601f80290e96002c022845b1bea11742488493090a004c02080010f8e0f6c10286170c3a00241cb802b050209d4396804b01ba0acc024404b89de117c02e859500360a244a7816721ae1eec67f8d231972338c18882728013002c00082050012116c6fa845d0c3a0f6c3e3804109de123c24283a51042163c91d8491092609d4159804a8003002c22d8df50172002c00980290e96116c6fa857509d61244242835907ce21cc221802b05021cb43dd8089009a0002015c00b08b600aa020c00b008a116c6fa857509de117c1058209008207f41ac839300d608a41138b290512079a035c4ef011608bc144806a8117123c24882328113117422d86e71a7501363a68d34805300a4005845b050200aa020c45b1bea13ac105820907cd00fe005845b1bea13bc13d923a805737d4277923a8053002c22d8df509da2152011c0131f7d002e0118281005200ac005803f11ce28d201fc013144a01041b8818d004609ec14080290056002c01f85eb06220c3c6748ce50ab2013410b81fb03de1754045823717ad01060c6802304f60a04015800b007e004c0208a47009b0c440c98c1a8083291c1888ce900822e9a01fcccb19a233843a6803f0012080c5d180418796297201fcb2705c900ae011828104f613b43a58761040a083c004802b19962e8c0478ec905c900ae276802304ea0a043b0845d1caa09ec015849109260acc009803f0b6e012201fc013092212143968048805713b401182810ec2117472a848f090a163c026400b804609d413d8491092602245e482b3001608c4004400b8922124c011827b04ea0224159828d00520754140818d06e2002c01f8ce119b632f4352815b04c620847668cdd105e3c82005ccb51952326c65786a50aba083c0058263173621c4766808f00560d0441783c703ee32e465685cb039100fe011827504f6022402080d919ea083c0f6849109260acc5e484ef09d6117c11e80a3007e047a06cc28d008203d4663820f03da124424982b3179213bc275845f047a028c01f80d881eb0c440058ece811300a4009802304f603d40048089041e33d4657816d19b503d601481d50026008c13a827b0082081467a8caf19b6331c18880f5052631a207ac45d08be2cda044c029004609d4140827b0082123c2488493090a022407a8ba3193e056c60880d517a9056e2478485074601740ad8c1681eb008c020827b050209d40148089091e121407a804d00263044289816d023d03665b980d917a1047e5bb80d917ad03d6011804104f60a0413a802901122e6c07a8c110a262f340698b7081eb00a401182750502010413d8089091e1214026c3a302320132044c01309221214044872d0092037624884850e5a116c6708a2d146a024e35f8a32811307b410b8821009607b41248119129d012e044804b174e) (ReplayFast.packedGroup 6 0x73c1728ceb03fe08246ff422595b6000456b422380022b8c32a81710811047e21789d680fb28c479689ab146210d4129811f05d2049c51882bb025601f40818185033504ce0c2813284431c64209901e843f140c5d440878a06021a005c4e9001506b625281ac80271d94009421586e2114a109c37106ad08461b88352841f0e94513420d873a289a103c39f144d081621b8a26840710fc51341fd868e289a0fdc34b144d07e62df8a2683ef0d2451341f38b6e289a0f7c38f144d01e603c8a2680f701ec51341ed86d2289a0f5c367144d079e2638a2683cb0fb402441e3867612c409582bb100107866718cb9062233fa0eec48f1c81022627883b90111075e2798f3c839b112451341898c3e06220e5c443144d072628a8adb042a27840088b02838f10f451341c3817202ba0e0c4c9144d06d61b688a0835b13e482841ab888a289a0c6c68b0131062e04f900483131cfc3b04177a0e2289a0b9c1192476005435784ef03a6023c00d417186ca289a075c30105aa04e40f284cb0e0a03aa0b6c4c1144d020e5b08a268103137c26790591ca1012e1b08b4e8033020c00c804b04b2084a009c0130101000e0098002800f004c003406b802601aa014c01300510416009810482d7004c2254169802630d20b2c01314e5058e009867082b7004c6e4414580260d32008c013002104f600981c6822b004c55840f980262aca067c0130f7503360098ab8818f004c557409f80261ed204cc0130f6d025600987b8810b004c4e7407f80260c1a024c013157900f60098aba8033096400c84410096222200cc0130ad2012c29084410a1a09643258083042e00f4024845f00323eec1b284c11cd6021460882868033020c32582590882417400c81450491006602582590106085c3258441007a012482e8521019e004c0c38019002e15a42e28285020204f4183404b8132004c220804b0d0a19d48ca852d01061a2410881930c2a033403f81ad21321484293905d091a0254744828b048e0c1a04cc44100961a1433a9195018e033410785270912100c2798101033501fe220804b0d0a4174788868901060a141fc404b80fe34e40098007144e14842208073009603e42138adb00aa027a042c1650936128203fc0130882021401981150cee0264003807e8133004c04281150cee02647dd411582b6021622080730c22045484c8d07010a11042628526822b004c308844100e619dc0b18037000e01fc7dd8d071fee01641dd81151d6901fe03f90b506da10220b1c68d010608420adc20d22fd012e009804a8293004c4e782c11261051665885430b1e15a42a5413f8f163c5a09ac5a704a612cc03a82c1052e207c3a688868267066c093c0a5015a02cc53e80bb00ad047e0c49042822f1bf4167814105fe05ac0f282b102bd03de36d80f68183123c2758d05018232b2088c7610d361ccc86a410d81aa2e3a068c78d01a1041e35f80479b3a12bc27e804706162382022c185166a011202bc18500ad030e05680c303f239d207ac6b5048903c617783e1062d0376174803e81b304cc088817681af04a45ad40c18456101205bc3b71d5502be6f7819c81471c1418082cd1c29028600987b28133001c2f640918f521e7457b87910f3a2c143ce89df0f3a02442388aee8123129427c91751515023e09b805b02ed022e0198c5c81130f0c2a54081a0522aea03ec4b10e7900ee16a81e2804f232c269809080133e4c3c340078232001c0e0877b032e3e840784007804e40840e0807d0a2a04645478805098a001c0e080090a563a6c5184009838200241068bc480131dec26281c1000e14ac03e880d0a1a332400481191de62f147d08ccf17862a3c88184ef030e03c40ff86d30076329402e825c8077093c2c8849902e60a3c250838d089d00260e0822b199204645e28ccf178600244d38c5f18090026262825c800f001c08c81c1098a14340ce81971956329c0b8803b0011001e003807d07ea0704262877b0a1a046477980811789009e3bd81191f42087a003c1c100fa3bdc1fa880d181e1a0401384c50a1a04647798bc509de38cc0b9800705ad01f60e08ef3178a0b6c67c84f500761262035c7610eba3f843dc406584963adc00d4061815e06ac08b819c809b1e44617404b962e0154829404586c20112024c24b180101160c28a10808304e408c8f3680630464818402d859a070a013c80d0d2a303a012c9df001a2c02001ca45157100066bd87931006000402080250df2000c36e802d1e8600c4390827f0142393404c86510172009a018c7931006130c5cc8c0f0002094401286f90e5e1d6418f80310b1a3574174844f09ce13d4816923b024e040c022806b128e0aec4d48a1706e6284a022c6f9008900b63a380a080071e4c40184c30002010401286f9244e19543c2810d04561d1c3be857b1e85000602080010d9e1b747a24001809a0004109821b0f26130c2938041004a1be43c2810d0e8e08c411b80b900061c847a180278af6166a001c10d09e200943c986f909860aac3978ffb1ce2163461640018f26130c02086f9000209f43974001808215cc3c98ff90e420004261852707e6013401286df0d9e000c2a58d5d0b12163418f84f10fea009c11b840b0096113a013c0410e421e4c2b986cf098635ec02683f300020a04001854b063e35742c484f50a22))) (q (q (ReplayFast.packedGroup 6 0x132c0cf80030592009c53f8a830856238c25288b71fc600bc25086e90df22e847bf8a8c805f0d6c8098170804f046426582db0dfa068c72683c306c201b4517801d000a023c7a984a10a960d6c0b884ad219210c445b8fe3070a16747ee802701c6006a013c1d3004e181c84390390131009e10d890b0431007608c84cb0172013c91d8a8f1c9a04e437e9031078613bc034800b1ea600e430e80ae800700bc00e80031a1626ac0018a2f146a2f8c78d8a31086a009c51b4003803a000c25f8fa31469000e00e8119145e000c02b82eb05ca214c03e8aed094a393c8ad8081116622d40be817f167221840cd923b1ed2029456b81750c9901f6175801d145e0034779817d22b628b202bc01d1e3a26aa017c01d145e0a3408c802f24763c740be804f00fa12fc7ac86b500ad01f6517807d05d609948ad8aec80fb1d2c4ee8e1f0121013e08c923b030e02e4002847109960b6c0b986af093e1bdc37d81d303aa3cdc30e8eb50386084c03c402f800600740a38a2f009e1d3403e84711a16024c56889d31c9e232411a82eb116600bc8ad8b3902fe04c47b44093803a132c001874d145e0a3447185f7116622d45188f070b6223646118af113c22e8411a84ff12da0cd40fc81cf15cd01f65178003009e1d3402bc1a91465013e5148a2f09fa007421588e3116622d445c8b391e0e21846be88f31846013c38584711a16015c3a884e109ba1cdc39c8e51079a275c4f08337067a129446c8a3104a6032c58c8579115623342d64057803a013c16d8d0b08e228b400e84cb145e238c4598f07184622e447988b510c22ce421584fd000612944d58a3701023da446c86f907a603540a58a30809f013c0498a2f11c622d46be88b3167210ac27e801d03521d4410f84e1014a39440df89dc809f28bc47188b51afa2184215801d023213f402786b503521d4457684dd17964152027c01d1f1a28b200ec01d128d00a60c284f1166a030c02b8ec3017603240898a950c6d007600e8a2f09fa0aec095807d0e1a0cec45988b51e0e35f4611802903f2079c51b879104da201c12c86490d321ad447a4029945e007415d812b09621c340f1807d0cb20654081833b1166211c45b888f14660a3438586ed03521c6435a86bd02d6097c05a829a803b28d45178003003a28c403e843505ca215c014897d020a1bd417689731902129427c8e4f12f246ec8d988b50db6189431484dd0e661cec43087cf0ec223144b785eb1e3d00a6517807d1462094c21a8f1b12f212bc15e892110d622dc498888f030a448c014401d80060b9442b894717c63d4451782bb025612c43868177012e393c00e900d009e22cc45b8b03108e223c3768220812f28bc2588af102b22bb2046c8c9035a1ad419a8eec809f12940d0404d8d6a0232001c003009a046c0018a2f009e025c51883d7095e0af40ed4097945e013c001809712f62f8c09f897912fa0af41768ae8812f013c00183d7145e01340278185000612bc88f81a9116622dc35a82591e0e223c0918c4b18461c640cd85ab12fa167491d8b7f0b3e19240c0404f945e23f403e84b102560aec0268003030a1c342d5804f08e2048c625819b08de1ad4052833503fa025c5808ad709fa0cec1e4842b1e71025e517812b05761c342d587c1035222dc4718ad8809f16ac5178be3027e2c0c3e088b711c6410c56d840d03fa02c2026c9ab009e013451786970a7a25e2048c9dd0352277a027c003009a28bc7e78a33012e26aa026c4710007000c15d804d009e0ba48108946809f28bc0268003057a0aec15c8a331a1602444b984a509f20c545188be30c82013a048ca2f009a000c15d8d0b12e6129427c831514622f8c182804f92f647944be404d800628b451784f9009a0c5417589aa809b0aec4a38a31145e0af4252828d009e23645d0804d23ca28da027c2bd1465013651784f9094a0a345d0807f1c4e0c54518809101e5000e1468a2f0006013402784a52332277c06f8ba11e5d037e51784f91ea207fa027c9d715de05e429e8af11e362bb2026c003145e07c4026897315de01f447e8f5115e1013651784a51e5e2dbc0ed82ed146201345178e4f116e1fec44788b510c222cc2528457030a1414582897b0b3e3d34095900d0e1a2e245728b0101be040c53a86ed1a9a407c91d855106be1ae4231804f15b101367a88a368007077c0018a2d145e13f41ba8a311e5e0bb4026897d1e9a375c4bc404d85da28c45178ff314663d3451b4003851a28bc10484a51e5e46641748ba1126201f47f98649009a000a104ca2f12e61a5c4eb41df945e13f40f883751462077c4eb8f9f02f22bb446c8af083bf0a3451784a51e5e393c8cc8ba1116e236444781df13b907fe1ba8a3083e306e481082e91e5e3b641168ad083a3096451841cf840605c41064181976e1a6a085c2530576051c0cf82eb0e2a41047e3831709a6137c431886510922ce40e8886107b202ec05f813d15f22bd456f8f1b0caa05c457b90ed08162b4c8f88d4a817f0bac12982bb062e218c59c83d9017e02ec43387fb10ca21840e888490e2a06040bf84df09a605f47e39041033e0a340e78fcd021612ac03880db01a607c411280b903963684111807e83e30f4c1e785592311073e08181970336029491d8225085a460c1e983cf0ab217bc01787c50f9a20b442b881b03e2) (ReplayFast.packedGroup 6 0x72c041401d9466005c3a586590142001437587350582094c486891f105600740de8a2f09fa10d40838e351e2a1ad43168a2b16a22a0c012c5ab189500760028147027a05b429381cb038e274c1d589d4802f005c00e80cd010a012411680c7075617dc08a8185199e319c09d80f905d207a200ec0170e961964050801d004a27840c2822d18ce2b6c8a58af0804b001416084b704a641343758025005a02e41168039033900b64e981b114fd00966e885f7085a37ec64b8d1f0416080405380a90b4637141518dc6803b0014129801709ae2774581882b030a08b46678a8915ae0d840a08dcb035e03145714017802e014c5194017800a1d2c32c80a1019a012400b80c7003a28bc5c387d91986045200ec005019a12dc024874b0cb2028427e84351c8637cc78a88b3116a22dc0b18f071afa223c7f187fb040a44f48c78164802f026c00287351c8622d46be85b111663c1c27e874b077e17dc6fd87510d6a005c066801d153e059200bd05f1465005632c874b01fe001c00a8025145e033c7cf8ad70852005c6f9839908a1005e0128017000a051c09e4025802a001c07f802515ae00cc0294025802a145404d8a32802b005c4d5400781fe005c0028147004a27740a4803504a600b405c8031002a066c2798187005e169c03a84330ce6001c47b402f82da072c1f2802f03f6006a018c005028e052401b402d84a600144ee81470cb21d2c067813d00723cfc6e8402581fe19640168053004a094c01840258e96033c012908a8063001409487d900ea00c201ac5f7006a28a201cc005058200de0818d670246275a01ac0b9000a03fc1608017006a014c0ce81031ace047a01ac00501fe02e416085eb002e051c016813d1d2e275409a81cb22220fac91d81fd0206359c4eb4033802e28a44d5802d800a005c0a3813d000a04a407f8253005a01d424b8031843a08fc571402d82da072c0168193031e00c41f284eb20da00cc3828511040e00d42504033a0da07b40804031805a040c28881fd008607dc0178031091e07ac7ad80b7020100c62888031076e0f9c2f5803309ee1ccc5198b91145900ce22e84ed225d00c63828511034900be0fb87050a22050c0f684e709421174897402d8e0a144400a80b903360b247f7818703f6006c476807c804f08fc08a402589ea426a00ec1032236048c07c40178e0a19643a5800506060e9c01f815b017628bc067862309623f7c0fa88b909e223cc00b825104a62d443ed8115232e103c0634017860600fc5178435074e08ec3118005024e19bc2f5822f042d003e4b6841f1bbe0c346e7400b83ce07e416790f8800f1ffc4458478800b251c0028007145d00263118008800b145407f8003141e251c5958947003a009437e82d5099603fc013851500f2432445f87eb0862003c005805f00b2005c03680050232016c27582c9014a03b4128825303c228c491d8e1900ad009e4a3801d00960464017802700f63ad2013c02508e2145447188b71fc610ac16a806d01fe014401684a713ae1b6c013402f804a28a437e8139099601b428a806102ce066c75a82c91c9a374c274807b0072103425084ad219202bc1ad88b70c3e3f8c1c2859d1fba06343458c6b042900b62568e77066e1ad41c3859d0075009602783610232009403c807b20d50096017806b008e013c59580311c9e22d42d882cd023200940288037006600e4016815d015e01a2012c515005e01ac023804f165600c472788b31e0e00940b782cd023204e407f805d0102027c04682b50dd2013408380fc811b017c00780311c9e22d42d88861004a001404682c900b60aa4070408d8062029405c806904220cdc07d8e2881030174051804e80d700bc027806d01fe14541668f6f178a070405290c9086222fc3f580ed04a2062c5f890050ef20512023c04f1f4e046c0028f8d0d6a12fc4848baf08b600bc027813901fe011c02d838b0941011e01287051202277402389e0809b07944f0402f8702013c09c806d01fe14542528e4f116622dc7f1808d16562774026816f010210ac371812d18122c0c4b68783023a2b8c31180bb005e0774583840b1ea613c444b806a809b0464026408d9e3a0464090804d8a2a393c45f87eb00da03fc0ce8197014a00cc05c8e7b00f210c40768253146228a47a8804d1ced013e28a804f01fd00764a3801d0a2a03fc0018a0f22da06e448089aa810306e408c80690c3e217407a81c280d32b5c00689d2808302e4046403195da00344eb401d928e007401884fb0a2a01a407f401d928e0074018c4cb0a2a342c0188080803b251c020851501fe000c00e8a7e811f04f40cb408b88e228b2040c0850006270203ec1ed0941009e5178a3509fa01a40138bd9009d01a616d81190996000c8188f3701b2127c09b86af169e074c726801b00d2038c5404069800628bc4c0862b1519009e0b0804f004e28bc00e82db08e2046400284cb0dfa0d8402b8e4d05920f0c250808f00d207ac0f78fdd01d6057c04c40698dfa132c2508a2f21920dbc45a90830b2616642d8803b025e1ad4174896d159e13fc56e405780da02945a7807900b643242188bb7117e33b466987eb0c8d009e517801d000a132c0138033015a013c37e83610116006c03c805f00b613ac0ee84050c9602aa027c003141d009e0368a2f146a00742388119000a)) (q (ReplayFast.packedGroup 6 0x55a006c005135600040a3813d000e000c50786fd001a28dc1808ccf059e33240e2400d800a00045178e43116a16c44598f07167203fc12984b1001201d4038806f000e03c44c082ef125604740a78a2b1c223fb448986230c52189405d80bd02e21bbc26990ed2056022c233833d145100060038005001201d40f38003141e01b407f8001146e015451880631356407451581c702e2200c103820f0ace1c8c38e81f306c23a3404482788013000c50780091eea03fc0048007000228dc02a8a3104a6000c5078005135605a4084901d057228ac0458cdf095628d42808fd5001a02cc59a8e8d02fa1ad47f688090b6235f42328751066a17dc0eb8a28801b03fc0048007000228dc02a8a311356407451580050006283c261825301c60d840b4850d0dfa051c476801b003e44a41b681b51452128403b842d038e0302004c003141e001407f8007028e28bc258800914622f8c51a84fd1fbe22cc1b0800d027a26ac2af81031a1200846048a37113a1e0c515862301c6333c032400d800e00245188003022e283a004c005145e000c50780ff04a62d4c05d901901fe094c0028a2f086a390c45f87eb01da029445b87fb0962051c09e89ab033a04a4092400381fe0024003800500060aec02a80010f52018c00c801d13c240545734009800e0024238800d1356001c07f8003000228c40028d53037a094c58290370d8e38840e38ae4801b001c07f800300020024518800504a606dc4f08af1000a12ac00182bb03b2040c5c487fb10ce037418b40098012000c07f4009946200140cf828d000e00045d080bf00923e3c0d3888d11de045400481c702e2416c01e801302f630f426984df01763a1420480c70c4604348c14009800a02fc0cf828d000e00045d08049034e04547c787f700fe04ac25a843301ae3d9c0338d370572040c1ad80f7206a00f400980f902f630f426f80bb010e3a140634007800a03fc003801500061454004810b1461002600280ff002a000c003800d0022005c0398019004a039c5674007800a03fc00682c1000e005c0078023151627047a8873f10da28c45178253086a390c63b88b705d2223c3fd813302062e7435a87610bd6186c30580092419008e07f800300c603fc001800f002e34444ef400f800a03fc00682c1002e003c00a80030dda018c0398019004a274c4ea8c1300ea275c62286b5013900560038a0e801f003407f874b000a0b0425b8007002e28c400789c1030a094c00a81d9145e033c63b82e92476049c53f8e4d2316032a00ac00501fe001c00682c10206359c7e9400f9462001407f800d2112000c129816d13560b040dd81bd03b202942948103081a05543fe87fb0fd2219c07481b3062d003600380ff002e2a24001800d03222772006c0ff000e2a2400680ff000a001c54482bb0006005c00c8ae3202a0092006ca31000614540858004800f28cc00380ff002e0014160800f14623d4400a8a2f00463e7c0068ad909f614e42b54023800a051c07f8045002a005c0078a311ea2277c01c814509ea023a010c4f3011d005600b800f19ce28c2007c017001e427402289ab001e005c39f917718d6188c0028a2f08ea28aa007c0ff001e00141608007008a005c56c89df0136004474084fb0ad6040c5e18144801f005400b4007801e28bc0398a31002e03440038a34801f145407f8005008a005c0a3813d005e008c00a8a310356009c01089dd15c60964007402181fe00bc0d58f9f00720082011c045005e005c0158029116e223c3fd80b9017600bc28a8005028e04f407f8017033a040c016806d01b6034c69e8d931b22008c0c4861f00821ad476b8b9d03fa2bb2016c0ff000a12c4016402f8a2a00140a3813d01fe12c403a90c9116e1fec05c819d020600b60a88153058204a44ee402b8a2a00140a38045027a00b403a8431219222fc01587eb1f6100b628a8005028e011409e8017005202e4015c8b70ff6223c4598b3901fe001400b819d0332040c0be8a7913ba277c5ce86b5031100a600284b114da410c518841f1ea2141a013c17122b900963cb801c802f005c07f401d839a020a00bca33000a28dc00b8a2f00aa28c4129891f1356005c5178005146e01545188253209a3dd45074017946e28cc0028cef1356001416085150006005c00e865904a631dc04a82e90dd600142588e43116e223c7c386b5121a009421a8005096201145458a830eba13e4014401d94620614375800519de0b0428a80030962005c12c801d0c2a011459a802702ee2a0c22b8e4f116622dc783888f1f0e336435a86b90d8216743b081110e6613c410181ab20ea1dac0618a8114fe0ba42bc87cb1d8618bc3518bab01de060c4544027800a12c4864843100ea043c45b888f1fc61fec7c3918f02a2118c541401d946a005e0138045002e03fc00e8a2f0006009c51981d1000a0b040c2833b116e223c4598f0709621d2c04f8a31151a041c375908f1f0e2a0c66c86230d6a048c0158c1d1719009e00b80ff003a28bc0268a310e96027c5198005145e051c6ce82e904b204f46f6401d81fe005c5188005028e018c03980550391005e3a586590142005c00e8049019a00140178a2f037a021474080c7005a330c013402f800a033425b874b09fa390c45988b5116e3c1c6be888f227a1ad40b2814d0049007600e8a36805b) (q (ReplayFast.packedGroup 1 0xc0228a0e800300140008a2f0962001c004807503ce000c50780ff135604a40068a3117c607e40058a3502d213f47ef80e516f222d40458ee9029e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30719 : (runProg 6 (evenMask 217) (s30719,get4 s30719 0) p30719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h64 h78 h84 h87 h90 h93 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4269 u20 20) u29 29) u84 84) u93 93)
  have u81 := (R (R (R (R Z4270 u20 20) u29 29) u84 84) u93 93)
  have u33 := (R (R (R (R Z4271 u20 20) u29 29) u84 84) u93 93)
  have u97 := (R (R (R (R Z4272 u20 20) u29 29) u84 84) u93 93)
  have u86 := (R (R (R (R (R Z5316 u20 20) u22 22) u29 29) u84 84) u93 93)
  have u94 := (R u90 (R u86 (R u78 Z1562 78) 86) 90)
  have good : Claims4 f s30719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1125 86),Z5301,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2038,Z6212,Z2038,Z2038⟩,⟨(R Z2760 u22 22),(R (R Z7460 u64 64) u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3651,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1353 90),(R (R Z5656 u29 29) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2224 43),Z6424,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2874⟩,⟨⟨Z455,Z3848,Z455,Z455⟩,⟨(R u87 Z1616 87),(R (R Z5750 u29 29) u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2335 45),(R (R Z6599 u64 64) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u45 Z633 45),Z5023,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1858,Z6012,Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R Z6880 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1177 87),(R (R Z5361 u20 20) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2059 8),(R Z6266 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2781,(R Z7765 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,Z5696,Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z6456,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2892⟩,⟨⟨(R u78 Z503 78),Z3881,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1661,Z5794,Z1661,Z1661⟩,⟨Z2479,Z6666,Z2479,Z2479⟩,Z3093⟩,⟨⟨Z738,Z5053,Z738,Z738⟩,⟨Z1886,Z6060,Z1886,Z1886⟩,⟨Z2636,Z7010,Z2636,Z2636⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1193 87),(R (R Z5377 u20 20) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨Z2818,(R Z7848 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z309 8),Z3765,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1432,(R (R Z5718 u29 29) u93 93),Z1432,Z1432⟩,⟨(R u107 Z2273 107),Z6506,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2960⟩,⟨⟨(R u107 Z557 107),Z4935,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1754 u33 33),Z5828,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2507 113),(R Z6730 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u78 Z816 78),(R (R Z5247 u29 29) u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1949,Z6102,Z1949,Z1949⟩,⟨(R Z2676 u84 84),(R Z7299 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1275 u17 17) u26 26) u29 29),(R (R Z5398 u20 20) u84 84),(R (R (R Z1275 u17 17) u26 26) u29 29),(R (R (R Z1275 u17 17) u26 26) u29 29)⟩,⟨Z2155,Z6374,Z2155,Z2155⟩,Z2847⟩,⟨⟨(R u8 Z366 8),Z3817,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R Z5734 u29 29) u93 93),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2311 45),Z6562,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u90 Z2990 90)⟩,⟨⟨Z596,Z4995,Z596,Z596⟩,⟨(R u43 Z1802 43),Z5871,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),(R Z6828 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R (R Z962 u17 17) u23 23),(R (R Z5267 u29 29) u93 93),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1988,Z6152,Z1988,Z1988⟩,⟨(R u113 Z2714 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1133 86),Z5309,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2047,Z6220,Z2047,Z2047⟩,⟨Z2768,(R (R Z7604 u64 64) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z194,Z3656,Z194,Z194⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5660 u29 29) u93 93),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2228 107),Z6432,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2879⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3860,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1625,Z5757,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6616,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3047⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5032,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1866,Z6032,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z6900 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1181 87),(R (R (R (R Z5365 u20 20) u29 29) u84 84) u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2063,(R Z6284 u16 16),Z2063,Z2063⟩,⟨Z2792,(R (R Z7781 u64 64) u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u8 Z260 8),Z3719,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1398,Z5706,Z1398,Z1398⟩,⟨(R u43 Z2245 43),Z6466,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2916⟩,⟨⟨(R u43 Z519 43),Z3885,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1671,Z5798,Z1671,Z1671⟩,⟨(R Z2483 u110 110),Z6680,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3100⟩,⟨⟨(R Z749 u16 16),(R (R Z5196 u20 20) u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1890,(R Z6068 u94 94),Z1890,Z1890⟩,⟨(R Z2650 u20 20),Z7108,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3307⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R u87 Z1197 87),(R (R Z5382 u20 20) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2092,Z6344,Z2092,Z2092⟩,(R u87 Z2822 87)⟩,⟨⟨(R u87 Z343 87),Z3773,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z5722 u29 29) u93 93),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2277 107),Z6524,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z2972 u26 26)⟩,⟨⟨Z567,(R (R Z4942 u20 20) u84 84),Z567,Z567⟩,⟨Z1769,Z5837,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6747 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3153 u93 93)⟩,⟨⟨Z883,Z5252,Z883,Z883⟩,⟨Z1959,Z6118,Z1959,Z1959⟩,⟨(R Z2680 u84 84),(R Z7333 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1284 90),(R (R Z5404 u20 20) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,Z2856⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3823,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1572,(R (R Z5738 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R Z6574 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2999⟩,⟨⟨Z605,Z5001,Z605,Z605⟩,⟨(R u107 Z1819 107),Z5964,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3229⟩,⟨⟨Z982,Z5279,Z982,Z982⟩,⟨(R Z1994 u110 110),(R Z6166 u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2731,(R Z7374 u16 16),Z2731,Z2731⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 Z1142 86) u94 94),(R (R Z5353 u20 20) u84 84),(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z2051,(R Z6242 u16 16),Z2051,Z2051⟩,⟨(R u86 Z2773 86),(R Z7654 u94 94),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3675,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1362,Z5679,Z1362,Z1362⟩,⟨(R u107 Z2233 107),Z6440,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2883⟩,⟨⟨(R u90 Z488 90),Z3864,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1636,Z5770,Z1636,Z1636⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6628 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3067⟩,⟨⟨(R u78 Z699 78),Z5039,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1875,Z6044,Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R Z6926 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3295⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1185 87),(R (R (R (R Z5369 u20 20) u29 29) u84 84) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2067 8),Z6296,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2809 u23 23),(R (R Z7795 u64 64) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u86 Z283 86),Z3756,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1409,(R (R Z5710 u29 29) u93 93),Z1409,Z1409⟩,⟨(R u43 Z2249 43),Z6480,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z531 43),(R (R Z4926 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1675 u94 94),Z5812,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2490 49),Z6694,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3104⟩,⟨⟨Z773,(R (R Z5200 u20 20) u84 84),Z773,Z773⟩,⟨(R u45 Z1904 45),Z6080,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2654 u20 20),(R (R Z7144 u64 64) u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R (R Z5388 u20 20) u84 84),Z1201,Z1201⟩,⟨(R Z2099 u72 72),Z6354,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z348 u72 72),Z3795,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1445,(R (R Z5726 u29 29) u93 93),Z1445,Z1445⟩,⟨(R u45 Z2300 45),Z6542,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2978⟩,⟨⟨(R Z586 u16 16),(R (R Z4947 u20 20) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1778 u97 97),Z5852,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2524 49),(R Z6771 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R Z908 u17 17) u22 22) u26 26),(R (R Z5259 u29 29) u93 93),(R (R (R Z908 u17 17) u22 22) u26 26),(R (R (R Z908 u17 17) u22 22) u26 26)⟩,⟨Z1966,Z6126,Z1966,Z1966⟩,⟨(R u49 Z2687 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3632,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1336 90),(R (R Z5412 u20 20) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2204 u110 110),Z6402,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3828,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1591,(R (R Z5742 u29 29) u93 93),Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R Z6582 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u43 Z3015 43)⟩,⟨⟨Z612,(R (R Z5005 u29 29) u93 93),Z612,Z612⟩,⟨Z1837,Z5982,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6857,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),Z5288,(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29)⟩,⟨Z2017,Z6184,Z2017,Z2017⟩,⟨Z2742,(R Z7383 u16 16),Z2742,Z2742⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u86 Z1146 86) u94 94),(R (R Z5357 u20 20) u84 84),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨Z2055,(R Z6256 u16 16),Z2055,Z2055⟩,⟨Z2777,(R Z7737 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1383,Z5686,Z1383,Z1383⟩,⟨(R u107 Z2237 107),(R Z6448 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2888⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3874,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5789,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6646,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z5046,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1881,Z6052,Z1881,Z1881⟩,⟨(R u113 Z2617 113),Z6993,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1189 87),(R (R Z5373 u20 20) u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2077,Z6312,Z2077,Z2077⟩,⟨(R Z2813 u23 23),(R Z7822 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z3761,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1413,(R (R Z5714 u29 29) u93 93),Z1413,Z1413⟩,⟨(R u107 Z2269 107),(R Z6490 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2949⟩,⟨⟨(R u107 Z548 107),Z4931,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1743,Z5819,Z1743,Z1743⟩,⟨(R u49 Z2496 49),(R Z6708 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u78 Z804 78),(R (R Z5204 u20 20) u84 84),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u109 Z1930 109),Z6092,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2665,(R Z7237 u64 64),Z2665,Z2665⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 (R u86 Z1231 86) 87),(R (R Z5393 u20 20) u84 84),(R u87 (R u86 Z1231 86) 87),(R u87 (R u86 Z1231 86) 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6364,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2840⟩,⟨⟨(R u8 Z359 8),Z3811,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1452 90),(R (R Z5730 u29 29) u93 93),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2307 45),Z6552,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2984⟩,⟨⟨(R Z590 u16 16),(R (R Z4951 u20 20) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1782 u97 97),Z5860,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2528 49),Z6787,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R (R Z5263 u29 29) u93 93),(R (R (R Z957 u17 17) u20 20) u23 23),(R (R (R Z957 u17 17) u20 20) u23 23)⟩,⟨Z1976,(R Z6136 u94 94),Z1976,Z1976⟩,⟨(R u49 Z2700 49),(R Z7358 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3339⟩⟩,⟨⟨⟨Z176,Z3639,Z176,Z176⟩,⟨(R u90 Z1343 90),(R (R Z5417 u20 20) u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2214 43),(R Z6414 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2869⟩,⟨⟨(R u1 Z420 1),Z3833,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1605,(R (R Z5746 u29 29) u93 93),Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R Z6592 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z616,(R (R Z5009 u29 29) u93 93),Z616,Z616⟩,⟨Z1850,(R Z5996 u94 94),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6870,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3241⟩,⟨⟨(R u87 (R u86 Z1071 86) 87),Z5292,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z2022,(R Z6198 u94 94),Z2022,Z2022⟩,⟨Z2751,(R Z7393 u16 16),Z2751,Z2751⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1127 86),Z5302,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2043,Z6214,Z2043,Z2043⟩,⟨Z2762,Z7523,Z2762,Z2762⟩⟩,⟨⟨(R Z191 u84 84),Z3652,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5657 u29 29) u93 93),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2225 43),Z6426,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2876⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1617,(R (R Z5751 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z5026,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z6883 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1178 87),(R (R Z5362 u20 20) u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2060,(R Z6272 u16 16),Z2060,Z2060⟩,⟨Z2787,(R Z7768 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z244,Z3712,Z244,Z244⟩,⟨Z1391,Z5697,Z1391,Z1391⟩,⟨Z2242,(R Z6458 u94 94),Z2242,Z2242⟩,Z2893⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3882,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1668,Z5795,Z1668,Z1668⟩,⟨Z2480,(R Z6670 u64 64),Z2480,Z2480⟩,Z3096⟩,⟨⟨(R Z746 u16 16),Z5054,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1887,Z6062,Z1887,Z1887⟩,⟨Z2639,(R Z7015 u64 64),Z2639,Z2639⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3557,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1194 87),(R (R Z5378 u20 20) u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2086,Z6332,Z2086,Z2086⟩,Z2819⟩,⟨⟨(R u87 Z340 87),Z3767,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5719 u29 29) u93 93),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2274 107),Z6508,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2963⟩,⟨⟨(R u107 Z558 107),Z4936,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1755 u33 33),Z5830,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2508 113),(R Z6732 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u78 Z819 78),Z5248,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1950,(R Z6108 u16 16),Z1950,Z1950⟩,⟨(R Z2677 u84 84),(R Z7303 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1276 u17 17) u26 26) u29 29),(R (R Z5400 u20 20) u84 84),(R (R (R Z1276 u17 17) u26 26) u29 29),(R (R (R Z1276 u17 17) u26 26) u29 29)⟩,⟨Z2175,Z6380,Z2175,Z2175⟩,Z2850⟩,⟨⟨(R u8 Z369 8),Z3818,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R Z5735 u29 29) u93 93),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u45 Z2312 45),(R Z6566 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u90 Z2991 90)⟩,⟨⟨Z597,Z4996,Z597,Z597⟩,⟨(R Z1807 u33 33),Z5954,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨(R u87 Z979 87),Z5269,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1990 u110 110),Z6156,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2718 113),(R Z7370 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1134 86),Z5311,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2048,Z6226,Z2048,Z2048⟩,⟨(R u86 Z2769 86),Z7644,(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3658,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5661 u29 29) u93 93),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2229 107),Z6434,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2880⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3861,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1626,Z5763,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6620,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3052⟩,⟨⟨(R u109 Z657 109),Z5033,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1867,Z6034,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z6920 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1182 87),(R (R (R (R Z5366 u20 20) u29 29) u84 84) u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2064 8),(R Z6286 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2793,(R (R Z7786 u64 64) u94 94),Z2793,Z2793⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3722,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1399,Z5707,Z1399,Z1399⟩,⟨(R u43 Z2246 43),Z6468,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z522 43),Z3886,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1672 u94 94),Z5803,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2484 u110 110),Z6682,(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3101⟩,⟨⟨Z750,(R (R (R (R Z5197 u20 20) u29 29) u84 84) u93 93),Z750,Z750⟩,⟨(R u45 Z1892 45),Z6070,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2651 u20 20),(R Z7109 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1198 87),(R (R Z5383 u20 20) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2096,(R Z6348 u64 64),Z2096,Z2096⟩,(R u87 Z2823 87)⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨(R u90 Z1440 90),(R (R Z5723 u29 29) u93 93),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2278 107),(R Z6534 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2973⟩,⟨⟨Z568,(R (R Z4943 u20 20) u84 84),Z568,Z568⟩,⟨Z1770,Z5838,Z1770,Z1770⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6758,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3158⟩,⟨⟨(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),Z5256,(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z1962,Z6120,Z1962,Z1962⟩,⟨Z2681,(R (R Z7334 u16 16) u94 94),Z2681,Z2681⟩,Z3324⟩⟩,⟨⟨⟨Z139,Z3618,Z139,Z139⟩,⟨(R u90 Z1290 90),(R (R Z5406 u20 20) u84 84),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2201,Z6388,Z2201,Z2201⟩,Z2859⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3824,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1578,(R (R Z5739 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R Z6576 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z606,(R (R Z5002 u29 29) u93 93),Z606,Z606⟩,⟨(R u107 Z1827 107),Z5972,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z6847 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5282,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1995 u110 110),(R Z6168 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2734,(R Z7375 u16 16),Z2734,Z2734⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 Z1143 86) u94 94),(R (R Z5354 u20 20) u84 84),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z2052,(R Z6244 u16 16),Z2052,Z2052⟩,⟨Z2774,(R (R Z7659 u64 64) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z206 1),Z3677,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,Z5680,Z1365,Z1365⟩,⟨(R u107 Z2234 107),Z6442,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2885⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3866,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5779,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6634,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z708 78),Z5042,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1876,Z6046,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1186 87),(R (R (R (R Z5370 u20 20) u29 29) u84 84) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2068 8),Z6298,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2810 u23 23),Z7797,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z3758,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1410,(R (R Z5711 u29 29) u93 93),Z1410,Z1410⟩,⟨(R u43 Z2250 43),Z6484,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2942⟩,⟨⟨(R u107 Z542 107),Z4928,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1677 u94 94),Z5813,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2491 49),Z6696,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3105⟩,⟨⟨Z774,(R (R Z5201 u20 20) u84 84),Z774,Z774⟩,⟨(R u109 Z1918 109),Z6082,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2659,(R Z7166 u64 64),Z2659,Z2659⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1221 8),(R (R Z5389 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2100 u72 72),Z6356,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u8 Z354 8),Z3799,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1446,(R (R Z5727 u29 29) u93 93),Z1446,Z1446⟩,⟨(R u45 Z2301 45),Z6546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u90 Z2979 90)⟩,⟨⟨(R Z587 u16 16),(R (R Z4948 u20 20) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1779 u97 97),Z5854,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2525 49),(R Z6773 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u90 (R u86 Z926 86) 90),(R (R Z5260 u29 29) u93 93),(R u90 (R u86 Z926 86) 90),(R u90 (R u86 Z926 86) 90)⟩,⟨Z1967,Z6130,Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3328⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨(R u90 Z1337 90),(R (R Z5413 u20 20) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2206 u110 110),Z6404,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u1 Z411 1),Z3829,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5743 u29 29) u93 93),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 Z2326 109),(R Z6584 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u43 Z3016 43)⟩,⟨⟨Z613,(R (R Z5006 u29 29) u93 93),Z613,Z613⟩,⟨Z1840,Z5986,Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3237⟩,⟨⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z5289,(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z2018,Z6186,Z2018,Z2018⟩,⟨Z2745,(R (R Z7387 u16 16) u64 64),Z2745,Z2745⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3495,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R u86 Z1147 86) u94 94),(R (R Z5358 u20 20) u84 84),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨(R u8 Z2056 8),(R (R Z6258 u16 16) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u86 Z2778 86),(R (R Z7740 u64 64) u94 94),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1384,Z5687,Z1384,Z1384⟩,⟨(R u107 Z2238 107),Z6450,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2889⟩,⟨⟨(R u78 Z498 78),Z3875,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1656,Z5791,Z1656,Z1656⟩,⟨(R (R Z2458 u16 16) u64 64),Z6648,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z5047,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1882,Z6054,Z1882,Z1882⟩,⟨Z2626,Z6995,Z2626,Z2626⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1190 87),(R (R Z5374 u20 20) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2078,(R Z6316 u94 94),Z2078,Z2078⟩,⟨Z2815,(R Z7832 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1419,(R (R Z5715 u29 29) u93 93),Z1419,Z1419⟩,⟨(R u107 Z2270 107),(R Z6492 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2952⟩,⟨⟨(R u107 Z551 107),Z4932,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1744,Z5820,Z1744,Z1744⟩,⟨(R u49 Z2499 49),(R Z6710 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u78 Z806 78),(R (R Z5205 u20 20) u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u109 Z1931 109),Z6094,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2666,Z7253,Z2666,Z2666⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3604,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1236 87),(R (R Z5394 u20 20) u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6366 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2841⟩,⟨⟨(R u8 Z360 8),Z3813,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1455 90),(R (R Z5731 u29 29) u93 93),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2308 45),Z6554,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u90 Z2985 90)⟩,⟨⟨(R Z591 u16 16),(R (R Z4991 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1784,Z5862,Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z6800,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3195⟩,⟨⟨(R (R (R Z958 u17 17) u20 20) u23 23),(R (R Z5264 u29 29) u93 93),(R (R (R Z958 u17 17) u20 20) u23 23),(R (R (R Z958 u17 17) u20 20) u23 23)⟩,⟨Z1981,Z6140,Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3357⟩⟩,⟨⟨⟨Z182,Z3641,Z182,Z182⟩,⟨(R u90 Z1347 90),(R (R Z5653 u29 29) u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2221 43),Z6418,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2871⟩,⟨⟨(R u65 Z434 65),Z3842,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1606 87),(R (R Z5747 u29 29) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2331 45),(R Z6594 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z617,(R (R Z5010 u29 29) u93 93),Z617,Z617⟩,⟨Z1851,Z6000,Z1851,Z1851⟩,⟨(R u49 Z2577 49),Z6871,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3242⟩,⟨⟨(R u87 (R u86 Z1072 86) 87),Z5295,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z2025,(R Z6200 u94 94),Z2025,Z2025⟩,⟨(R Z2756 u22 22),(R (R Z7394 u16 16) u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1128 86),Z5307,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2044,Z6216,Z2044,Z2044⟩,⟨Z2763,(R (R Z7538 u64 64) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3653,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5658 u29 29) u93 93),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2226 107),Z6428,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2877⟩,⟨⟨Z463,Z3858,Z463,Z463⟩,⟨(R u87 Z1618 87),(R (R Z5752 u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6606,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5028,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1862,Z6020,Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R Z6885 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1179 87),(R (R (R (R Z5363 u20 20) u29 29) u84 84) u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2061,(R Z6276 u16 16),Z2061,Z2061⟩,⟨Z2789,(R Z7770 u94 94),Z2789,Z2789⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨Z1393,Z5704,Z1393,Z1393⟩,⟨(R u43 Z2243 43),(R Z6460 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u90 Z505 90),Z3883,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1669,Z5796,Z1669,Z1669⟩,⟨Z2481,Z6674,Z2481,Z2481⟩,Z3098⟩,⟨⟨(R Z747 u16 16),Z5055,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1888,Z6064,Z1888,Z1888⟩,⟨Z2642,(R Z7056 u16 16),Z2642,Z2642⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1195 87),(R (R Z5379 u20 20) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2087,Z6336,Z2087,Z2087⟩,(R u87 Z2820 87)⟩,⟨⟨Z341,Z3769,Z341,Z341⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z5720 u29 29) u93 93),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2275 107),Z6514,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z2968 u26 26)⟩,⟨⟨Z559,(R (R Z4940 u20 20) u84 84),Z559,Z559⟩,⟨(R Z1756 u33 33),Z5833,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u109 Z3143 109)⟩,⟨⟨Z822,Z5249,Z822,Z822⟩,⟨Z1955,Z6112,Z1955,Z1955⟩,⟨(R Z2678 u84 84),(R (R Z7306 u16 16) u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R Z5401 u20 20) u84 84),(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R (R Z1279 u17 17) u26 26) u29 29)⟩,⟨Z2176,Z6382,Z2176,Z2176⟩,Z2852⟩,⟨⟨(R u8 Z372 8),Z3820,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z5736 u29 29) u93 93),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2319 109),(R Z6570 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u90 Z2992 90)⟩,⟨⟨Z599,Z4999,Z599,Z599⟩,⟨(R u107 Z1815 107),Z5956,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z6840,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3211⟩,⟨⟨(R u87 Z980 87),Z5275,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1991 u110 110),Z6160,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u113 Z2719 113),(R Z7372 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3464,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u86 Z1137 86),Z5312,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2049,(R Z6236 u16 16),Z2049,Z2049⟩,⟨(R u86 Z2770 86),Z7646,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u1 Z199 1),Z3671,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1360,(R (R Z5662 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z6436,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2881⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3862,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1627,Z5764,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6624,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3056⟩,⟨⟨(R u109 Z659 109),Z5034,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1870,Z6036,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z6922 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1183 87),(R (R (R (R Z5367 u20 20) u29 29) u84 84) u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2065 8),(R Z6288 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2795,(R (R Z7790 u64 64) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z3733,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1407,(R (R Z5708 u29 29) u93 93),Z1407,Z1407⟩,⟨(R u43 Z2247 43),Z6470,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u43 Z525 43),(R (R Z4921 u20 20) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1673 u94 94),Z5805,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2485 u110 110),Z6684,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3102⟩,⟨⟨Z758,(R (R Z5198 u20 20) u84 84),Z758,Z758⟩,⟨(R u45 Z1898 45),Z6072,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2652 u20 20),(R Z7117 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1199 87),(R (R Z5386 u20 20) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2097 u72 72),Z6350,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u87 Z345 87),Z3793,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1442 90),(R (R Z5724 u29 29) u93 93),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2294,(R Z6536 u94 94),Z2294,Z2294⟩,Z2975⟩,⟨⟨Z573,(R (R Z4944 u20 20) u84 84),Z573,Z573⟩,⟨Z1772,Z5841,Z1772,Z1772⟩,⟨Z2522,(R Z6767 u16 16),Z2522,Z2522⟩,Z3176⟩,⟨⟨(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),Z5257,(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z1964,Z6122,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z7335 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3325⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5407 u20 20) u84 84),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z2202 u110 110),Z6392,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3825,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1579,(R (R Z5740 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u109 Z2323 109),(R Z6578 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z608,(R (R Z5003 u29 29) u93 93),Z608,Z608⟩,⟨(R u107 Z1828 107),Z5978,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),(R Z6850 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1042,Z5283,Z1042,Z1042⟩,⟨Z1996,(R Z6170 u16 16),Z1996,Z1996⟩,⟨Z2736,(R (R Z7376 u16 16) u64 64),Z2736,Z2736⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1144 86),(R (R Z5355 u20 20) u84 84),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u8 Z2053 8),(R Z6248 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u86 Z2775 86),Z7693,(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,Z5681,Z1371,Z1371⟩,⟨(R u107 Z2235 107),Z6444,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2886⟩,⟨⟨(R u78 Z492 78),Z3868,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5781,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,Z6638,Z2435,Z2435⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5043,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1877,Z6048,Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z6972,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1187 87),(R (R (R (R Z5371 u20 20) u29 29) u84 84) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2069 8),Z6300,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2811 u23 23),Z7798,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u78 Z291 78),Z3759,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1411,(R (R Z5712 u29 29) u93 93),Z1411,Z1411⟩,⟨(R u43 Z2251 43),Z6486,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2946⟩,⟨⟨(R u107 Z545 107),Z4929,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1731,Z5816,Z1731,Z1731⟩,⟨(R u49 Z2492 49),(R Z6698 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u45 Z3108 45)⟩,⟨⟨Z775,(R (R Z5202 u20 20) u84 84),Z775,Z775⟩,⟨(R u109 Z1924 109),Z6084,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,(R Z7180 u16 16),Z2660,Z2660⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3599,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5390 u20 20) u84 84),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R Z2101 u72 72),Z6358,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u8 Z356 8),Z3800,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1449,(R (R Z5728 u29 29) u93 93),Z1449,Z1449⟩,⟨(R u45 Z2303 45),Z6548,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z588 u16 16),(R (R Z4949 u20 20) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1780 u97 97),Z5858,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2526 49),(R Z6775 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u90 (R u86 Z927 86) 90),(R (R Z5261 u29 29) u93 93),(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,⟨Z1969,Z6132,Z1969,Z1969⟩,⟨(R u49 Z2692 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3635,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1341 90),(R (R Z5414 u20 20) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2212 43),Z6406,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2867⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1603 87),(R (R Z5744 u29 29) u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),(R Z6586 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z614,(R (R Z5007 u29 29) u93 93),Z614,Z614⟩,⟨Z1847,Z5990,Z1847,Z1847⟩,⟨(R u113 Z2558 113),(R Z6868 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3238⟩,⟨⟨(R (R (R Z1067 u17 17) u22 22) u29 29),Z5290,(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R (R Z1067 u17 17) u22 22) u29 29)⟩,⟨Z2020,Z6188,Z2020,Z2020⟩,⟨Z2746,(R Z7388 u16 16),Z2746,Z2746⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R u87 Z1175 87),(R (R Z5359 u20 20) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2057,(R (R Z6260 u16 16) u94 94),Z2057,Z2057⟩,⟨(R u86 Z2779 86),Z7742,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u65 Z231 65),Z3688,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,Z5692,Z1385,Z1385⟩,⟨(R u107 Z2239 107),Z6452,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2890⟩,⟨⟨(R u90 Z501 90),Z3878,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1657,Z5792,Z1657,Z1657⟩,⟨(R (R Z2459 u16 16) u64 64),Z6660,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3089⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z5048,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1884,Z6056,Z1884,Z1884⟩,⟨Z2628,(R Z7000 u64 64),Z2628,Z2628⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1191 87),(R (R Z5375 u20 20) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2080,Z6320,Z2080,Z2080⟩,⟨Z2816,(R Z7842 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z302 8),Z3763,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1420,(R (R Z5716 u29 29) u93 93),Z1420,Z1420⟩,⟨(R u107 Z2271 107),Z6494,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2957⟩,⟨⟨(R u107 Z554 107),Z4933,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1748,Z5821,Z1748,Z1748⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6715 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u78 Z807 78),(R (R Z5206 u20 20) u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1939 u97 97),Z6096,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2668,(R (R Z7264 u64 64) u94 94),Z2668,Z2668⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1242 86),(R (R Z5395 u20 20) u84 84),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6368 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2843⟩,⟨⟨(R u8 Z363 8),Z3814,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1464 u84 84),(R (R Z5732 u29 29) u93 93),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2309 45),Z6558,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u90 Z2987 90)⟩,⟨⟨Z592,Z4993,Z592,Z592⟩,⟨(R u43 Z1789 43),Z5864,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z6812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R (R Z5265 u29 29) u93 93),(R (R (R Z959 u17 17) u20 20) u23 23),(R (R (R Z959 u17 17) u20 20) u23 23)⟩,⟨Z1982,Z6142,Z1982,Z1982⟩,⟨(R u113 Z2712 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3644,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1348 90),(R (R Z5654 u29 29) u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2222 43),Z6420,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2872⟩,⟨⟨(R u65 Z440 65),Z3845,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1607 87),(R (R Z5748 u29 29) u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2332 45),(R (R Z6597 u64 64) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z618,(R (R Z5011 u29 29) u93 93),Z618,Z618⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6872,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3252⟩,⟨⟨(R u86 Z1122 86),Z5296,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2028,Z6208,Z2028,Z2028⟩,⟨(R Z2757 u22 22),(R (R Z7397 u16 16) u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1131 86),Z5308,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2046,Z6218,Z2046,Z2046⟩,⟨(R u86 Z2764 86),(R Z7599 u94 94),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3654,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5659 u29 29) u93 93),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2227 107),Z6430,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2878⟩,⟨⟨Z474,Z3859,Z474,Z474⟩,⟨(R Z1621 u93 93),Z5756,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6608,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5031,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1863,Z6024,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6891,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1180 87),(R (R (R (R Z5364 u20 20) u29 29) u84 84) u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2062 8),(R Z6280 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2790,(R (R Z7775 u64 64) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u8 Z251 8),Z3716,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1395,Z5705,Z1395,Z1395⟩,⟨(R u43 Z2244 43),Z6464,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u49 Z2908 49)⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨Z1670,Z5797,Z1670,Z1670⟩,⟨(R Z2482 u110 110),Z6676,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3099⟩,⟨⟨(R Z748 u16 16),Z5056,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1889,(R Z6066 u94 94),Z1889,Z1889⟩,⟨Z2645,(R Z7081 u64 64),Z2645,Z2645⟩,Z3306⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨(R u87 Z1196 87),(R (R Z5380 u20 20) u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2089,Z6340,Z2089,Z2089⟩,Z2821⟩,⟨⟨(R u87 Z342 87),Z3771,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1436 u26 26),(R (R Z5721 u29 29) u93 93),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2276 107),Z6518,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z2971 u26 26)⟩,⟨⟨Z565,(R (R (R (R Z4941 u20 20) u29 29) u84 84) u93 93),Z565,Z565⟩,⟨Z1768,Z5834,Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z6743,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z828 u72 72),Z5250,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1956,Z6116,Z1956,Z1956⟩,⟨(R Z2679 u84 84),(R (R Z7331 u16 16) u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1283 90),(R (R Z5403 u20 20) u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2177,Z6384,Z2177,Z2177⟩,Z2853⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3821,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5737 u29 29) u93 93),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2320 109),(R Z6572 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2993⟩,⟨⟨Z602,Z5000,Z602,Z602⟩,⟨(R u107 Z1818 107),Z5960,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3226⟩,⟨⟨(R u87 Z981 87),Z5276,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1993 u110 110),Z6162,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u113 Z2720 113),(R Z7373 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1140 86),(R (R (R (R Z5352 u20 20) u29 29) u84 84) u93 93),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2050,(R Z6240 u16 16),Z2050,Z2050⟩,⟨Z2771,(R Z7651 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,Z5671,Z1361,Z1361⟩,⟨(R u107 Z2232 107),Z6438,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2882⟩,⟨⟨(R u78 Z486 78),Z3863,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1630,Z5769,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6626 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3061⟩,⟨⟨(R u78 Z698 78),Z5035,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1873,(R Z6040 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z6924 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1184 87),(R (R (R (R Z5368 u20 20) u29 29) u84 84) u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2066,(R (R Z6292 u16 16) u64 64),Z2066,Z2066⟩,⟨Z2801,(R (R Z7793 u64 64) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z282 78),Z3735,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1408,(R (R Z5709 u29 29) u93 93),Z1408,Z1408⟩,⟨(R u43 Z2248 43),Z6478,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z530 43),Z4925,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1674 u94 94),Z5807,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2486,Z6692,Z2486,Z2486⟩,Z3103⟩,⟨⟨Z772,(R (R Z5199 u20 20) u84 84),Z772,Z772⟩,⟨(R u45 Z1899 45),Z6076,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2653 u20 20),Z7131,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3583,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1200 87),(R (R Z5387 u20 20) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2098 u72 72),Z6352,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u87 Z2829 87)⟩,⟨⟨(R u87 Z346 87),Z3794,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1443 90),(R (R Z5725 u29 29) u93 93),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2299 45),Z6540,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u90 Z2976 90)⟩,⟨⟨Z579,(R (R Z4946 u20 20) u84 84),Z579,Z579⟩,⟨Z1775,Z5843,Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R Z6769 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3177⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R (R Z5258 u29 29) u93 93),(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨Z1965,Z6124,Z1965,Z1965⟩,⟨(R u49 Z2686 49),(R Z7337 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3620,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1335 90),(R (R Z5408 u20 20) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2203 u110 110),Z6394,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z2864 u64 64)⟩,⟨⟨Z406,Z3826,Z406,Z406⟩,⟨Z1582,(R (R Z5741 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 Z2324 109),(R Z6580 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u43 Z3011 43)⟩,⟨⟨Z609,(R (R Z5004 u29 29) u93 93),Z609,Z609⟩,⟨(R Z1833 u97 97),Z5980,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2555 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),Z5284,(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29)⟩,⟨Z2006,Z6182,Z2006,Z2006⟩,⟨Z2737,(R Z7379 u16 16),Z2737,Z2737⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 Z1145 86) u94 94),(R (R Z5356 u20 20) u84 84),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z2054,(R Z6254 u16 16),Z2054,Z2054⟩,⟨(R u86 Z2776 86),(R Z7722 u64 64),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3682,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1377,Z5684,Z1377,Z1377⟩,⟨(R u107 Z2236 107),(R Z6446 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2887⟩,⟨⟨(R u78 Z496 78),Z3873,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5788,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z6640,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5044,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z6981 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1188 87),(R (R (R (R Z5372 u20 20) u29 29) u84 84) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2076,Z6304,Z2076,Z2076⟩,⟨(R Z2812 u23 23),(R Z7807 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u86 Z292 86),Z3760,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1412,(R (R Z5713 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u43 Z2252 43),Z6488,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2947⟩,⟨⟨(R u107 Z547 107),Z4930,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1742,Z5818,Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R Z6700 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u45 Z3111 45)⟩,⟨⟨Z776,(R (R Z5203 u20 20) u84 84),Z776,Z776⟩,⟨(R u109 Z1925 109),Z6088,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,(R Z7184 u16 16),Z2662,Z2662⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 (R u86 Z1229 86) 87),(R (R Z5392 u20 20) u84 84),(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6362,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2834⟩,⟨⟨(R u8 Z357 8),Z3810,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1451 90),(R (R Z5729 u29 29) u93 93),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2306 45),Z6550,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2983⟩,⟨⟨Z589,(R (R Z4950 u20 20) u84 84),Z589,Z589⟩,⟨(R Z1781 u97 97),Z5859,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2527 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3182 u64 64)⟩,⟨⟨Z936,(R (R Z5262 u29 29) u93 93),Z936,Z936⟩,⟨Z1973,(R Z6134 u94 94),Z1973,Z1973⟩,⟨(R u49 Z2694 49),(R Z7354 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3337⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3637,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1342 90),(R (R Z5415 u20 20) u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2213 43),Z6410,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2868⟩,⟨⟨(R u1 Z417 1),Z3831,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1604,(R (R Z5745 u29 29) u93 93),Z1604,Z1604⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6590 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u107 Z3028 107)⟩,⟨⟨Z615,(R (R Z5008 u29 29) u93 93),Z615,Z615⟩,⟨Z1849,(R Z5994 u94 94),Z1849,Z1849⟩,⟨Z2575,Z6869,Z2575,Z2575⟩,Z3239⟩,⟨⟨(R (R (R Z1068 u17 17) u23 23) u29 29),Z5291,(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨Z2021,Z6194,Z2021,Z2021⟩,⟨Z2748,(R (R Z7391 u16 16) u64 64),Z2748,Z2748⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1176 87),(R (R Z5360 u20 20) u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u8 Z2058 8),(R Z6264 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u86 Z2780 86),(R Z7758 u64 64),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,Z5694,Z1387,Z1387⟩,⟨(R u107 Z2240 107),Z6454,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2891⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3880,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1658,Z5793,Z1658,Z1658⟩,⟨(R (R Z2460 u16 16) u64 64),Z6664,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3091⟩,⟨⟨Z724,Z5051,Z724,Z724⟩,⟨Z1885,Z6058,Z1885,Z1885⟩,⟨Z2633,(R (R Z7008 u64 64) u94 94),Z2633,Z2633⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1192 87),(R (R Z5376 u20 20) u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2081,Z6324,Z2081,Z2081⟩,⟨(R u87 Z2817 87),(R Z7845 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z305 8),Z3764,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1423,(R (R Z5717 u29 29) u93 93),Z1423,Z1423⟩,⟨(R u107 Z2272 107),(R Z6498 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2958⟩,⟨⟨(R u107 Z556 107),Z4934,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1749,Z5827,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u78 Z815 78),(R (R Z5207 u20 20) u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1943,(R Z6100 u64 64),Z1943,Z1943⟩,⟨Z2671,(R Z7271 u64 64),Z2671,Z2671⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3609,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R (R Z5397 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6372,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2844⟩,⟨⟨(R u8 Z365 8),Z3816,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R Z5733 u29 29) u93 93),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2310 45),Z6560,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u90 Z2988 90)⟩,⟨⟨Z593,Z4994,Z593,Z593⟩,⟨(R u43 Z1801 43),Z5866,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2531 49),Z6823,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5266 u29 29) u93 93),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1985,Z6148,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3375⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3649,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1349 90),(R (R Z5655 u29 29) u93 93),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2223 43),Z6422,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2873⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1615 87),(R (R Z5749 u29 29) u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2334 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u45 Z631 45),Z5021,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1856,Z6008,Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z6873 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3258⟩,⟨⟨(R u86 Z1124 86),Z5299,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2032,Z6210,Z2032,Z2032⟩,⟨(R Z2759 u22 22),(R Z7414 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30719 ok30719)
