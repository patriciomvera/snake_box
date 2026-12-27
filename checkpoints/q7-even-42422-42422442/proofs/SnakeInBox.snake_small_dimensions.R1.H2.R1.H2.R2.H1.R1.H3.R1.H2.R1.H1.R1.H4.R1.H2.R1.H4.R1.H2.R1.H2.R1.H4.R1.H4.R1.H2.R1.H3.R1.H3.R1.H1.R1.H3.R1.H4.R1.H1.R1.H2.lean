import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s22258 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 900819985864507420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 666609714423037964) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 115457138711704186634616894)) (node (node (lf 110512261243017) (lf 136351522422836) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140480991253) (lf 738671708118220820) (lf 29140480991253) (lf 29140480991253)) (lf 1827019) (lf 3522869)) (node (node (lf 79724123619464) (lf 950362884863918092) (lf 79724123619464) (lf 79724123619464)) (node (lf 12013887643) (lf 846766898489557028) (lf 12013887643) (lf 12013887643)) (lf 2023655) (lf 3424633)) (node (node (lf 86441664369572064459407374) (lf 122608163455032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135164195684672269221896) (lf 104462195081272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104664330421) (lf 16913031292))) (node (node (node (lf 872488965) (lf 138546787385372) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 747674511339733004) (lf 59926403915789) (lf 59926403915789)) (lf 729111) (lf 3350935)) (node (node (lf 24740957921293) (lf 116561655005256) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517816152213) (lf 846758097833099284) (lf 99517816152213) (lf 99517816152213)) (lf 8389369941) (lf 3424585)) (node (node (lf 117110136283269) (lf 950349691261059092) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 882796790993584166) (lf 16980091061) (lf 16980091061)) (lf 1925227) (lf 3473791)) (node (node (lf 303139) (lf 116011094245436) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 103361341423676) (lf 13893197963) (lf 13893197963)) (lf 16577880247) (lf 9664053264))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 7231970430594467725324) (lf 25841409253391) (lf 25841409253391)) (lf 2023623) (lf 3490077)) (node (node (lf 918828891648401540) (lf 14227865684) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93694038668630720082395158) (lf 747687701855387684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8657838161) (lf 3424597)) (node (node (lf 10671546503) (lf 1004407181514620964) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 801734199408476202) (lf 1614019) (lf 1614019)) (lf 13503584176538449985582) (lf 548892)) (node (node (lf 99517413499013) (lf 134154579607668) (lf 99517413499013) (lf 99517413499013)) (node (lf 990904631520952460) (lf 134149009473644) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523833459) (lf 819738698689249304))) (node (node (node (lf 7305658333200028598407) (lf 12080021550) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282405043) (lf 738668412804562958) (lf 12282405043) (lf 12282405043)) (lf 16711885001) (lf 3326247)) (node (node (lf 927828394254614662) (lf 950352988990685192) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638497305) (lf 801730900873592868) (lf 31339638497305) (lf 31339638497305)) (lf 1990851) (lf 3490145)) (node (node (lf 118757524684936) (lf 950357389318963242) (lf 118757524684936) (lf 118757524684936)) (node (lf 8412634141899923931268) (lf 1098971776157646890) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528306044981) (lf 13087719478)) (node (node (lf 1035927981061849222) (lf 747672312182259720) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 44535523155985) (lf 68727329366077) (lf 10201333784)))) (node (node (node (node (lf 1335429) (lf 13825064988) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 6125057699778824273932) (lf 11611234443) (lf 11611234443)) (lf 102762974726248130400632852) (lf 140204511772894)) (node (node (lf 7379454317793767399556) (lf 109963377180726) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538930286613) (lf 747678905762365460) (lf 33538930286613) (lf 33538930286613)) (lf 2056403) (lf 3506487)) (node (node (lf 12013707411) (lf 950367282910494732) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065187482) (lf 882795695508586532) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 15503777959) (lf 3187075)) (node (node (lf 999903581552459918) (lf 14966161464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490512069) (lf 107760730013752) (lf 13490512069) (lf 13490512069)) (lf 9298276040563618382004) (lf 1135017070347386952))) (node (node (node (lf 1409392645) (lf 98966650126366) (lf 1409392645) (lf 1409392645)) (node (lf 11611234469) (lf 6936741460621285212172) (lf 11611234469) (lf 11611234469)) (lf 103367511432038938879508502) (lf 3178765)) (node (node (lf 80999653353768227677749252) (lf 139651399532616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702859460773) (lf 1098959680723943444) (lf 134702859460773) (lf 134702859460773)) (lf 8389369885) (lf 3391821)) (node (node (lf 7822230218758660702340) (lf 116008409726996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 91268055498790) (lf 1564735) (lf 1564735)) (lf 16846250155) (lf 878288798419763216)) (node (node (lf 1351843) (lf 122608298229822) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 1098981670956924988) (lf 44535388872717) (lf 44535388872717)) (lf 9372063017957968363702) (lf 112159850332176))) (node (node (node (lf 1105927) (lf 112161460944936) (lf 1105927) (lf 1105927)) (node (lf 61027123585063) (lf 846753704350023692) (lf 61027123585063) (lf 61027123585063)) (lf 6510288981) (lf 3440927)) (node (node (lf 43433863667727) (lf 16643981408) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322663) (lf 747687706687225892) (lf 135802505322663) (lf 135802505322663)) (lf 1892581) (lf 3359063)) (node (node (lf 1253401) (lf 122606553235492) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 93467078754346) (lf 46734412161093) (lf 46734412161093)) (lf 16577896691) (lf 13087014940)) (node (node (lf 8412526037914533249156) (lf 630578721870413832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 100949364644900102929465414) (lf 16980599019) (lf 92369177608216))) (node (node (node (lf 79790579942186610048679940) (lf 13825065006) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 846754799298215950) (lf 12282388627) (lf 12282388627)) (lf 1007709) (lf 3244331)) (node (node (lf 44531361898509) (lf 122604674187272) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511025036863824265240) (lf 855774093315080228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7315693637) (lf 3260771)) (node (node (lf 10671579275) (lf 950367284923760682) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 97863783088178) (lf 5302198343) (lf 5302198343)) (lf 139104933028083) (lf 13691805772)) (node (node (lf 31338833174537) (lf 765686712033951752) (lf 31338833174537) (lf 31338833174537)) (lf 53331750395977) (lf 114852675792889672121417788) (lf 86864505847836)))) (node (node (node (node (lf 1335431) (lf 16912449564) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 6936714439023520940044) (lf 33538124898341) (lf 33538124898341)) (lf 9003002018649834406084) (lf 1148555360443547838)) (node (node (lf 9597722763) (lf 12214599734) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 6936741465019331723284) (lf 64325255864341) (lf 64325255864341)) (lf 2056347) (lf 3277117)) (node (node (lf 46732801155093) (lf 1098994316951322636) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 1098968476817391652) (lf 1548349) (lf 1548349)) (lf 2040037) (lf 3416479)) (node (node (lf 2080612369) (lf 14966325304) (lf 2080612369) (lf 2080612369)) (node (lf 972888033719779464) (lf 8590819384) (lf 972888033719779464) (lf 972888033719779464)) (lf 8523817079) (lf 9663905808))) (node (node (node (lf 4630814725) (lf 113260301500446) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 801717703244398604) (lf 95119232770189) (lf 95119232770189)) (lf 2023641) (lf 3293455)) (node (node (lf 112709673787531) (lf 136353133035596) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675319574692) (lf 846758102396534804) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 138553297895628) (lf 3408207)) (node (node (lf 3691192343) (lf 1004393987374891044) (lf 3691192343) (lf 3691192343)) (node (lf 69823216607263) (lf 846767996659007526) (lf 69823216607263) (lf 69823216607263)) (lf 68726792233005) (lf 13087408144)) (node (node (lf 1351717) (lf 116011631116356) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 104462195458110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 113643749955258445950812216) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 136350717116456) (lf 9597689991) (lf 9597689991)) (node (lf 11611218065) (lf 76973062357004) (lf 11611218065) (lf 11611218065)) (lf 6510288969) (lf 3227941)) (node (node (lf 87420906365063) (lf 139654620758136) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107986125593821334) (lf 7010528450110397169700) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1876131) (lf 3359067)) (node (node (lf 3825410057) (lf 950352991003951142) (lf 3825410057) (lf 3825410057)) (node (lf 117111747322053) (lf 846770195682263082) (lf 117111747322053) (lf 117111747322053)) (lf 16846315699) (lf 11544059948)) (node (node (lf 88858040197222780681601030) (lf 666607518889443336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 100949364644899552838074382) (lf 2089211) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 16912449582) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 846754802653691918) (lf 1482805) (lf 1482805)) (lf 1007643) (lf 3457325)) (node (node (lf 44531361882121) (lf 950340894631034892) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685041835) (lf 90167335911460) (lf 12685041835) (lf 12685041835)) (lf 6778560549) (lf 3342701)) (node (node (lf 1946329101) (lf 1098994318964588586) (lf 1946329101) (lf 1946329101)) (node (lf 15503843527) (lf 846774595070951474) (lf 15503843527) (lf 15503843527)) (lf 139104933028069) (lf 14228676692)) (node (node (lf 92919941079177) (lf 846751502105542664) (lf 92919941079177) (lf 92919941079177)) (lf 12396576851988690042896) (lf 139105000128732) (lf 92365419511836)))) (node (node (node (node (lf 1597579) (lf 112156629106716) (lf 1597579) (lf 1597579)) (node (lf 59927477723179) (lf 9002749775282748817420) (lf 59927477723179) (lf 59927477723179)) (lf 9003002017000365523092) (lf 70926889590881)) (node (node (lf 11476787339) (lf 9298059833138968330294) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 801722102901522452) (lf 64324987297813) (lf 64324987297813)) (lf 6510321741) (lf 3178821)) (node (node (lf 117108257235091) (lf 1004406080526581774) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570745373) (lf 6936741474914936373286) (lf 68723570745373) (lf 68723570745373)) (lf 2039977) (lf 3359103)) (node (node (lf 1946361873) (lf 116011094081596) (lf 1946361873) (lf 1946361873)) (node (lf 13893214411) (lf 882808886426894396) (lf 13893214411) (lf 13893214411)) (lf 17114800375) (lf 86871082516496))) (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 76971183112204) (lf 12684992653) (lf 12684992653)) (lf 1728663) (lf 3408153)) (node (node (lf 918813498284261508) (lf 13825212494) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 1098959680724369428) (lf 1499191) (lf 1499191)) (lf 778271) (lf 3244369)) (node (node (lf 10268893319) (lf 122606552809508) (lf 10268893319) (lf 10268893319)) (node (lf 140200551833759) (lf 91266847735846) (lf 140200551833759) (lf 140200551833759)) (lf 69826438324271) (lf 13087473688)) (node (node (lf 88255274378863047984037892) (lf 134154579509356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120960038027460) (lf 8590819408) (lf 120960038027460) (lf 120960038027460)) (lf 16712130805) (lf 711652306021744664))) (node (node (node (lf 11208351879) (lf 100067101294636) (lf 11208351879) (lf 11208351879)) (node (lf 11544101008) (lf 6272631653468280750094) (lf 11544101008) (lf 11544101008)) (lf 8120901657) (lf 3162407)) (node (node (lf 113810124955783) (lf 950336496316022792) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524279136309) (lf 765702105196740644) (lf 66524279136309) (lf 66524279136309)) (lf 1892515) (lf 3375457)) (node (node (lf 84122707067016) (lf 116009617686566) (lf 84122707067016) (lf 84122707067016)) (node (lf 125908377247941) (lf 882798994043469866) (lf 125908377247941) (lf 125908377247941)) (lf 68727329415253) (lf 109964249595950)) (node (node (lf 819747502366670982) (lf 738665112927502344) (lf 819747502366670982) (lf 819747502366670982)) (lf 122059683840142) (lf 70926889607229) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 109963242962996) (lf 92919001325701) (lf 92919001325701)) (node (lf 64325255864371) (lf 6567779561946705330196) (lf 64325255864371) (lf 64325255864371)) (lf 1810635) (lf 3522863)) (node (node (lf 79724190736521) (lf 950352989259120652) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819259563) (lf 846766895268331556) (lf 12819259563) (lf 12819259563)) (lf 16443547845) (lf 3482023)) (node (node (lf 85837127663780156267462668) (lf 116010422992946) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120453701) (lf 103359462211640) (lf 44535120453701) (lf 44535120453701)) (lf 136905641205941) (lf 1597536)) (node (node (lf 11342749833) (lf 74775381508104) (lf 11342749833) (lf 11342749833)) (lf 1745107) (lf 1139548161054572732) (lf 113254932529180))))) (node (node (node (node (node (lf 1106053) (lf 918834384642424860) (lf 1106053) (lf 1106053)) (node (lf 10994736874783114616866) (lf 6936642381429482881036) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 64327135043605) (lf 115457138711704186097745982)) (node (node (lf 6198790635083801870468) (lf 138550545711156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 64324987412517) (lf 738671709997269012) (lf 64324987412517) (lf 64324987412517)) (lf 2056415) (lf 3359031)) (node (node (lf 3422724115) (lf 1004406080392364044) (lf 3422724115) (lf 3422724115)) (node (lf 16845791403) (lf 7231979450987862016036) (lf 16845791403) (lf 16845791403)) (lf 1892551) (lf 3449251)) (node (node (lf 105014032031887) (lf 116011227922488) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101460469257547055112) (lf 107757508788280) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 134705544077493) (lf 17046986878))) (node (node (node (lf 1409359877) (lf 92369580261406) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 747674512547692556) (lf 59927477723149) (lf 59927477723149)) (lf 974919) (lf 3514795)) (node (node (lf 42333143965709) (lf 13422559304) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573477) (lf 882786895388934164) (lf 134702322573477) (lf 134702322573477)) (lf 6241820701) (lf 3457353)) (node (node (lf 810731505810817156) (lf 950352989795991572) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980091053) (lf 91264834273318) (lf 16980091053) (lf 16980091053)) (lf 7449976939) (lf 3506559)) (node (node (lf 319523) (lf 122608164012092) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 103361475641404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114783975) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 9297969753449839362088) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 846753701128798220) (lf 61026049810471) (lf 61026049810471)) (lf 1630359) (lf 3522845)) (node (node (lf 1171471) (lf 136353669906516) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 6936723459416915230756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 106390194929471084095537232) (lf 3473749)) (node (node (lf 12282224791) (lf 90165524168740) (lf 12282224791) (lf 12282224791)) (node (lf 1630403) (lf 801734200750653482) (lf 1630403) (lf 1630403)) (lf 13503584176538181550126) (lf 1597468)) (node (node (lf 6641602578041397330052) (lf 134155384914036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 120960037978252) (lf 134149009473646) (lf 120960037978252) (lf 120960037978252)) (lf 8523833451) (lf 10200776728))) (node (node (node (lf 1122313) (lf 12214255662) (lf 1122313) (lf 1122313)) (node (lf 100617462112403) (lf 6936723447322287325198) (lf 100617462112403) (lf 100617462112403)) (lf 14564270233) (lf 3457321)) (node (node (lf 1187857) (lf 1004400582565707784) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 9002812838871671652388) (lf 66524279119913) (lf 66524279119913)) (lf 1990819) (lf 3514795)) (node (node (lf 118757524668552) (lf 116009885696042) (lf 118757524668552) (lf 118757524668552)) (node (lf 8412670170696942895236) (lf 846774590507515954) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528305913909) (lf 13423108168)) (node (node (lf 1384489) (lf 747672313524437000) (lf 1384489) (lf 1384489)) (lf 53331750412361) (lf 114852675792889672658419804) (lf 136349643374616)))) (node (node (node (node (lf 1597573) (lf 14227767324) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 6272631652368769122316) (lf 15772000427) (lf 15772000427)) (lf 134704738771093) (lf 1148555360443547838)) (node (node (lf 1006739467) (lf 112162400469046) (lf 1006739467) (lf 1006739467)) (node (lf 64325524332597) (lf 747678910594203668) (lf 64325524332597) (lf 64325524332597)) (lf 1728667) (lf 3277113)) (node (node (lf 7748434236364146507923) (lf 116007872626700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065121946) (lf 90167201890340) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 2040039) (lf 3219847)) (node (node (lf 999903581552427150) (lf 14966177848) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13490512009) (lf 7248412728) (lf 13490512009) (lf 13490512009)) (lf 9150688575524852891828) (lf 116561319559252))) (node (node (node (lf 2483134469) (lf 100066161770526) (lf 2483134469) (lf 2483134469)) (node (lf 12684992683) (lf 7010528436916257636364) (lf 12684992683) (lf 12684992683)) (lf 1777875) (lf 3244301)) (node (node (lf 81000834017453136398098442) (lf 113263388508236) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134702859460757) (lf 81372450848788) (lf 134702859460757) (lf 134702859460757)) (lf 14832804045) (lf 3440973)) (node (node (lf 954862087049461892) (lf 1098994317488193556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307647519) (lf 7010609516003201613862) (lf 34638307647519) (lf 34638307647519)) (lf 15772246187) (lf 9663963152)) (node (node (lf 1368227) (lf 116011630723140) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 103362683830332) (lf 59928820162573) (lf 59928820162573)) (lf 2039929) (lf 113259361976336))) (node (node (node (lf 1006706695) (lf 113260972589096) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 855760902262603788) (lf 61026049777679) (lf 61026049777679)) (lf 5973385289) (lf 3490079)) (node (node (lf 81605370723237347941498886) (lf 16912449632) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 855784546461073558) (lf 6567806592340562624548) (lf 855784546461073558) (lf 855784546461073558)) (lf 1925349) (lf 3408215)) (node (node (lf 1677893641) (lf 122606553251876) (lf 1677893641) (lf 1677893641)) (node (lf 97926681079912863791333380) (lf 7010609518202224869418) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846332147) (lf 138551552344092)) (node (node (lf 8412526040113556504708) (lf 6936615357632695353352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 100948774286038799349235726) (lf 2072827) (lf 7822176175558769311768))) (node (node (node (lf 79791760533807327459983364) (lf 14227767342) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16308953267) (lf 7231970431693979353102) (lf 16308953267) (lf 16308953267)) (lf 1007699) (lf 3309867)) (node (node (lf 1140973577) (lf 122604674203656) (lf 1140973577) (lf 1140973577)) (node (lf 12819341491) (lf 882795691481956388) (lf 12819341491) (lf 12819341491)) (lf 7315693605) (lf 3342691)) (node (node (lf 1302683) (lf 116009885892650) (lf 1302683) (lf 1302683)) (node (lf 6912811079) (lf 1098976173398360114) (lf 6912811079) (lf 6912811079)) (lf 136905641320629) (lf 13825761358)) (node (node (lf 31338833158153) (lf 846751500763332616) (lf 31338833158153) (lf 31338833158153)) (lf 44535388905489) (lf 114852675792886373586534460) (lf 10603446300)))) (node (node (node (node (lf 1597575) (lf 17046683676) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 7010501415318493364236) (lf 24741897609229) (lf 24741897609229)) (lf 8117540287063797563540) (lf 70927023841401)) (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (node (lf 33538661720085) (lf 765693309103718420) (lf 33538661720085) (lf 33538661720085)) (lf 9224371956932425629850) (lf 3326269)) (node (node (lf 46732801187861) (lf 1004392886386851854) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661785629) (lf 90168544296996) (lf 33538661785629) (lf 33538661785629)) (lf 1876169) (lf 3441021)) (node (node (lf 6509813789) (lf 1004407183125233724) (lf 6509813789) (lf 6509813789)) (node (lf 1663051) (lf 134149009473592) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 918813493921284112))) (node (node (node (lf 9463472261) (lf 116558836432926) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 801717706734059532) (lf 103915460059277) (lf 103915460059277)) (lf 1777815) (lf 3326223)) (node (node (lf 112709673787525) (lf 138552156323916) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098981675319574676) (lf 855765298430066708) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 794719) (lf 3457359)) (node (node (lf 3691241495) (lf 950352990869733412) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 846767996793225254) (lf 12819292319) (lf 12819292319)) (lf 13429788191944845590572) (lf 107212584632344)) (node (node (lf 29140078370853) (lf 14160855120) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947084) (lf 1098982771273924670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13872496543863466033208) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (node (lf 1417385) (lf 76974404534284) (lf 1417385) (lf 1417385)) (lf 8120967257) (lf 3260709)) (node (node (lf 113809185431687) (lf 139654889193596) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974220062870) (lf 765702101975515172) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1925351) (lf 3391835)) (node (node (lf 84628054252196339615170568) (lf 950362886608748582) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 112713432342661) (lf 846770195816480810) (lf 112713432342661) (lf 112713432342661)) (lf 9224480056519836713138) (lf 107214597963822)) (node (node (lf 88859811120685952419553314) (lf 6272631650169745866760) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 113813078204559) (lf 2056435) (lf 100065759117336))) (node (node (node (lf 110511187370119) (lf 17046683694) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538930286643) (lf 846754803861651470) (lf 33538930286643) (lf 33538930286643)) (lf 104576584825608356753915930) (lf 3440943)) (node (node (lf 5435957261) (lf 950349690724188172) (lf 5435957261) (lf 5435957261)) (node (lf 12685041819) (lf 1098968476816965668) (lf 12685041819) (lf 12685041819)) (lf 2007269) (lf 3211631)) (node (node (lf 4093878293) (lf 122606956052522) (lf 4093878293) (lf 4093878293)) (node (lf 13893165191) (lf 97865125462066) (lf 13893165191) (lf 13893165191)) (lf 139104933028053) (lf 786467)) (node (node (lf 11342766217) (lf 846751503984590856) (lf 11342766217) (lf 11342766217)) (lf 12396644407632502292496) (lf 139105000128700) (lf 11543085084)))) (node (node (node (node (lf 1597587) (lf 1135019264605519900) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 738667313292935180) (lf 59926403964941) (lf 59926403964941)) (lf 729171) (lf 3227907)) (node (node (lf 13624270987) (lf 9298077847537477845046) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025196665124454420) (lf 801722104780570644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8389402717) (lf 3227973)) (node (node (lf 99516071190661) (lf 116008007073806) (lf 99516071190661) (lf 99516071190661)) (node (lf 1423171020843745308) (lf 801731996895559718) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 1646761) (lf 3383707)) (node (node (lf 6509797401) (lf 122608163848252) (lf 6509797401) (lf 6509797401)) (node (lf 15772262603) (lf 882808888305942588) (lf 15772262603) (lf 15772262603)) (lf 16712130791) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 139648580960286) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 76973062160396) (lf 103915460010125) (lf 103915460010125)) (lf 1827015) (lf 3375389)) (node (node (lf 7527046280383705464964) (lf 136353267253326) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930803) (lf 81372451274772) (lf 34638441930803) (lf 34638441930803)) (lf 1827023) (lf 3342673)) (node (node (lf 12282175639) (lf 950362886474530852) (lf 12282175639) (lf 12282175639)) (node (lf 139650796011678) (lf 91268055695398) (lf 139650796011678) (lf 139650796011678)) (lf 69826438291503) (lf 100060054863900)) (node (node (lf 88255274414891845003001860) (lf 134155384815724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 990904631520952460) (lf 8590835792) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712114393) (lf 756688302966538264))) (node (node (node (lf 13355835527) (lf 113261241024556) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 738668407972724750) (lf 1466419) (lf 1466419)) (lf 14564368585) (lf 3211559)) (node (node (lf 927820697673220230) (lf 1004379691844468744) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772715033) (lf 801730897383931940) (lf 31339772715033) (lf 31339772715033)) (lf 1990891) (lf 3408225)) (node (node (lf 972861642219094152) (lf 122606687453222) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 93465736773674) (lf 117111747289221) (lf 117111747289221)) (lf 68727597867093) (lf 12080930868)) (node (node (lf 1035927981128999074) (lf 738665114269679624) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 999912930287337614) (lf 70926889558125) (lf 112160387203096))) (node (node (node (lf 110511187370117) (lf 113261777895476) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538661834789) (lf 738671706507608084) (lf 33538661834789) (lf 33538661834789)) (lf 2056413) (lf 3162419)) (node (node (lf 9731956877) (lf 950357387305697292) (lf 9731956877) (lf 9731956877)) (node (lf 12819259547) (lf 846766897147379748) (lf 12819259547) (lf 12819259547)) (lf 16443547813) (lf 3252619)) (node (node (lf 1302559) (lf 116010423156786) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 103361341259832) (lf 44535120453641) (lf 44535120453641)) (lf 136905641074869) (lf 16644333688)) (node (node (lf 1384613) (lf 6936615359831718608908) (lf 1384613) (lf 1384613)) (lf 1728707) (lf 139104597278908) (lf 6442827804))))) (node (node (node (node (node (lf 1138821) (lf 13422362652) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 9002677717688710758412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 102762974726248130400632900) (lf 115457138711701987074490430)) (node (node (lf 7379454313395251101828) (lf 139650057355316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64324987412501) (lf 9002749779680795328532) (lf 64324987412501) (lf 64324987412501)) (lf 1826971) (lf 3408183)) (node (node (lf 10134659219) (lf 950363984375562252) (lf 10134659219) (lf 10134659219)) (node (lf 855787295240175770) (lf 855774096402137124) (lf 855787295240175770) (lf 855787295240175770)) (lf 1892519) (lf 3473785)) (node (node (lf 999886538786652302) (lf 122608297689144) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12101460473106039095304) (lf 107759387836472) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9298276040563618513108) (lf 17047249022))) (node (node (node (lf 2483101701) (lf 94568603549726) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 6567806579146423091212) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 581655) (lf 3293449)) (node (node (lf 42334217707533) (lf 136352864600136) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 81369229623316) (lf 134702322573461) (lf 134702322573461)) (lf 8389369933) (lf 3244363)) (node (node (lf 954846693886673028) (lf 116008409301012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139100905971885) (lf 91266713321510) (lf 139100905971885) (lf 139100905971885)) (lf 7315742763) (lf 878285499884830736)) (node (node (lf 352291) (lf 122608298065982) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 103362683600956) (lf 1679437) (lf 1679437)) (lf 17114783927) (lf 100065222246416))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (node (lf 61027123585067) (lf 846753703007846412) (lf 61027123585067) (lf 61027123585067)) (lf 2023575) (lf 3359007)) (node (node (lf 43433863553039) (lf 138552693194836) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 747687703466000420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 876647) (lf 3490133)) (node (node (lf 12282159239) (lf 116009483239460) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 846770192461004842) (lf 1663171) (lf 1663171)) (lf 1990771) (lf 116559171977244)) (node (node (lf 8412526040113757855906) (lf 6051162634893771505672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 44535523106831) (lf 17114833147) (lf 1116976278524887064))) (node (node (node (lf 40134926016521) (lf 13422362670) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170899) (lf 6936741461720796839950) (lf 12148170899) (lf 12148170899)) (lf 16711884953) (lf 3162411)) (node (node (lf 9346855575561) (lf 950362884595482632) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279119897) (lf 801730902215770148) (lf 66524279119897) (lf 66524279119897)) (lf 8929278100447367282850) (lf 3195235)) (node (node (lf 2080612379) (lf 950362886877184042) (lf 2080612379) (lf 2080612379)) (node (lf 8412670172895966150788) (lf 882803388063350834) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727329300565) (lf 13423370312)) (node (node (lf 31338833174565) (lf 765686707202113544) (lf 31338833174565) (lf 31338833174565)) (lf 44535523123217) (lf 114852675792889672658419772) (lf 138548666662936)))) (node (node (node (node (lf 1138823) (lf 786460) (lf 1138823) (lf 1138823)) (node (lf 1053936882281627786) (lf 6567779557548658819084) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 121510330671253) (lf 140204511576254)) (node (node (lf 2885787659) (lf 113261912113206) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 6567806583544469602324) (lf 31339638464533) (lf 31339638464533)) (lf 2056395) (lf 3178813)) (node (node (lf 1220629) (lf 116007872856076) (lf 1220629) (lf 1220629)) (node (lf 1126003272882405530) (lf 90168544067620) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1892553) (lf 3375485)) (node (node (lf 8191210140077751713934) (lf 134154579509304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564270277) (lf 8590590008) (lf 14564270277) (lf 14564270277)) (lf 9298262528114529304756) (lf 138551552344160))) (node (node (node (lf 4630618117) (lf 109961766567966) (lf 4630618117) (lf 4630618117)) (node (lf 11611234445) (lf 765688909715030028) (lf 11611234445) (lf 11611234445)) (lf 1827033) (lf 3260685)) (node (node (lf 81000834017453136196747268) (lf 116561923440716) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702322458773) (lf 846758101054357524) (lf 134702322458773) (lf 134702322458773)) (lf 16980353237) (lf 3457357)) (node (node (lf 954862087250813060) (lf 116008409890836) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216672815) (lf 7231970444888118886438) (lf 69823216672815) (lf 69823216672815)) (lf 137454725709994) (lf 10939924496)) (node (node (lf 1400995) (lf 116011630952516) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 103362683846716) (lf 59928551661581) (lf 59928551661581)) (lf 13872528070710259515480) (lf 116557896908816))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585039) (lf 855760903604781068) (lf 61027123585039) (lf 61027123585039)) (lf 8120901717) (lf 3178789)) (node (node (lf 87420906365067) (lf 17046683744) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974220161190) (lf 765702100364902436) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1990885) (lf 3424599)) (node (node (lf 3825410069) (lf 116009483632676) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115941660810297348) (lf 7231970447087142141994) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443662515) (lf 10940039198)) (node (node (lf 1368103) (lf 6272559592575707807752) (lf 1368103) (lf 1368103)) (lf 100949364644900102929465358) (lf 17114816755) (lf 94568200896536))) (node (node (node (lf 79791760605864921497911300) (lf 786478) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308920467) (lf 846754800640425998) (lf 16308920467) (lf 16308920467)) (lf 1007691) (lf 3326251)) (node (node (lf 44531361898505) (lf 116007604584456) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819341483) (lf 90165322645540) (lf 12819341483) (lf 12819341483)) (lf 7852564549) (lf 3178861)) (node (node (lf 1269907) (lf 116009886122026) (lf 1269907) (lf 1269907)) (node (lf 13893181639) (lf 97865125265458) (lf 13893181639) (lf 13893181639)) (lf 139104664576213) (lf 13826023502)) (node (node (lf 1333096278779019272) (lf 74774038904840) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 53331750395921) (lf 139105067245757) (lf 927828389891653660)))) (node (node (node (node (lf 1204363) (lf 109957605818396) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 738667310071709708) (lf 59926403964965) (lf 59926403964965)) (lf 9003002018649834406036) (lf 70927023841377)) (node (node (lf 11476770955) (lf 138550679928886) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299813) (lf 801722101290909716) (lf 64325524299813) (lf 64325524299813)) (lf 1810525) (lf 3350935)) (node (node (lf 83417800140907063963435012) (lf 1004393985898496014) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570810925) (lf 90168544313380) (lf 68723570810925) (lf 68723570810925)) (lf 1876137) (lf 3473789)) (node (node (lf 6509813785) (lf 950367286131720252) (lf 6509813785) (lf 6509813785)) (node (lf 5302231115) (lf 855787290675888188) (lf 5302231115) (lf 5302231115)) (lf 8523800631) (lf 79171279880208))) (node (node (node (lf 10000343173) (lf 10603986974) (lf 10000343173) (lf 10000343173)) (node (lf 12684992677) (lf 9002812825677532119052) (lf 12684992677) (lf 12684992677)) (lf 1728711) (lf 3522833)) (node (node (lf 112711552868493) (lf 139651667968076) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857884217955877012) (lf 9002866873271107174420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778319) (lf 3490127)) (node (node (lf 10268893331) (lf 90165523972132) (lf 10268893331) (lf 10268893331)) (node (lf 17114325175) (lf 846767998001184806) (lf 17114325175) (lf 17114325175)) (lf 13429720636300764741676) (lf 878301993096364056)) (node (node (lf 88253503491431971867082756) (lf 14161018960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713566560397) (lf 107760730112068) (lf 112713566560397) (lf 112713566560397)) (lf 13872528070710259286072) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (node (lf 1417361) (lf 76974404763660) (lf 1417361) (lf 1417361)) (lf 6510288921) (lf 3309861)) (node (node (lf 113810124972175) (lf 1135020364117311566) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772813353) (lf 765702103854563364) (lf 31339772813353) (lf 31339772813353)) (lf 1990887) (lf 3490139)) (node (node (lf 84122774184073) (lf 1004406082137194534) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377215173) (lf 846770197024440362) (lf 125908377215173) (lf 125908377215173)) (lf 2007157) (lf 1335342)) (node (node (lf 88859811084653856798556166) (lf 738665109437841416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122059683872966) (lf 2056427) (lf 7379517368183718068248))) (node (node (node (lf 84122371432581) (lf 100067638165556) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638579237) (lf 78073916162062) (lf 31339638579237) (lf 31339638579237)) (lf 1827037) (lf 3457327)) (node (node (lf 5435957257) (lf 1004392886252634124) (lf 5435957257) (lf 5435957257)) (node (lf 12684976283) (lf 90168543871012) (lf 12684976283) (lf 12684976283)) (lf 1876165) (lf 3285391)) (node (node (lf 4093878285) (lf 950362887414054962) (lf 4093878285) (lf 4093878285)) (node (lf 8486430125394151096454) (lf 1098976173398786098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104933028021) (lf 1335392)) (node (node (lf 1384615) (lf 846751504118808584) (lf 1384615) (lf 1384615)) (lf 12396644407632502259728) (lf 1139548161054572732) (lf 94564442800156)))) (node (node (node (node (lf 7158066364012550996100) (lf 113256140750876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 747674507715854348) (lf 33538124849165) (lf 33538124849165)) (lf 729159) (lf 3252619)) (node (node (lf 13624500363) (lf 112163608428616) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593222676) (lf 9002812830075578630164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6510321693) (lf 3342661)) (node (node (lf 117108257235077) (lf 122605076840462) (lf 117108257235077) (lf 117108257235077)) (node (lf 1423205656064065580) (lf 846767993437749286) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 16711753897) (lf 3408255)) (node (node (lf 6509797393) (lf 1098994320172548156) (lf 6509797393) (lf 6509797393)) (node (lf 13758980235) (lf 882808888440160316) (lf 13758980235) (lf 13758980235)) (lf 16712130743) (lf 7527028265980833103888))) (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 1098955282677432332) (lf 846771849111306380) (lf 846771849111306380)) (lf 2023647) (lf 3391773)) (node (node (lf 918828891648401546) (lf 138552290541646) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772796967) (lf 1098959681529741332) (lf 31339772796967) (lf 31339772796967)) (lf 2089183) (lf 3375445)) (node (node (lf 10671546515) (lf 1004406082002976804) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 1098969577134391334) (lf 565315) (lf 565315)) (lf 69826438094895) (lf 286748)) (node (node (lf 88255274414894044026257412) (lf 14161018988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713499443340) (lf 134149009473616) (lf 112713499443340) (lf 112713499443340)) (lf 136905708437720) (lf 774702701744455704))) (node (node (node (lf 11208417415) (lf 11543511084) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158069854242) (lf 6936714440123032567822) (lf 11289920813158069854242) (lf 11289920813158069854242)) (lf 16711885013) (lf 3227943)) (node (node (lf 927828394321764490) (lf 1004392885984198664) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 66524279136297) (lf 6936777502612443775012) (lf 66524279136297) (lf 66524279136297)) (lf 1925315) (lf 3440993)) (node (node (lf 118757524684948) (lf 116009617850406) (lf 118757524684948) (lf 118757524684948)) (node (lf 8412670172896167502018) (lf 93465871220778) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727597867061) (lf 13087703092)) (node (node (lf 1035920284480454790) (lf 747672308692598792) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 44535523156041) (lf 70926889558077) (lf 113259898847256))) (node (node (node (lf 92919001391241) (lf 116560312827956) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834773) (lf 6936714443421567451156) (lf 33538661834773) (lf 33538661834773)) (lf 1810587) (lf 3277107)) (node (node (lf 9731956873) (lf 116007872430092) (lf 9731956873) (lf 9731956873)) (node (lf 12819194011) (lf 846766897281597476) (lf 12819194011) (lf 12819194011)) (lf 15369543845) (lf 3375481)) (node (node (lf 2080563215) (lf 122607492923442) (lf 2080563215) (lf 2080563215)) (node (lf 44535120437257) (lf 1098981670956531768) (lf 44535120437257) (lf 44535120437257)) (lf 139104664461525) (lf 16644595832)) (node (node (lf 11342749833) (lf 6051198665889813790732) (lf 11342749833) (lf 11342749833)) (lf 1990867) (lf 2089087) (lf 12080021532))))) (node (node (node (node (node (lf 1204357) (lf 13690830876) (lf 1204357) (lf 1204357)) (node (lf 10994736873683535806474) (lf 666609719254876172) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 102762089264516544363790356) (lf 115457101795695841518534718)) (node (node (lf 7379454317793767399558) (lf 9298077846437966217268) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538930286629) (lf 738671711339446292) (lf 33538930286629) (lf 33538930286629)) (lf 1728715) (lf 3424567)) (node (node (lf 10403094675) (lf 1004407179904008204) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065187498) (lf 855774097744314404) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 16577781927) (lf 3506553)) (node (node (lf 999903581552459926) (lf 14160855096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101460473106039078920) (lf 1098986069003108408) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 9298276040563618513076) (lf 954873085252239432))) (node (node (node (lf 4630585349) (lf 10603577374) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 765688906225369100) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 974871) (lf 3326217)) (node (node (lf 42334217805837) (lf 138551887888456) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 81371108671508) (lf 103915996881045) (lf 103915996881045)) (lf 6241755165) (lf 3375437)) (node (node (lf 954862087250813074) (lf 950362885400789012) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138551150149804) (lf 1098969576328593446) (lf 138551150149804) (lf 138551150149804)) (lf 7449960491) (lf 107212047613968)) (node (node (lf 417827) (lf 116011228463166) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 103361475870780) (lf 59928820162629) (lf 59928820162629)) (lf 16577781943) (lf 109960827043856))) (node (node (node (lf 7231862348606289805445) (lf 109962437656616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049810447) (lf 846753703142064140) (lf 61026049810447) (lf 61026049810447)) (lf 9076798002143725928598) (lf 3408159)) (node (node (lf 25840603750411) (lf 139652204838996) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407757334) (lf 747687705345048612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 106994141370981130044981282) (lf 3539285)) (node (node (lf 6715326495144419672198) (lf 116009483468836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1613893) (lf 93465736577066) (lf 1613893) (lf 1613893)) (lf 7852679219) (lf 116561319460892)) (node (node (lf 8412490009117514285188) (lf 6936606350433440595976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 61028331806735) (lf 16980599027) (lf 86871619387416))) (node (node (node (lf 40134926082057) (lf 13690830894) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308936883) (lf 765690009226657806) (lf 16308936883) (lf 16308936883)) (lf 761931) (lf 3195179)) (node (node (lf 1140973581) (lf 1004406080123928584) (lf 1140973581) (lf 1140973581)) (node (lf 66524279021593) (lf 846766893926121508) (lf 66524279021593) (lf 66524279021593)) (lf 7852630117) (lf 3228003)) (node (node (lf 10671579283) (lf 950363986388828202) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 97861904039986) (lf 1630279) (lf 1630279)) (lf 68727329169461) (lf 13691543628)) (node (node (lf 22542605918217) (lf 6936741458422261956616) (lf 22542605918217) (lf 22542605918217)) (lf 53331750412305) (lf 114852675792889672658288700) (lf 139648178307096)))) (node (node (node (node (lf 1204359) (lf 16643981340) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 738667308461096972) (lf 1417261) (lf 1417261)) (lf 134704470204565) (lf 140204243140798)) (node (node (lf 2885804043) (lf 116560447045686) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 765693304271880212) (lf 64325255864357) (lf 64325255864357)) (lf 1663131) (lf 3244349)) (node (node (lf 29139004497941) (lf 122604942622732) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372394033306) (lf 90167336337444) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1892521) (lf 3391869)) (node (node (lf 2080612377) (lf 14161018936) (lf 2080612377) (lf 2080612377)) (node (lf 13490495625) (lf 134148204101688) (lf 13490495625) (lf 13490495625)) (lf 9298276040562678857908) (lf 83572547584016))) (node (node (node (lf 2483200005) (lf 112160789856286) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 765688911057207308) (lf 103915460059301) (lf 103915460059301)) (lf 1777863) (lf 3293453)) (node (node (lf 81000834017453136398098436) (lf 13690994764) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 846776247694688404) (lf 9002857866071852417044) (lf 846776247694688404) (lf 846776247694688404)) (lf 16980353229) (lf 3359055)) (node (node (lf 1237015) (lf 122605479657492) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 846767994779959334) (lf 69823216672799) (lf 69823216672799)) (lf 68726792478765) (lf 9664225296)) (node (node (lf 1466531) (lf 1098994320709419076) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 1098981671762296892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13872528070710259515448) (lf 9664462864))) (node (node (node (lf 2617368583) (lf 11275075624) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 882782501369053196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 5973385241) (lf 3195173)) (node (node (lf 113809185431691) (lf 138555109113976) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974220161174) (lf 6936741473815424745508) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1876163) (lf 3490135)) (node (node (lf 31337759285257) (lf 122606553399332) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943859833552900) (lf 846770193803214890) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577880243) (lf 13087522846)) (node (node (lf 30239724216359) (lf 6936642379230459625480) (lf 30239724216359) (lf 30239724216359)) (lf 100949364644900102929432590) (lf 17114816747) (lf 10200924184))) (node (node (node (lf 79791760605869319544422404) (lf 16643981358) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929043885775664726162) (lf 846754802519474190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 614427) (lf 3391789)) (node (node (lf 1140957193) (lf 122604674351112) (lf 1140957193) (lf 1140957193)) (node (lf 16845889725) (lf 90167201693732) (lf 16845889725) (lf 16845889725)) (lf 7852564517) (lf 3244397)) (node (node (lf 1269899) (lf 116009886138410) (lf 1269899) (lf 1269899)) (node (lf 13490512007) (lf 9002857882564526833714) (lf 13490512007) (lf 13490512007)) (lf 139104664576181) (lf 14228414548)) (node (node (lf 11342766245) (lf 74775381082120) (lf 11342766245) (lf 11342766245)) (lf 53331750363153) (lf 139104664395965) (lf 11274616860)))) (node (node (node (node (lf 1335435) (lf 927853678659469340) (lf 1335435) (lf 1335435)) (node (lf 33538124898317) (lf 738667311950757900) (lf 33538124898317) (lf 33538124898317)) (lf 9002984002601856041108) (lf 70927023808609)) (node (node (lf 13624254603) (lf 139650191573046) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299797) (lf 6936777493816350752788) (lf 64325524299797) (lf 64325524299797)) (lf 6510321749) (lf 3547567)) (node (node (lf 99516071190675) (lf 950352989393338382) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570810909) (lf 1098968477622763556) (lf 68723570810909) (lf 68723570810909)) (lf 2040009) (lf 3506557)) (node (node (lf 6509813777) (lf 116011093852220) (lf 6509813777) (lf 6509813777)) (node (lf 99740291179273090748661770) (lf 855787291883847740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130803) (lf 1134986279256293392))) (node (node (node (lf 11074084997) (lf 136350046027806) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 882782497342423052) (lf 11611185293) (lf 11611185293)) (lf 2023635) (lf 3277077)) (node (node (lf 774698310208405636) (lf 116562057658446) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319459988) (lf 81372451045396) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1040479) (lf 3539279)) (node (node (lf 10671562903) (lf 116009483042852) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 855775197255942182) (lf 17114325151) (lf 17114325151)) (lf 110016824868412175078228012) (lf 10939990040)) (node (node (lf 88255274414894044227608610) (lf 14160871532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 121509793800333) (lf 107760730341444) (lf 121509793800333) (lf 121509793800333)) (lf 13872528070710125068344) (lf 7527172381168909221904))) (node (node (node (lf 13355786375) (lf 11543101484) (lf 13355786375) (lf 13355786375)) (node (lf 1384593) (lf 1098955283483230220) (lf 1384593) (lf 1384593)) (lf 8120901705) (lf 3326245)) (node (node (lf 113810124955787) (lf 1144050653250650208) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772813337) (lf 765702103988781092) (lf 31339772813337) (lf 31339772813337)) (lf 1892547) (lf 3318163)) (node (node (lf 119307280490633) (lf 1004407181648838694) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111478853765) (lf 855777394937020458) (lf 117111478853765) (lf 117111478853765)) (lf 66528306159701) (lf 1597486)) (node (node (lf 88859811120685952352403462) (lf 6936714436824497684488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122059683872910) (lf 2072701) (lf 7527091320773662916632))) (node (node (node (lf 110510650499205) (lf 7527091336166825705524) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339638579221) (lf 6272631656766815633428) (lf 31339638579221) (lf 31339638579221)) (lf 1810643) (lf 3506479)) (node (node (lf 10035389073414974177288) (lf 950350790235832332) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16845873323) (lf 7231970443788607258660) (lf 16845873323) (lf 16845873323)) (lf 1876133) (lf 3342703)) (node (node (lf 33537050976269) (lf 950363986925699122) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 1098976174204158002) (lf 1646665) (lf 1646665)) (lf 136905641205973) (lf 786499)) (node (node (lf 11342766217) (lf 846751505326768136) (lf 11342766217) (lf 11342766217)) (lf 696403) (lf 139104999932092) (lf 376860)))) (node (node (node (node (lf 1089541) (lf 1135023662652096540) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 6936723446222775697420) (lf 59927477723173) (lf 59927477723173)) (lf 974937) (lf 3285391)) (node (node (lf 7453250302387237781643) (lf 113263120072776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 801722106122747924) (lf 103915996995733) (lf 103915996995733)) (lf 6241820749) (lf 3408201)) (node (node (lf 117110136316053) (lf 122605077004302) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 855775192826708006) (lf 12685058221) (lf 12685058221)) (lf 1117019166727536808) (lf 3441023)) (node (node (lf 6509764625) (lf 1099000917242314812) (lf 6509764625) (lf 6509764625)) (node (lf 15772278987) (lf 882808889648119868) (lf 15772278987) (lf 15772278987)) (lf 17114783987) (lf 94567664025616))) (node (node (node (lf 13221601413) (lf 11274666024) (lf 13221601413) (lf 13221601413)) (node (lf 34637770743847) (lf 76974404337676) (lf 34637770743847) (lf 34637770743847)) (lf 1826967) (lf 3440925)) (node (node (lf 918828891447050372) (lf 139651802185806) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930791) (lf 6272640672762163413028) (lf 34638441930791) (lf 34638441930791)) (lf 1826975) (lf 3391829)) (node (node (lf 12282159251) (lf 950363985986175012) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 801734195918815274) (lf 614467) (lf 614467)) (lf 13503516619794991923246) (lf 1335324)) (node (node (lf 99517413531813) (lf 14966325356) (lf 99517413531813) (lf 99517413531813)) (node (lf 120960038027404) (lf 8590835820) (lf 120960038027404) (lf 120960038027404)) (lf 8523849851) (lf 810731499300290584))) (node (node (node (lf 13356032135) (lf 139649520484396) (lf 13356032135) (lf 13356032135)) (node (lf 11289920812058490978322) (lf 738668411462385678) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 14564368537) (lf 3260711)) (node (node (lf 927828394321764486) (lf 1004393985495842824) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524279136281) (lf 801730898994544676) (lf 66524279136281) (lf 66524279136281)) (lf 1925283) (lf 3473761)) (node (node (lf 972861642219094152) (lf 122606687617062) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7822338331541218279556) (lf 93467079180330) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528306045013) (lf 12215148598)) (node (node (lf 8486322021408760414342) (lf 6936723444023752441864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 53331750412365) (lf 70926889492541) (lf 116558433779736))) (node (node (node (lf 110511187435657) (lf 12080382004) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299827) (lf 7231862348601457147924) (lf 64325524299827) (lf 64325524299827)) (lf 1827027) (lf 3326259)) (node (node (lf 9731940489) (lf 122604942196748) (lf 9731940489) (lf 9731940489)) (node (lf 16845889707) (lf 9002857874867945439268) (lf 16845889707) (lf 16845889707)) (lf 7449927719) (lf 3408249)) (node (node (lf 4228112407) (lf 116011093688376) (lf 4228112407) (lf 4228112407)) (node (lf 12101460473106039095364) (lf 103362683437112) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 139104664461493) (lf 16912769148)) (node (node (lf 1384585) (lf 6567707499954620760076) (lf 1384585) (lf 1384585)) (lf 1728659) (lf 115457138711704186634747998) (lf 12214255644))))))
set_option maxRecDepth 524288 in
private def p22258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33761998143059d1c261a383bc8d8b159c362469b8e121a6a62fc07f026e2f92362c3f709520c5c62f469f8d8a1c5a1c0c36917ba0e0434f86a899b704ec0af4c5f8bce044c62f4cd98b3216f42b58c4c99af32942d94cd5819a034400e4cd385ba164c2d84cad8b22184c2df84a9062e157416685e6990f047c65645c98352321a2e3c5c90b8e1392350c7030d4133462ba85f28c871a5c3214ccf826e01fc0ad47198e3612dc38c8600999b15d42de4ccb85ba164c2da441588be1052664c0b30039101e1fb840690b3117442c4cc783520ac2660c503088d16062cc85bc88230ac466082b2866b0cd420844158b021052662c16f073a124a61dc4bd18751d4642e81930ea1330602081c699770db41ea4c85872231de221815a8d8b1b8c36246358d2e18d2357c71b0d5d217e2e5832118e9216e01980b6904b0cb465e47518ea2209242cc3f91909215e1fb844d0226158c25184088f9b0fe463b450987f214223a8c85d1982315442e8751197e1f323cfc433088a16f23a8c16b0f9a20f442c8857039e0ca442f8595026e1d4425984bf033a06143cf80c301aa32ec42d4b39895e17c23a8c13710b21d4425f819d030a1e7c06a80d103b2215c42f885b0a7a20f40e784c1167131160ce879e88230984622435586aa1042661c4bd0b32182a660c7cd18830cdc25e8c40990b15cc6424cbf897e310220ac3f9095a105235ac137097e06140b0815d019a045c65146798d2e19e2343c4b70d121a1c37187030d6a1c7c1e6846d0c0d32f60e782c6997714f43028cb9849e32de39086758df219d23e6c19b0f990806100830c8e1f0fe420a42cd8b620b343874cb5994a16c2659c4bf028605ac0c64cb18732124a657c11900390b3638886fe85970b2c22282cc995b04ec655c45f02b932a61fb855b081130ee19a8c3a994f01fc5f24ca597c21bfa651c07500e2007262ac4bf18a93286231815c993f0fdc1a48404993b16fc63146838e361a0a64dcc6b0df932661b486c98e361b242144c978b3e168c2724c958e421ace37c86b28beb160425685f49927113425483f70ab6179c0b9840897a312fc19b8bd0882b047c20a4c9184c20aca647c3fd092532365e6801c991716742de4c898a2213942e485f0990f13dc0e24c85895a1052641c7030d0d32062cd859709c9173e2e785cd09c931fe01d8123002a02fa63ec3fd0b9a154a601c3f91805184625e85d1066e184263dc3f90956105263cc3f9082931de1a884108dc30fe4208436f8dc61b82044c14106de111a043c08700060222626c511189915e62b5857909c931d6130830898e711940ae4c7188ca312a628c169019a061235fcc510d7d31be09c801c98db1b64635c71b0e3131a62e58c67895e17da632c59d028609841674c63896e1654197860098c31c443874c5f8e26315c20446c18d82179c381871298bb0e1c62dc6bf0d3f1c4434f4c5988ca313a62bc7030d813156199814317a1314e3878c518e221c7231cc6bf0e2218e2627c13702b931362cc84bd0a1613942e78608989704ec0ae4c498ad215c4272464b8dc6192a31ec7110c79311e37086e30e0d311609d85a5059d310e2df85e6988304dc5e84c3f8af630f622e85bc837300c40dc450989560d4420945078a12141c2234c3b8ba216943054c13835614246094c3989be134c02a81dc986f00ec05f4c3580762f3405b4c3388860e42618c4f9081e163a1c4c4f50712147a0e9c0fb016d030615f84ff03a502f605e8005018130be232815e985b11140af4c2b8a4e091c0478204985314140fa86f08d231bd43484c27833a1f0a612c08f048208120e9c1a103ca09240e94c23813208321a7c33d075a0d3a610c493179a0ed405f4c1f8cca193232cc6590c99307601d812298370dbc00e4c19811a02b2206c40d0255305e22d8446982b010c207812a9827017c0ef4be980862fa2322c16f02da007230ec6690c3a1912608c16d0611303e0d182bd04b91c2637d86ee8cf71c2433d45fb891a0efa2f9c5f308f617ea18dc17506350d961a08364981b017c2234c0b835200f411d81c28de301640ee46218c421bc232cc7090cb119760d4804509fa072230ec61d0cb91bae26386210dd5080e2928202981315342c346678cb61c2c33343c383de06a433e81c70992132c1e1467d800600140ee84d30419187e30f867c980f0d0402284fd06c130161a0804509fa0d8a601c45d082d19963848664980304ec22f816087870774006820c877b0f0c23c83bc8c5f1b5c3174bff8df61a6a5fec1a9008a13f40e34bfb846e2fe601e80b697ef1bbc328c6fb0ca12fd6275802f03791b9e30e86e7098d2fce33287090dd919160d2804f0482075206fc71b0c89037606e800d01bd2fc616e82e70fa51a8e38286f90d452f6e25d8bda920f025411680b687130e341c48446920b241448384468a5314a41064bef861a2fb62ea85d309c92fae0b4801c97d30d0420784f906c92f9e231815e97cb118c0b04be38db62f8638886be97bf1b04381863e97bb0e541d846238c461ad25edc36d07b12f662e8860c97af172c2fc4bd587320ee25e9c46502c10c1e2d384e482c714ac249415982c610cc0ac4305860e12441824bd182d6061a5e7c7e311260b5c4404bcd8126025c2494bcb89be132c02081ca979304241374bc7834206e25e2c03b0171) (q (ReplayFast.packedGroup 6 0x2f346d080b6953b370c54e8ae3052229e254ec28f051a2a726e1cb6b152a0a6456d4dc1807604aa6dfc0090016325a6dec4a7014e05e22bec4ad0afa17c26ddc499098536e624c83e9098536de06c80d7003936d604880b89b67010402284129b630e8400e450988b614226d0c03b007e104a681c53d06d20e54681860699ab368466a8beb9b42062c0c4814117d536be04880da8d570d241b4849717ba1aac350837e9b5b1aa46d5c17117b936a624683b89b4f05ac0c44da586e6034c1ed4da389b6162a6c0c5911b0136860b3813d030d367e13f82c49b3b357c1a54d9b872a0f32672c14119c9366623881789ab335642da4c99896a32626cbc44d19ae102255ac56715693656328862a828f14c42f44105820a051a6c9c0411b2313ec0e54d8f9a521a126c6c04306c9362e3028c6d98da130a281c49f081114062818501088d362624b84089b0f171c6c2c4f30be5360630b8d808e331c642614d8381aa06126c0c4971a5935fe2b1849f1a59270e4df85e1138535f61a484069af71a7c6214c9b8b7e326c3004d798b62311e62384c29aef0c2429483049aeb00141064d73841613926b8c44d0ab612846964d6f8afe17ca38cc7190db104b625783b8824f04b400381269adb09ac130858c9ad7026400e43978dce0e5a68accb304c20c1468a83089ad316fc3624d67812a08326b2c3450925358e2e7860890bf05ac42f4d61807a072a6afc69d0cad16ce2c982d90b6505a60b480d703090dd61ba84469abb10146adcca50b5911ce2df8473193935663528706885304cc64e859508521c7a648c3211921355e26a85868a97152c2c34d55812202da6a9c2d90b61354603181609a9f0db41ea4d4d827605826a5cc510dc50ece23683b28d9b0e543664d498b2e154a616c4311859351e24783be988b00fc42ec4f906c51fce1b487028ea321743f98c450ea133f624b844907d20d2467e4d4581a60072622c2571889350e2e583210bf1350603e81589a7f171469ec5990c1134ee03e81609a7309ac2a94c77885e31da69bc59519b134d627e83649a6711140b046df8d661b7a698c13702c134be19c818698bb0d2424f8c5d080d34b665a84089a5700fc1b04d119a221c82694cbe10811349e2d283390c1534962e384929a47109c2d84d21807200cc1de4d1f88de0ec268ec03b016d346e23685fe9a330d5c1c84d1789ca344e1cf83d488b311646894d158baa308a689c2e51959344635983cc9a1f16fc2c885fe9a1b0c0c2494d0b802a048a62dcc5b0809309609f8c2499c333842024d0986da0f6a683c39d077534161b483ca8dd30e6c2494145828a1ba25f1cbe30809340e64a83c89a03052c4f64cff879e32543014cfd880e2f8436d84c288e711cc3914cfb820e0612672c13d0039338e2c88cd98b7e1802644c16b03093096131810a97eb13e41b04825994a10122c7c39907a916262c784cd0b111c6e1ca83ca8e23011427e81ca8e1717143044703872a0f22380c26105951bee370804306c11be61cc83da8def00d401c841280af015c22346f586b21b82374c13f00391b962858c888dc7117c67146d788ca336236ac59510491b4e14b8ce4837313c40dc4089897e02221a7c1a31849080e274834e834b0694101467d835a19f234bc1a117e907460d181d084bb069c12e425f834e097a0eac1a303a9075e0d181d6840b06941024207834a081a1a5c33d06950d3619e834c836f06840db41bd834206f21e5c4b5079510261fb8408880b0fdc20244c38966130a300c4b70c01060625c81808c0712dc30145ff896e17fa303c4b70c0d0f4625a83d0879f12d41e743c9896a0f221e6c4b5079906ee0d081ba836b06840da46818d2e1a02239c6e308e51a9637186a48c831b8c32040018df60002367c70b0d9d193e385864e8d5b1be435646718df219c2331c6f90cc510a638184288da31c0c38046cb8e221b2a354c7110d5119be388866e8d9b1c6c36646958d2a1bda35dc6950d751a7634a869c8c631b5c31846258dae1892345c6f50d1518de37a8636898f1ba426346cf8dca131a239c6d508e51b3636884728d971b4c23944298d9a10a2352c6cf0851186e3658428872f1a941cb40018c3600023e6c45b09561f3267cc137030d181625b860486ab12b41aa4ced897a33b2667c463199d30ae0d28c2a984706b461146f183561bc2294c1ad0a512f6625e8bd8839706a40e541c9835207221aec34106b90d8e1a083628aa70ff42a9410b87fe042a0e2c1a90389071e0d481c6838706a40e141df8356077a0f0c1ab03c107760d581dc83b706ac0ed41d98356076220cc3f90831104e1fc8412882f0fe420b43a3868a0e8a1afc34106bd0d861a0836086eb0d0c1ba420d835a08321ebc4bb07ad0f5625d83d487b312ec1ec43db89760f6a304c4bd0c11183625e860c84df06bc1374bc9835e2f2267bc13b17a5062e25f818a830b12fc0c24187897e061a305c4bd0c15183e25e860e99670ccc6594cc38b8a330a63ec59f18f930a60d58c28878708a41e14cf5826a056a679c5bd0a16165c644418d897e0632678c399077d33be628801c831312fc0c44c9b993616c21aac3f90afa0d52676c5a30c1133ae280851e99d311140ae4ce789760db42234ce585220a645734ce382ba058408c8ca298a312fc6284ce1868e0e4266fc38b088d) (ReplayFast.packedGroup 6 0x16441668c429c4305ac25f85cb095e124a70fc13702c231446514ba9872a2b7a588c7810c321df257dcb1115f60a2c14a8aee95f72dec5d4828f15f52c465c78b11050e2ea2360c4490942156c30c86c10811387638e8c611885386e1a084e1099e117c20986e1023e161a70cc155088d385e54e8aa904ea2a1270ac4910bed384e0c987269c23002c00c812d017d38360d88a11043e285a6fec2fd092537ee2e585f6825b0d041a2812c98730d041a1807f08c60e424e1c77d0c2e1e124c9c34506860f524afc3250be5252e0fd8410929307ec4d2491f88ca0fec1a1859d0276111a48cc73903361d0a2c0c57508ca1602487c76906921dc2477c0cf07420f6a475c449098517ae20783628bcb179423485ea91d30fac45140e7890a120c07389928f8f21b4439861710dd176e28281ef09ee071c00181dc81cf039c2428483061211d424185f7087e10b448f88e90bb60a940ae425d91a214f445d40e781ce1d443e383c308ea120c2fb88eb13860974073843f085a240c04a820d18720584477895f03d605443e448eb8f8e0f0c12e891910a623ac4a549039292240c47a821f121d1f1e17c8dfa84bb12f425f825d087e10b40f981610f8d26064df89a3043e253a3e3c7c7130237f2705c1af035a0c324aac52d09c9239e473893d03ce2552704c261067537e6269820c934b13dc4a0c03d038d24164a0843b087a10fc21689a51209097612e833a9be70aac2de46ab814e115c3554de589ee378e0fe899b806e071a4a4c949044208744cd40698caa18940344949927a088c4a449a5844226920cbc197101931d621f842d02b91f1e25f89310f8e20d255ac74f1317064c3a14989901a203c30b8812923f247c4c2c931130320344abc1950f8524c60c781930fc1247e25f891d906a1fac3e3c19b0f8d245641983491059244e292820481cf0c7c07348ff90da064c41348e9897e238e46588df907223760c988108ad720442a2c19b0fc9097621e843f05a60b4417c8de481cf039c107827111be379412e898b045208b449c898911fe13ac291802b123e06f212ec8df1bca08a412e88df1bca237421f843d05f20b440d6820b01ce378c15885450a0a078c2798df88a8b15bc2b5891d129d097646e843f087a237c6f282f905a206b410582b91bc6078c1078271036207ac158822d133e23a447188db0a0a13cc275802b1bf206f42a2825c91bf31d446ec0e71bc6083c1388485090612f425f833b1c16255c185822d1302382418e8e0d0d1e194446e8939131223fc275802b0379237646f89131be62ad446e81e91261237e0f181e503d626ec48a8df311bd26060f18981127a07944dd895492af078c4c2894103ca255a705c485090608a4185491f8cae1884299491d897a234c4658617119d246625d84bd10e2234c29e88bc91d7078c4c581eb133e23aa02cc05903b1154e133855281cf039c25d84bf04aa037448c891d0bbe247a4c9cde50615039e0738e0b132626942ef89a89c1f148c29a4e0b81ce382c706c4bf1c1a0cc41968c751055383625e84bf107612ec25e80c9117d382e0738e09897a12fc63a8873104e381e197886292af26ec4ab4c75890a120c63a495b90da185443940e781ce37941148de312b6270a073cde5130208b447f817501ce09543c849c39386253a4adc1e303ca07ac4ad899f11df23bc4734e0580aa07724afc95f1301270e49e85df129126ee28281da91df23a42ef88ee933f01542eec50503b9176e2ee899f1346176c4cd495f9312177c4c845dd9386177c2ee89ba92b725544af85df12b5380e24184750bed380632c8dec9bff11444504de3887e10b46f18dfd1bfe20340ca81970f8634ec3c84dff887e10b40c98191031e1ebc69d87e09bfb10fc25f842d0fd620d40cd819d0f8e34ec3cc425d8c9a19ec12e4dfb890a120c21e84bd087e12fc18482d1067537e60ee801309c937de0c988229beb064c4644df3897612fc07e80dc9be3067441a4ded809e092c6f64de5897a12fc6f2833a9bdf05440344ded89fe07526f5c8cd1bd3064c4094de5890a120c6f24de78b7a142c2bc4de584c20c326f1c4bf1bc3213c4118ddf83261fba55ac4bb097e026402c80e0884f0a241468afe8587044c55a42c18586109c1604bc7804a2f1a6dacbf70a692d9e0158bc6952b1a74313427d84fa2a541498ada84fb09f413d8a7a8c0714f43014adf86d20f8c1e54aa58a9a09ba540ca81154a2bb41408b66953300cc07c8db495032a0454c828d15bd2a0613a827715012b866ef828d04ee2b826efcaef05022da26eec45d095a15cc3704ddb86e20f526ecc4ab07320d641dc4ce38c26338a692c4af1a49375e1c784f500720d8a6eac4430716056a6e9c45107c6130a6e8c4510936130a6e7c7d90f9a1f6a20ec7210e461acc1b783c9083a130a6e6c45f00ea04740ad4c0f8a8e303a1b0c03909ea0e3c1b04dc9846200f405f4ad5895a12bc1b24a2d89f217ca355c3e90d5528a600380b8942328b456a8a29042a284256ac21b1b9128b65228afb04262d4250bca17042e087456a4a17945a084450b4dcb89f607125a0c563168137261108ace9b8f00f40e14c47801202da5a0c85702261b1c340829c9597311c2da4a3383f2070a512ca25159608541098a3295972b8410d8a0c944b2d0456582211449371600a812a9b87))) (q (ReplayFast.packedGroup 6 0x386c1fc880d0e7e1ffc229849b0b26201475687fd0aba0b646a98d230dfa0f8c63588090bca12ec1cc85d109260f5c2c7816f02da016c2218dcd00393ab63ff859308a6131c75687ef0dfa0b743418cbd0fed0b16284811d023e0b12271c0cf0b56117c643813b1a76373475b84a9058a3aec22b84e31d7a21fc427831705c60b3475fcc3b11993af60c98eb689c715740c9887e858b1f3416284f309c53aee75b8eb98326228a75bc13b1b9a117c69d8c87019e16ac2558e1b07f2203439f87fd0fde126c2ae82c5100a3a84383836f1ba6202474ac4bb073237646ed8bed0926369432242c588be12ac1fc850906a201fc74a8119072210ec60d8bcd073a0b122f2c7ff193a204a252c8ef1bb611040ee826105a1106e09d8ca6819f033c20d88c1089a156c1fb880d095222bc0ca87e10972179444881330b26129403f84630b5a357437e83470d920d9c1c844a58b26230422688af1146129416e89568bcb06543f0813b0bca329c45145e5889a156c40684a9032a1f841a484050d7a315c63587131c8e179443f4e47866a2334671833110d9106e06789851c8e3acc0c9880b08361ffc03f8cb58b2632d428d82dd0fdd391e4c280cf1c8e3ace0c988069c8f04ec65381930837126c229880b1c8e2012067c41b019e21fc2ae88af1d6e24c44abc257109d033e20d819312ae201c3fe855d08be1d0c39f849b1d661ffc2c982d9019e348a759c55d1d663ade37f8c610bcb17947514eb599ea0072759c45f1a761fbc498c2e30aba16ba239ceb50df9106e0ca84b91d6624c40b284a90326117c2638c87023e1de43ba88af1d5e213c44885931c723adc37e8e9d1996228c20d807f1c5630b463b850d0a260e445f68357003a23bc45c83950c1211cc4664eb79122213c75ac68310da32f6099832b19793ace0ca880d0f86201c39f874308a6126c22f8ead0e0e0dbc26180cf87d20f7c402880900fe33d40674eb18aba354a757c7e11122131c16e884e9d5b131c64387ef19961ffa755c03b024906560ca818f10193aa60c987fc9d4f064c4024d718266060265ac4630936114c6b88cb51d4b04341a38c849cb30fdc2ae849b08a612e472c4ea384aa1d42750c2e30b5d39662c982d90266354c6918cb50dfa35f61bc86c89ab304ec0ac8ce91cb11afe67186bf1cd120961ad83ba858b0d441dd425f893e11341fb81330b2612e44128e9d1ab21bf437f836b0d0631ac5f082c51c4a35f42e1825e9d3f014400e4e9d88ae332a71cc16d1c713a6e03c85838236056220cc58306b210623dec7bd037e1eea37bcda10171011e1ab86f71b4236cc02347f387ba1fca734c4a11cd1197632e83bc9d3310d42494e978c8a124a74ac48d08f635e61a883b89a47114c6bc44218842348a067cbdb06da033c069839106ae007212fc10304bd3a4e1a48e8c9d23222416e88469d1f1e8c16c87a49d1b113424f84049b6301cc6d84e8b86da316a744cca302b12f9e0408be68aff04ec448456f8afe15bc2724d5d889a3572743c52b07453a161f08bdc9d072fb42494e8197320eb45214c1b8686306a73fc2e505be21d273ec55b0bcd39ee1868e09061539e635986c289c7138c2c34d578992355a149cb7d05262bca13ec27d15ce2d8c1408aa089af135c27085a91c7939de03283eb18b934b62268d2c9ceb07e472f492f929e24bc140897c9a6b011469a4e73945a0d72738c041039139be0618bda9cdb15242c384c90b5134060ec81db00ba141a4e8c9d11a0139ae218843305a10c2608483089cd311346544e678996136c2c34e6580a2020a731c4cb1cc3136c2c24e5f89f608dc4a049d1829a05444e840bb845a02ea72ec2751535396e21684929a0334045534e5999c2328a72bc39507be14f420e86049cab14f40628d9a9ca70f7c6dd4e5197c232a205dc095017535160678d449c9f082418545e58a620c542f24e4d89f60722725c37307b5305e25d836d182d209624f83491049392622984990ac62f8a360c14d0d811bce379853e9c8f156c5f14e458b8a17da721c36d11dd354e2c98d5297c70fa41a48be30985368e2658da29c831bdc0ad43b388d20eca2e7c50f0a2a173a71fc5930b22225a533ca670aba156c43e4a679106158c4624a5f94de297c1088a669c7b0d0c1fd844699eb117c08c8cf4904b11344124e3b97122e441d68a3e9c7309947194e37885610e40ad4e358996134c28f4e33826a042a718c42b08720572674c43119d138be0e284fb0be133860d781ab05a1316e1c884f506c91d1e028803301091d163a2874700390dfe62d837e82fb1644357817d1c51131e08f8d4084bf157c2ab825f0c3e131a2dbc44d0ac635fc2d8810d0dfe056c5f0844319c116be2d7841f0b6d38b63028c951b35209641285b69a7704ec69d4e2b827201cc0ad417d82fa0f2a2cfc5a50b3e09ba252c4a5069232d2714c4b718d61b242358e249c4f127c6be4d8188a6360262ec44b18b9381e1988e06981f09e46074dd5827a0612213c291084d37262178dd491d7125c47545eb89f217aa697c0951b9128ce01b8a329977050c697485f8666217a0dcc4bd197506860d081b8840700b41014d93855a364a1aac45b06a917d62e583210be938962c886009c470f641eb83731b61168e2d185cf0c19305e1fc8c16996b156c65a840487930f8c1b483c8859b) (q (ReplayFast.packedGroup 6 0x203420a880b092e0564086817d08ae12bc2e1881306a716441a985551a850d4e6ad840882fb0e1c069898502fa1704231807f02b2329c221813507220d4c09545c1930a05f403f85c1019e034c1c38e390b86064c4668891118204cc2268e6e8b8706546be82ab02b117064c2813b194e05f22dbc5b7101916b66a68c4b00ea01c408b801d08e30e7405883be870f261422f80d302fa01fc1a88c33194d0b160c9873e82fb3a9c45140d382fa22bc0be82c501a621fc40688c10226215c0b286c70c8616b21c2c43902723232162c17d115e05f41c38457070a033c4c282c508be12b4406889102ca04cc2c98471119a0cbc2e585c10dfa18ec6a9855518f204342b085f88b83115c714447182fa033c4068165070a22441c38457130a0b1425685c50e1617c46748555021a17dc6a986ff0c7a15821c2c17d070a22ba1b8c371088d0e162388985019e12b422f813b1b9a0e1c1bb86c5021a115c69d817d058a213c40688cd02ca16441c286ff0c7a16b675185a5862636f22b0c311064636f43a84471819e169438542c5882a21fa0beceb30b5a05f41c38e4905890e1617185b482fb3acc1c2838707d212642d686a1032638fc22984c30dba1b4436c8c6b0d06037c40987ff0e821cf41978c6302660b646a98605058e11c423685c30b82158427f818102fa1b3c12586f28d43114c24c838707d2130c2d680cf070a1b740c985c50da212b422987ff1aa615542f845ad81a63aa22bfcead0ffd0e167598499130a0e1c22f8d3b01a60e147548de90b220fa425282e31bbd12962298aca870b117c09d83f9097a169422383671d66114c1f4849909861b74350845f1aa20e121c3c0d3130a0e1c2d688af1146233443f880d00fe118c2c884a5118211340898d7f05b215fc0b044a58b5a2614451807f0eea1de406783f9095a33d402385cb08c601fc0b0843f094916b675389850b5a01fc231815902c2110c62d8043072116de40588130ffa158c6c045ad930a01fc2318161087e04e42868193130a30e406784ad008e0d5403f8cf507f21cfc2e385ac8837126472b4387870e228c067898501a622bc40684a7083621fc44882d90b26118c03f87750ef2171425e85b7118205844c784ad19ea011c252c1390b590e860d98af4870f26141c3807f1d4d0e1e06785c5130a2fd4304425f83261ffa069c985019e09c420a8c2d1cb20e1c3b98777115e230446680d300fa213c1d08891065e0b7412f43a1930a01f40388063019e105446087750ef204ec648810d022e317465183dd11720e842524c91930a033c20a88c1093e0d2446685911aba15546484e478ada328a069c387101a059472c88cd0b2226140678415118222bc616845701a62244099832f1d6e213c6a0810d1c4e1af4714c0df1c5206041b38369018610be1ec88b881a70e1c61688af130a033c20a88c106920ddc6a68159085e045c08d835f176a1dd43bc83dd117223bc00e80d307b10e1e6168eb3130a033c723819308ae12641f484c30dba1a84031841510160d241c34e47930a033c20a81590326391a72cc985185a396475789571d6f164c74e82dd08e53abe19a88909cb3064c6168457130a033c20a8e471a82396440383e91b761b743688ead9d3a1fba72cc3350ffd391e086880719fa202a616c985019e10546168e4700fe118c6a68e59119a224409988c1089a01fc2318d4d112239be436895705ba1b5434186fd199539660c98e38985b30b47234e51826a045c0ad4c2d930a01fc06785c5082a18242318441185a046c62d4e479d7238e606789851c7211347238813100a01fc23187f71a9a1ffc0998e590dfa394272cc3310b22037c63586051c4a14f423888091cde0602728cccb0bc9391e06789851c72113419a87ff0fee095c2c987ef05ba32f434186fd0b6938e620a880a9afb17146334d39979a02fa2d1c5a30c1534ce69987c905c61f42699c2e505ce210265ac0430bd5200e1a48802995312bc6a14bf5886234ca330c6950cc123761ff84928d8b104c5fa8c7882fb115c1b4817c8bcf01040e145ad803a19145e68493013604022b6c1171c71011e231811d008d138e2b68d38860b06bc0d68304832b171459c40cf819e237446540cf89c6033c4c28195089a12841fb85ad0bce064c36288910b2632d437e86bd1d3a32a4427810d1a8132d609984b91d591b160ca84e30326113465a887f0d8a16fc75f4cb5832a138c0c98985196a1c747234cb597c2318419a88cd0b7e324a2d6c4e3130a0654226855b094201fc20d81931122164c2d681590dfe0434728441b883626122f3ceb909c72614406819509c620142f387fd1cb21ffc226855b094212e47578cb50b5a1bf4635817f19c635f2757c5911afb30ec40945e78ab6128425c85e70ffe348e0998593196b11341fb85ad1aba1bf438386c906de0de426145e7889a156c25083f709720cd440985910b5a357437e870718d60dbc67184c302fe35f22f2c2570fdd138e4c2880d032a01fc65a841b0ffd06564c2819511820b160c9880a832b033c2d584b909c60b142f284a91d72115c0ca8d2310fe22442ae83170266164c6a986fd0dfe31842f3846b1d5b1b241b383691c37163c45c4d23832617920cac0cf09c616ac16285e51d72115c0ca84c70326213c4488eaf1996164c23945e58b56033c16284e30956) (ReplayFast.packedGroup 6 0x1b4c1494adb852a2b6a13fc27f04f52d8e5b18279051e2b725b1cae705062d8a737c1fb0b91393e00e86451c9d396611a8a329caf13ac1108b669a2314f40628d110bfd392e3578c6b0e06108c2ff4e4998e233dc01a812a934f269c6808b369c8f14f41ca841d0c05390637484e4989b017c0ee45cd989a173469e4e3f879a1b6271ccb71160209d45bf4e2b827201cc5f24e2997562c0410a8b548c3b172c19185f6869f18741a7495587f60ff4243848912a9389e1d3837d06950fc61e383f09c031a5429f4df1811a377e292820683bf304c0ef805d088d06f65fb81bc96232c443bc4dd5871e35926e1c87110da186443741bb9c0206ea50bcc89067523a647487ae8f330f9445c41978f32285c0cb8790942f06440c987ae8f331fac6f887989423003400280849417284450b82230432282a6c4c4c10f5d360607f8033120d18c60478c2b019618c43354d7f83ca06ea6b1cc971ac5359627a851e9837118c60d801d00e60e421e5c7471cf20f2a6aec0511b5d356e09c80d10309341e03f846309560d4428480470722046460d80b11a0d2a7e54f828d05022db254fcaab04ea2a7a08ac103022935661528bc89aa313cc2dc85869a470cdc5ec4d03806e2df627b81c8858f10941634b6f87fe0fe40954b6b8962124a57fc45f023a3902571c2ad1ce11c3e22f870e84f709ec5718b6f050e2daa13dc27b15fe09d45be427b84e609ec57943cd8d5e31ac1e64ce1839e093a665c59b0b2e14442724cbd88ca16f2658c02902ee02a253dca7b050a2bca1bac50706e932962ca82c6864b0c946684abd957a2e4c1468b16992b041c091458d87f20ff42c64c91826e3222647c59305ba32f21e6c3cf079a108c68d4c8d88860612625c605192a0f42619c5d10c1130b63fe887f032620a2612caa115520a5453d46b58d6a059c70f452b8a560832600c13b0b3a3382565c8c50c2a231a37ac8a70c2a22a22bbc57708ba1bd24c7c4491b1109a60b682688e8f112c71340f981f21d1a4a1c4631c5524d60b38dd491bb0fe46e1477787ba340a214c4b708510e061ee83808bd70e6c29644f9854615342c640d38732172c70585eb17aa17e427c80d28e83178c14585e88e7b0ffc1fe826e8de718543f246cf91a2185446746a385b61b52350c3991c951a0e22e8c7a8b5b11242d645eb8baa12ec1cc8e990b1d170e73f87d105b21f4a2e0c5130a1a13922dbc0c315bd16d61ce809e8b5f0fec6b245ad8aaa36222bfcad91626086c50d44d98936310a268c3fd0b1509a61348e3288e71ecc20a87ac87070f9c446435b87320f5a085c3f909760e646ed810a86b312ec658435386b6104a183cba50bc22ee20cac44100c105fe1cc8d4e82fb158c74940d38976376c069410b9bb23a0a069c4e517da323a067c39903710046067898501a612bc0be83530022018c03e810b0ef21dd443f884f05c605fc0ca8155101a0c1c371839d06f5065642782e3101a0654183c8c10ac6215c65285ae832b12bc22f8c7b082615541a3830706d222e41cc837a82ff01f442782e30eea1de403180b5016203e4406875119460c4c0d98b411182117c08c8c7b082615541a383b5060e0d9c1b485c08217042c1ac835302fa3aa40c984b910161ffc24b85631a45042e1ac8985002201f403a835302fa033c069817f021604341bb83bd0bd6065475481930fde0b8c2db410b82fe0d644c2801102fa0ddc06780d3027601d41bd812d077a123c1ce836309a2328c134810a86b32614008807d06a605f406780d3095e11cc1c184d902aa0d6226cc98501a6033c257817d06a60044239807d0706117c03a815d18f6104c09a8e4d154a0d041bd8399073a13621c1c57f02aa0e0a2bfc07500fa02d40e180f90162117c0ae8c7b0826110c09a8aa506820ed41ed84d999461d6c3b583e3150111ce4c2801100fa05f406780d302760e0c1acc3770b560dec09683bd073a1b8c1ac84d90a3d0e0e05881930e861cfc371437b895e0efa183c4570b5e1a8c1c1417f930a004403e819302fd00461a9801110fe0c1c460856306f63a844ab437b91820d4c43f86ff17c2215c4064307860e095c008889102fa3adc427430798022612008c257019e034c1a9817d06ee12bc4c2801102b20c1c1de83bf008617ac24685f0860f115c25c80b50166064c3fe857f0fde1d440e187ff03660b8c37e81330b262754576893506f61b22008c193019e034c096817d06ee12bc4c2817b02fe04041de83bf090e12041cc839d07360384001801100b60c1c1c3c4f506c50c1e09d845f06b2111c2d0830682ff033c069812d06a605f422b84af016a02c40598c3b0ffa1cfc3f787510386204c17181b30b2216d437e87070b9631ac0bf880909760e646d2801d0c8a23720bfc36f0b22115c25c83e306d2374c4a186a508d205fc712435382fa115c4c2838706a601f42d68891109e164c16e8473199516b64c28353019e034c25785c3077e0e742d645c3816216b60c9812d0e7e391a1c3c0cf130a034c2578353070e1dd407f85ac8b830f6c45c438783260e1a2d6c3bf068a123c1ce85ad1946055c6124387930a033c069873f0e860d4c25785ad02ae0e1c1df848f073a30946ac43878e8602c42b68d5886a70e1c4c28159021a033c20a817d08ae034c25785c30326230446684a306a50e1e067898501a6)))) (q (q (ReplayFast.packedGroup 6 0x20323acc49b08a631b439947538ab63a4a318c2470c61034e25780d2834300c40d0437f893e0dfa1a6c0310699119e30b84668e9713a4713474389321e2239ac39f1a9d1cce3098d0e8e0715246a844e38ba6138a36fc23712911a6604e8e868a5702742954577895615da2c2c993001513c637884d31845034e09680d289b3185426c44e38b42138a270c1371b9a3352103c525011a1a643328206834313c46ce81a089af135c2588e8709c10d4e255835289c312fc2498439030d135e0d68005003202645f544cf9402281413c89fe892f13ac5e3446b88c601ec0ad4461829a0ba222ac839084720cc2ad88368837261448e43418256007409c86e28017002c4c58778802700440cb400b8ef21d3c00584bf0b56348c0098919026e117c62a84d6826312b42d740138eda002c0098d2302621e1427085ab099e16143b887810ab61d5c29e8bc28263348c009800b08a61db41a283fb1c421da43a187710f0a394c2c886db17c2215c3ae885f0ec23c4c3ab4013801616ac69189c280171de43be8ab500163b3c3c2400b8efa002c0098ab50ed21db409883410a7a1d5a1a0c5fd0eda0d045058ddd0a2e1d0c3b287f30d5e125a098c6df0b2a118420d83df093212d438184550262130c38c86d908d61b241b484228e07106c381845107be126426186d90d5e2ea40618c910e651c0e3998c390eb11b7e20d8c550ea51186194841b07be12646d38cbf0e66030c22a84c30db21abc5d484238a2e1d6220dc3df093214f420e85bf0846106c1e48329065a369c06183cd1c7e1b643a58e5308c211545fb8cbf0e69108e1ef8499083e108c26186df0e051ca636c8cb301860f32392c5991865107624c8395083a392c2ff86d9083e130a009ca7b0e61002e3be8a7b0016004c70987288027002c00c8013121e1c9253dc19d0e85002e4c5874f0eda0d141fd8e211d9e282c62a87610e861e143ab859500160f240cd873918721d92505c7810c2a1e12487c0db19211e365898a5504262d7a3c5c21512e51e262248be28f0f2bcc54e8279050629ea393c3e31c7d1c96392819b0e4d1d267068a0a8e8b09ec3a28adb16c51d1613d828b16c5002e00587490952128c3a2474b86821e1c6ee87888017126c00544978ef20f8c3b884970d4e1af409687710ed2243c6d587468017127424b800a8e8b0d043c68ddd0f15002e1a0800b0036006400987451bba1d2a2d7c5cb0b5d38562bd8d028827117c20945af897e05ac2d74d0388be3c22579ca9d1c2e09dc1408af283fb07f46814bf78b3a12fc0a18e3c890712242418446944f148c275853317ee2f1a2a1ca0f144e085451d454188fa3852262c541098a150a774c19d0f69235e77486cf11ad361e6c385f69e3308d41544f17895a1b82774c8d30c322332663c5231dd10a9e02082a7038513e627d84f8872f08a46f1436b86d20dac1cb4cab823e32aa208ccc70821326e3098c9a95432b8455343a185aa0e824e7cf17154205444e74f17829a052c4f54f1585aa2c6a76bc1371dad32be22f8c5102d605746ad8cae9e270cb420d4f1186d2312a787c32118d13c360938aaa85cb043c25182e49e17123c1dc4f09823e105a341c11f0d0502060408bd29e0f165430246598cb22f1a3bbc595065a1dda6d9cdb31b21303622085971a2d0dd6606837486ff112c1a483dd06d20dfa782c19d0f593c0e05983869e03165c65e416382c60c3a0fbc1f7133d3bfe2578bd496372c9c560828316353bf6560828116353bd62508ef49ab315346ac4efb88f614b277cc13b1c0a0582154c2a91b953bde0e7832d0a7a031412746a382621a8a4a5c94b05612f160488bc499e712b422e857319e53bd622584089de730944ef438186920e021afc04306bd042e255810a9de3135428f46399b9617ca0a9c63902a53bbe29e8d269ddb12b47224edd9dba220a610c03f18413bae27a8d2a8047053c011806e9dd313fc1e380cb0a7e1a543194ee7807e02f419380b7076e172c5e6406b8096009c274837d1c4e03b40354ee588be1b820e9c09103a53b8e1548d909daf01f45e94d5f97fa105a1a6c4f1069a357c0d04d279dae1d1a65dccbb0922349a770cced0a3d3b7e1b483e5079d33fe29e8cfe9c7f38fc4754edd8c2a221256fc595079111a630b845307c6119c56f86af0d661b6439084c308d23892233c4530b2211b423387189a3716441e44c9b8ab6164464d43cb872a0f2a0a3c4a90632051a1e4cdd30a7a1b643578c6b1a360f2276dc4af0c393b6625685730be13b5e35e86af0fe53b56222860a9da705ac2494ed186023432767c5990c211a0e2bd86829d9b003405c4ecb8a7a181a742c4a701463a12764c4ad09253b1e23286b480f301e40af4e4789320f7c7234d1187c23442762c13518e53b0e220839095c713ec5714ec1888e0e2c0b04ebf82d6174419b830a9d7b03bc6f74cc3866e330a6bcc4ab1af13aee5d68b5504862cd275bc5631a593abe3d786150f693ab639e8bc90aa2124a5f2c08117c93aa609a811718e50b962b182e51a5934a669486b09d4304dc0c24e998136036a035c69d0c4e01aa741c13900ad299e53388cf1186159c4404385826a0e12632c33318c939fe07d81849cf32dfc58081e5166933ee09b81611c3e03f467d4e71817a12bc5e64c2583d607a456146d3965e079457c4293984a) (q (ReplayFast.packedGroup 6 0x243e00780030255054622f88f8829b05440a5814d13c905464e68151151d23e625687111b663c5a476cdb30dc123962ce879f05a5068e04681a31cad238672e8aa08d232a7c3488a868a03140428f48d7800a3712443c50b1891210e55e8843051e0a44543484395560a6457a47cb89f635823dfc46519151ef600a8a288f7716fc70e8e2482db123c0b68c1507811e5e16c8cac8b4717442d1437586ea0b423c4c27504f22c5a3bec20d0a5605bc249476d8eda1df4568821b14251df6110821514551db65258b0504262d5a39dc543043608845664527979a30da274cbdf0e8d135e2328ccc89070a8c72643fb89d200b41a543bb8132036a16fc7c9108a0b7c42842a98a4e090c10241879d4e20b2070c44708ee03ec07e848701c20e441dd82a9121623644868909074e061a154c483088e038407e839101f6121c23b83bb04ae09541fd87510552130408a88ae855311dc07e848b090e0fe44d98223043608844cb8001128a0a9c154815b0be20f5417684d708350fee08a89b111da26d40c3c37d11390386223847701f6121c71e8483077e121c1fe83f909ea03841ae83650a5a00242e040e187f203ec2438477077e34d412b825501fa122c1fe8099184613c41ea84cb06ba0d946c680030a2e0384691818705da0be415785f70b1607344e081d1137a0fec4d085e110851b3e07d8dae8d7312ac67846979aaa000c6d7469195ea09dc572468b8226043c3ef467b800a342a32dc1b31d45194e0c988368c9f04dc6ad8cee8c9b004c3f541118222202a31bc193119518b6651815a88c301045be42418482091c5994115822a1e244d943fb92ba25340f388ec837b13ac0de8534863713ac6da869685d3350420d42bf925226e420189ac83e30c7c3a841a3983e244a08ac3a90ef903ce0f88e04810710e42158160805f05840944001805e24cc0fd802f1266020c4b6823512ca122423b80f312e217e42f08853005e24cc4b1800111c206a40f489510a0a13dc4aa40f392c60004470802f1266020c11b88f9004208d44b2820f087210ac571892302be0a240bb814f0f7e1ef415181e912c2254408a8c290c6e245c31680e5057d020e00088e1005e24cc21c842b01e6364c49181a30552397c4b288f902ee258c0af814f01061eea0d1c02f03f624ca079c02f126625c407981fb005e24cc081c04109ee071a079c9630002248c0178933087210ac0af81fb000223840a7802f12660fe45fe896908061f2c041c1e90bb62542000c00100a200bc499803703f203f40418e31005e24cc00081f901fa06a446b88f9091211dc5718971063608d44b285f912da17840ba879701e625aa000c02f12663794017893303f20004571897112c600dc0d4848b0912121c1fd83f907fe11dc11b8235013e25942fc896d003a0a2c2f0805505d225444b688f912c600bc4998487086e10e423b896907820eb444382a105a2258415e889a8003245c4b1802f126600dc0fc81a90916121c1fd83f907fe10dc21c89230636083c11b823511f2027c4b2896d011600a40bb801d009201544a881a308c2393415182d112c20af4081873b000218ac0568dd7075a25a2230c96d12ca12241fc847712e217e42f0881f0806243a18dc02f1bca24ca174c3bf1a690afe0458cb0805f00bc4b141cd8eda1b3c46441b78982213a092c15b083500be4b78125036e00bc4a8899f091210dc30488e103d621520dbc02f03ea2542092c02f12a2049428281f51c0a23840f5883f0a7a212a092c487086a0f52060ce7f083501be110806984a61d4201cc03b16dd00be0178039050e09d44b282eb12c100e606081250caa189401c8969006201a447c806f057a25840d781cd11ae238402681b701ea25aa0e6c1e5024a00e44b48031122e06ec4b741b783ca37ba037c06911f20494329868b03ca0fe41ff846105d2248c0a48eaa80d300bc092864d0cf600e44b4803100d2194c31b806f043a1a4418d406f92ca01bc4b882eb12c206dc491814d02e204520dbc03505562dba037c96505d6303c4b04069824a00e44b480310caa18940f288e1009a3af201cc06f11f200ac0f2896b036e00e402188e1124601340788068836f25ac47c86550c4a0fe46eb838711c20ddc02686b880df195431281e507f200fc6eb838711c20ddc012804d02a201ba092c1e5091610e40608d7f036e007c012802b041e238447c81d301fe06140cb402f805e0306275896c805f030432f868b0cb6193c21b8439039a0b4c4728967057e07941fc83ff1afe007c017892305d20524092490f9bae25a2472c27104ea1cf44b040c192ce03044b748d780660fec1ff80911d3d1fce3f98947043224ca3f9c21f042225b23dbc927029e2392330c42b1cb501a60f38025051a053c0348d7e87e303b41d383f08a7f13fc6f686610a7d1e761be83a90f3a146c3db4789875a26aa3bec3ab13591db62d588d70c2e184c465466783a20bac3c344278896327a149c293149e2ed41d58bb687a712ec21a83d309250a4e1498bb907522952149c3a7075a294a13fca390cce28ea0e8c29303a2109c53e828f155d09ee13f8b6304f51d1609d82d08ccf0e9c51b427f84fe1d120e8c293084e0a1c1458a84834b074433381a48ed316742cc833a8ecb0bfc6fe46b981e201b21f8c74b06fa2ffc35c83f08ec31f843aec7af0332) (ReplayFast.packedGroup 6 0xdac1cd839d8ef21dd409b8cae8737115c10787e108be107c47c87af01420fe425f820f0b96388446e839d0736286c52a8215041a28ba20fc87f0fc2233446584a9083e20d42bb88c1022635a43e689ff08961c340cb88c9114631ac03f8c9d19ee22422bbc41f106a232c2548457041e0c9c43f87790eea1f84466845f06d617fc00988c90aee072c58081b3109e34ec37e8891149208841e945ff832e107e46688cb0b7e21fc5fb88c11ad21f3420f844b0e1a228c63585ff02fe22e429e886c97ef1f8409b87790eea352c3f08457119a1ebc050836b08be04dc25f820f064e232c43f8a4911ba02dc6aa8491012a06345aa832917ae23242bb81cb160208545d5469f8d3e1d4a5f5c1091b812dde05080a70f511bf605886e3026a04e44d546f79b262c0222bc4570ea205ec2d0c255032d004e0bd80128abb0fe437b44578ea209543ae845685cb1644172426b8b4209ac66e445788ae15743a8869910fe2304089832318d22eac2f98ab1115e15c46c68b9f074e2e9234cc7790eea33ca22bc7e10aba1d4441a88c9119a164443f8457118216c655e8c551121115e62a88cd10fe232444882d910da0cb40b584bf0b9624642568323026e1de43ba8b770aaa2bfc64484571146328454e81191ab205a434c830c88af04dc64484ad15fe117c0b585910ef21dd41bb84570b621bf463586050a7a22e40698be382d204643624bdf8a7a0f840628e2c8abb15743a847cd8ace1dde2548c428abb157462a88348abb232c43688350fc22244466887f026e3224254832d1a6e1c746308c430ace23042ae85550b7e1c84359863d02d61de43ba87cd115e2f7c3d783751ab6033445c8b570eee01fc4514bdf826e322446485950146119409b87790eea34c46398035021a04640bc816908de344445c47cd82d61f3412a87ae8f9b1de43ba810b0f9a22e444788a297af15743dd4bc3865a1eee25487ba957b0b6455e4bb797fa0ef25d4c38502c125be02c896e96ef0c8c5eb4b6d841e09625b1c00b01aa0d0a5abcdcd1d692c5e00b8c4691bb02f425588dc960b12ac3874af398f6301a572cd2308351f563ea83490fad2b6e25184a711592b460868d2c93ff11342ad89fe95970ca465f4abd8946044c75b4aaf8a7a3c4220ec3df0839294e1258aae87e3161471141a3842a068a013c02707e11d6630c875892a3113464d4233846625421fdc3ad07f5154e2e985528e97009c3a5436b88be294a19fc33f06d526a62318ec0934f26a44d34aaf809e331a555c59b18192a862c285cc870b10fc1c24a9f8b4e2a7a37bcbcd0ded142628482ab0f992a7e22085a11a2d14fe1e3824b0a7d0d4e09b8caa824304841a94269823209a2447c53d111d0e7e54e8d788417082c1cf43718976169c1b84a9d873a14241a88119183529ee1ca8a7a8c5b04dc628862c951304dc6a54a8597da058c27245e39a8a178a37dc52d0bd611e437d8c7894f70f7468246838af61a0a529c11d06a51a0e3cf811f1c2a1a0c1b08c2e949f2fb472046e98b3632045f686e886af0d5c20b44df826e314425f816b0b960dd46ad849309be0e8a525cc01123e1b8a51cc5cb1db11b362ce8c3e896b12d43664a378e6a376c2b74a2b8aea0c842f94a299902379a1e5c36907ba0f2a502cc9108ca2812393c53d0e4d284e6728e7e86eb03546484167826e12fc2328e1f06ea059c6c146778b3a04ec33b4a0b8a0e0b423a0c13900e20582283c4470a0e31321bac13708ca16743a08c711c92317c1ff810906e9281607e8d309403315420d49ff9af610224f2c3230be51c6e1b483dd0d5e1c6a0dec031037927361068005038d270623c852c936700cc50880b89143122c0c246f981aa1be20b4c16901b20072447c0c51dbd1cf639e88c0873f0e7c296487d88c601fc745486b80063b323b8c5951e251d0625f8c01123e3b1a33bc46502be07dc16943d1980204b41e84673832620ca26fc4df0039188e2e38c6688db231c30b88c2849f093c40543d18a2e26cc48b424f8e82064c1278c551065093e127886b10660f4462088c687a3127478288c30c2e223c2c98c9101aa22dc1e48c5f1141093e127876f0ee220cc7638f04849f223c43588331e0a3b3c463887d0b2a0cb476b8c91109a030c06a82d5039e22dc29e824f0cee19cc33a862319061c8436a8607084a11b41e849b3873612bc1bd8f03077126c629e83cc935702c4664474190161cf60cd87de8d17231430c88c28bc70e7c1eb43d38b7e1654099832f18c61c7438f8c611906178c2f487411b3d016e02d843509260f4c74c4551897e09bc39e85511da5044634581110f85265e5248bab04362d523a4c7490ea1264e01d803502012206442887f0c2e22024c5c84505ae1f224c2c1cd0d2125c677e8a8892df304c1ec46f38fce1bcc3f0496d959623024b5c3ab04fd25a642a8615109d1cee6d283991289150e39d8b470a86084c577496781aa0f5c1ec848f19192596699888092c72144427861710a9258648e8dc092bb11f418649558b2612922d4c5490b51254604a8c368f131e245b68ae5051e2dda266c4cd1de11e263c48af505062e4a4a4cd910be52516001800d017d24ce2e5830c86870d141a1492384ca3042213c49f084d0d0e1a183db0015247600a8007017d24661fc8ec8922f142c6248ccb1979055e0ab8b6f1c31))) (q (ReplayFast.packedGroup 6 0x15de57b8215169913865a7821515f1129e5d1824b14d9006600c812d0171128e154834912d9125e45f861511790636672818c87d73abc3d94145828a0b421e9c84f0777214c30c8850869f270c3bc434b886e122430443039dc20732154c6f51145075645988b50c2a22ba0ddc80f101a18644084087810a021c2328e82834320344088615102502ee291853e815f26744ca8403124d02b63d987b10c321eba055c95b10e102967758b9a80db06b45f6402d94e2289c537402b809603b40654025805636545b3402197560084012802d16aa086c10a8a490dbe2c02016c20f1bca2eac58082211b022922012c021041e009403686df03f62eda012c9f7160200b459a8bad03ce01345d58021042a2d541108a49004a13ac107806d011629cc12581bb04e202544d089a316fe0a3c13a828d175e2dc455884f30a9a2f241808303035a14ac10687570926134c69284ab1ad9022e05280fb012a022c5bf40a5807e074a045cba517562e7c3a5837d0d3a34743138023156100b658089f70042083c5d5821516aa08845248095041a134c2958bad00da26844d18c2903ea29cc0ee86a1174a009c1e38b9f076e1d943fc824d172d00ae0158c18805308b46b3402197562eb403683a501161b7c27b81fb149200844fb81fd072e2d54046899f166a0aa4335862f015a02ac014802d01c62ac45cf8ae31bae0e3c255870f010d008636f8a49175a01b41d28021015e07ec1e18229166a0d9441e408b97562eb403683a5160202944fb8031149200ac04580af96aa023405686290cca30ac4898a7318523aea045cb0100da2eb45d580a513ee00c4524802b074a07dc0548a73011602b431586511cf2395a054c1ff01fa01441dd817f1a420212018c1ff160213ac29183a51b022d540548b3509fe00c45398e79069d00c627580f906ee0e3c5cf8e0f00621a6c1a540a9985229cc6158bf31c1d029658084eb0152292405780a5166902be012806d074a079c5e386550c5e02ba052cb01004a30a405240a989d62eb40548b5501762cd475d804d03ce13fc32c81d4817730a453984a7185502a6275806d074a02a459a81e7178e195c3108e0e815308b40fa84a3107901b65d5806d14922e941d58806814b29cc054862b0ca2128c72b406d9756029405d80fb01fe2e9453986df13ee2c04036820f042a2d5404a80bf175a00fc0138b9e81772eac05280bb153200cc0ff80b91366025c5d280a506c20e2c5cf83db074e205c1f38792817702f411b820f174a01b658089f703422e7c251803f09d627dc01284970caa195c3128621017613d44fb8d2b06ee01b4025804d14e630a459a40bb81c60fb405d83d30a69068658089f706fa0e9c25181a0815f03bc05743d38a4a2d521b2c1e916fd029605282550fea0f4c5d28819175614c41d38821173e172c2fb803f145a12b41b243d39492138440c40a5814a20643ca87fb07a60fac2708a49153200cc53980b9018a025c684881c89c32eac1d58ba487d720643ca881507d62e921e9c2530fe213841e98a4889c327dc11b84a31601129e3348651094d02a604580e50151129e24b84a383d62dfa22cc89110da073c4274457915e23041a488a2883f2334197889087a703bc4fb43d1818a20221d0c0110f8902963fa88190f2a02f40528a48873b233c008883887372454417416990460b74415410f8fbe156c3f1408190fe0b940b480810292115c107810f15620e6c01d839d02450e6e1cd8a48873b25240848e388737083c5d585f304421bda184c123192a0c22172c87f010205a446588cd08b2232428c884f05c22dfa0c7ca7d155a0884501416990fe02040a48a0108ae083c1938081021e0524466889105ae05a451c8f0c82d3224416b818f106a1d74107816b097e165419385cb11920b944608919072621b4295832d02d223e4113cb4915ea08545c841698866116c0c288a30186035455788b881bf117c3888db31dc902861968d368103233422b87e110fe02844578081044e20d40b28013119205a446081131b7a18ec31f80df18ae1d1c451807f19ee2244099832f0302030c5ed88b9019221b20b4c8af002623240b486991195089e43f88af02d2232c3bc8775044e3b5c427839b02ce22442ca8cbf06ea128c648439b826e0fe46e68859095a046426f4227826e21fc46485b1118237341ce4169814e129c2df8531028e1c5c38a86410ce205a441a816507a636f4448810d002631c4464416982d2232476b884f0366089a0b4c7790eea2f5c2d8832909c22302040c19708ae0284457887f0fc223340b488c1022616c44648137014e129c1078cbf18aa0ca444885950bfe1d1c451808104b105a61cd87e1026e1ebc05088af0ef21dd4466845f095a05ac67c818515fe3154194886d112216545ef88b902d2046465086c48737115c10780a1017a22bc05383271491028622b87e1083e028441a839b0aee004446485cb07a2224443f820f1672095c6e583a1109d15de008869911910e6e0cb80a1883e21fc3bc87750fc2233422b81370736230405085b11192059c76b8891109e165465f8c8906ea128e194886d018622e40e7853d19721812050c87f1182044c2d888c90f5e028425185cb197e315419488910b2a15dc2ffc6bd0d8e31ac3218d990c0116c62c885b08aef2ce42aa84090896145c451439b8fc2) (q (ReplayFast.packedGroup 6 0x15c3128757040b275c11089c680af161428d85190a1e2c5c05e80311b8607342e786090882163c3cc8697094d014e0298056838b00dc72640199b0a006431140878b7216ec66f8086816f083c05b41c383361bca04dc19d0f65008623e8f0a802f071404d8021002e29245d582051602070c12a875117fa029c1de88488387026c5d58017149207141028b01038629244fb879b01e22e92102c021044220f412a8714838b005c04d8a4917562cd473c836513ee071412a8de4838b39e40e1cb3509ee37945d28bad072e083c27f852316aa3aec04682050f4221b433683e71c01063e0e281c3099635d207cc47b0bf502a60ac841a8137005c04d80f9031e02a41148bfd077a30ec39283d3048a2cc450f8b2d075a0d3a054c18f01f202a439283d28153063c07c809b035a005c05482550b0a30ec3a8862f0b9a09166e18241839e116444a8619112502a607c809b031e0d8412080ad002e0ef46e1824501520e3c32b835b0f3109160cb84830eba32ec22c81cf048a0fbc067888886c3063c07c809b002e09041b0834e848316140d685cc831f03e404d8017031e08a45fe8240831f03e437b809b002e0f9412a82410a56063c1df84ab1bae1f121f2c0f9002e1bdc1f5818f039a145c15483bd0f8a1b4c6eb83ef07ca1ae445c438388fa351a0c7c36103a903e604d80170be603e411484fb15c62ff431c83970aea31a40c7870b086211140af8ae4831f19c43fd40f9802e03e40c78d7d0fde213c424819d0f3609543a880a71afa21242e285f7095a11e43388a431ce60f7c0dc884a831f03e42f9809b002e258c3f785750ae6210442681130fea0954295875106f6063c4248be90ce103e604d801701f20954295837b0ea218bc1b088670c5603f43e240f981f2090e691819681f3005c12180f90a2e0d84369889d0f520fbc4574243802e03e41b087fa81f3319c246837a8137005c04d862904aa2ff40d480f9048216142e683bd0486370a1a7c8b3115e18644584243848619c419cc4c1115d09061de867103a903e604d8255002e18a42f985410c720a8c499409b8fea005c3148241013603e401b8051010a0ce428b81bb015a065c0ce8cbb08b2232444882dd16390ce612080170c5203e401b8051010a026c28b81cc848b073c1c1845881f30d3c04d80170c5206a43008641048a065c19c8aa1015a03e40dd434f81360d3c1f54483943e277c0788b2e869f073405586410173019405c40f981de067422c8a1e8137090400b86290be6150457180f9006e39940288e4d090638cc042809b19d21c2a04dc4630aea18a40d4834f003a026c51b8c4f01b91fee45a88af0c2e22c23fcc7b10f6a185c3d740f981f21904121875781ea3622300c1a90eae1802335c0ab0c0317346e14241848203e63fb886d033a1e8205cc5170551005e00b822d01722cd45d680f901f629cc5d2852b0496072e1e383d710d103e65d68bab012a08b45fc80b7160200fc0198b9f13ee079c0268ba5004e022c53940b9802e08b40d680b901f603fc1a180290a561b7c1eb866b0c02173405586f70cae03e40e546018a5602541e981cd0c02239c5ec834b007e1d9438bc3b7017d19ae29583d7012a14a463385f7017e12b401f86010a2e1f1441f86570e2e130422b46019c6a18043358c328c03258c3e381cb0eba03e626088cd0a7a22e205cc017045a096200bc6df002d00c63118c67095e28b46d44017802e3aec5d58b3516aa2c045d68215107e21b43a881e704aa27dc3d08031174a0fb443340178172005c39285170c0202ac37b82a9048203e41f580650c81180628b860113661f143fac7ef0e2b213c0ce879a802f005c05cc0fb04aa09043a887150d39005e2c287f50ff2144c00b80ad1b86090412180f50c8235740678a98802f39146be85c50e1611e42968c971b7e005c05c47f98ff202b46e18241048603e407a86408ff31c2c6c28cea8feb1f1c120824309821ebc07a864101f235740bf8a988c03319c2f98573095e123462283b886c31f141b086010da51ede3db897e8da71b4c5bc47f1952229f410a8aac8f9b2d145bd821515cd1d763ae89f084872cbc5a7824317451f163e28ef316391f163e281e7184a2b9a3e2c9d703ca27aa0e5cb3315fa079c4fa41c989fa01140e4825303951e6605687938f261e561f787988f27227c1f388a28c83279c32089f48ebb2be40f38b2e8e932bf410a8b528e2f2e74596824b14d503a64f889c701d2272a32bc4a7165d18fe32b89f48aef15dc5cd46018c0218fa38ac4c110d91bde4b48852899313242c546f593ae27cc10a89e68d8b1a8456e827714f91a8613a828d152d1a762708ba08d3734cc17087e28d33142c07946718c022e8431fc63f148919ae2188ec28c7729bc4fd822114b907660ec81db001a37e2315c62b0c7608845d3824b14dd18be3178b308cb3297410a8a648caf279c61589ca8cab279c4fa82471395190612189de848b19041228b33047e2d4a320cb4b172a090c59542458492091458c463f87522e6a31dcafd04962972317ca1f04422b0a315ca47049627ea314c23d0e91189e5d0862595f2088452146019d020eac1d38a408bff30a42828e0514de27cc02583c701da18c2120c24116662c641238a628b632e8c5a78247048629b46148b2e848316c4120824314e116c65a9824b14c9) (ReplayFast.packedGroup 6 0x19e02f80670b3232f41558c590b0a1b5c162c2c50e990e3e2248dfe868f20ac0e7882680cf0d1c0908066868f310402f433587f21174283405f88363b3c090805f119107b61a988c080cb0b7474e80650e0a198c0f641218b5604840f8430380460e3c3c841218242232c408830318821512181c12111c508960c9883882430894090880e848f0fdc25086ca844b2b94620822502421932112c1bb02432b940908225188220da112cdf502432b94620820f15ca15b419a84a9044a186422981970b0a0c0c3a6882b07ba0f9c1f286ff0e0e2f841b782471066117c09084ab195611c463742478e9a114c30c8405048e0d1c05989ab0162306c39d882d1ba620c21f3c555160a11521f2ccd304ae208a1eec74d0b0a20bc1d983df07d220c441687350a1a144c6b143b38a62029c25484c30db61aa463083b3028d0c0e0c98225906a065c1128012848f11342ad8709080908960b28ae5066a22442e8886d044a091c460811f0a120f742638302848f0cac25c81330b260fdc22683e517c239a40868d4107a6323c344864b0d4a06041b380c91c3508965728335112221b419581650266164c3ba856d097a0c4445780a70a620f9c1fc845f098e340422c83d3191e1a14344866f0c9608940c082470186032445c83d707e2288423c8da087cf22bc0b284a9062223041fb844d0ab60f9431e8be11b7a1014086834708ae118c03f8c8487cb12e4323861b03020d9c06180c9085d0f86009883486af116c1ab43dd89561062122c593157903ae1a4844b0146091474280eb0e361a9a1ecc1131ddd05e636186c70d5a190c1d8846f02f10eee2ca87a48223043442c8110873b0f7425a86a717b90e062ce874486fb184c3dd436599c634dc449433f8aca15641fb844b067e10a21b0c9ab07790d0e2e18bce859b05245f882db11250a7e41c832f1129098e63080ec84bb0a7c167420580220e744168833105e16fc1024245893e0e0211ec2631415081634f80ec83ef2fc416f419f8f66067c3d641b78fce1f943ef819f8b7e338c62980ec81e71cf440540ed894239f2074c25d10dd032e418883b0a7a209a05dc4a10ab6113416640a589460752048c1cd1622168a00bc01707d20f7c44f404b88ae012c045c8a90c2e2292037c3e107da22e2033c653101d017e3f180578336203a011c02306c9012e3fd834908da115a024c6150efd008e0cf87608033146428b8084802f228c1ee88b8801f005c01183c30032003a016c2211491003e0078017005a2eb461485dd14e6017c5d283d9078e212a016c00f1602005c5bf81eb133e27da011c017005a07bc016800f00462eaa016c057001e2d540078bad1756005c36f8a490436019c34c8c290bba29cc5d2802d0092012a033c00f002e2eb42828c2909ee147c5398ba517b6091c1e3886880af003c5aa8bab160208543a8823d09d6149400b80670a6a0e9402b801680cf2eb45d582150dda19946158c2914e5012e1e38630805b0d84074400f801e00660fa8016801f005c00c800f04aa076461d84f10b0a00b40d5850503ee177402589f2801f006412c822d001d00c662a8196805b0064016822d04aa003e00b81ab0a0a30a40fb85dd0686000c00783f100ce0d840458d851b0e00c456a86710f51019e4f889f5139603a41e387aa805b006400b84f10686076461d81ab0a0a07dc2ee8cb3005a0964025c101128a00c40e686f70a2e33dc15480670de500b600b801903ee141461d8751078606ac102894500620734015ccf7083500660158017003218a412a85da8057006431480170a0a00b4079802a805b005c6148343003218a427b850503de06ac2ee83610006022c5be85f31b0e171c4e0856e8057005c61480190caa03a43d0401980322d4401580e301fe03ec4f98a6f17421304025808f17422e9c12383c7019618cc35d83f507e60ddc1be83a5014900ae0158253003200ac5a8820f002e2e9c2ff8ba08057006405e801703561414614834314de07dc1228ba113e603b40454019802e07d42828e0500561d4403780910ea21b7c00b81f5185206ac1a1801914ba00b442785d70776173437b40918dbe005c614801914ba07ac534401984aa005c614834303ea14140d585dd000621ac00c808b01da16c4335408b815a17341f5406f8dbe275c27589e70a4a00ac3a8801703ea30a431f866d0c4214d41d2805784aa21ac2ee402b8dbe005c0fa84e103ee1bd40db86df002e30a432c81f5041e138428281ab0e920d0c1e38057159e023c123802b0c661a5426285fd0bba02ac018894480af1b7c0f587cc80472c045aa821500d1005e02b8bab002e07ec580802300de2922011c057166a005c0ff89f7009a02ec539809101f607fc4fb81fb1756078c12987511aaa3474045803f004502ee02b8017166a2eac0f18ba501762eb20cac445032908c604a823117f10e3e0cd878e848b384401840e58c1217ac64b4057802e095c02b801703fe277c3ab8b2e80af005c034801704ae083c00b81fb00ae18a40d68245148a07fc4f980e51846134c26e81ff13e614645d080f1015a1e440188b7681cb07ec31d80e503f618ac3d04057802e01a400b8257041e015c00b4245848a005a1b2cc270ec10d861b08a4301ca29b21b0c0f101da27ea011c7cd0d3a15dc3f8837d0e962a54011424583fe07ec12b82530ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c3f384c112ce1f3c3ee832d0a7a0df43ed8d2707e90df62e58c6916720954559825705d6372c540436b8336259c0e187e701e61f4462a87d30fba1f3c2ca849d0a7a0cb43b883c90c0a1f6c38e871f17c21b441b587e308a609146a9837d0fbd0dae2e587390e6e33cc0888b390b5a1f7a0e1c1c303360f1462a87e70fa61f941cf87e306d60fd43f38c550fa6165424e83c90f9d0f16079819b0fa10ece189800e873f114c3cb437d8aaa373a1bcc595065a3b2a087c615112d0126024878281e70c0c12a8d2301e6043c0cd81b78fc6185c3f3410f8336043a0a3cb630e61043e0798a2b0de503ce0cd81470fc61f9c07987cf036e1f4c0b5849d0606043c3ed877106d7259c3ee410f865a16442298019095e034c6a187dd0aaa14f41e486050fb21c7c3688cd30a361f22079c7e70f9e06dc3e9832d028e1f8c3a887e5021e0c641be83030aaa03ca0dbc33306d5043e3a887e506321f9c3f181b706f2043a0a3c01919a2066c0a3439d90e20cb444a414798ca05ac3a8849d0e6e1ce43e787e70fa61f942ca832d063216fc69b871d0e421c8c6308675028e310c3ed8555073a1f7c0858dcf07921f721cec36f18ca1f4c1968595093a12cc1fb844911d60c0c1f987dd0a7a374c3ec839d19c214743e4439d81860f14644812f0d490de6194836b82d6006468a4357801e0c643a8434583c61a6a0c0c3450301059e0968166868f0064208402381c6008a1a0c2870d41082e2ea820a82a310540a8433f803235ba15ac01905690ace00c82b2856f006415b42b180320ac2157c019055d0c9e00c83268073006401c43218032396218fc0191815039e00c80e685530d04091425f8b5e137a12ec4370dd1091e26586fa82db11f40b640f181e21e72103c0191dcd07c600c894a83db006473d418186d62a720b3c36b073d058e09d8a4a82af30040b34121806a055a065c5d502c5031e2cd8cc0814b086c103405b8876016a03accb719c10066190801880bf0fa43d34057917e185c45d4055895e11c459c849101f202cc50940198032232c02f80550032234a02ac0550032237a02ac0191022026c02b8019119e1644408849d00be0734438805518be0dd445383c91179015e02a801907b901562b580198032017c02b88cc8033015402f8019039a015c1f0405580ae203402b805f0032073446480550ec207b4188855b15961eea02ac05700322324188805506a632fc46083290ab60df202ac05700be00640e687e110da31540658890803300640cb805500ae097400c883500be06840b284a903e215b43ba87790b7e1a0c46083f708ca017c1f781210a22145c03a81d5014a28a415480a7073a178c45c40558032065c02b80551122006441a805f083e07c412e85bf18c61c8c325871d18c204cc2b687750ef2119425b8311101a1dcc2548165028e1ddc2f48181115e14bc06186830e8226ac460810110da091c03f80c704bd006612e846500ae1dd43bc86b5026e015402f8cbf1a62285c00c815c80ab097409d859d04c20b4467b80550a32177212fc33f1145097612e80570ec1097620d80570fc2097c44885bf0b2a21b4196825d0c0e1c7c64186a30a32213a12ec53d12ce22e2065c32d1a6e1c7c64186a312ad015e02f8057019637a441d4205997a144455541218d0611943a083ef1356375c1de40cb863e1d44065812100ae15b430a8193032e004c55a82c5101e1194341880b040a1ffc69d8404840b11241fb85bf0c2a126c2ca8c63065e10a438c871d0e460d9c5f0836f0a2e20146e983791012101c477810d1d11032e02b87eb024215b430a805f0622065c1a3883708a60d5c26c87bb0e1a1c4c1948c6b0da21ccc1f2882b0276321c12e80fd194e08141ad80ca86af20dc22987eb0e9e1d342aa83e7084620bc08f870f07660f7c23c83e9106220b47218da506ae00721a3c057032e048402f8465104e185428c8823080a20ac1a3833b065a269a202c13b04c2167467b82d100e21772155c3b71841048620d80578242015c02f88131dd21e143c1856d026e05ac131cd5b18a20aac0cfc58300390486090805780ae0d4c181819f04c61f0c30a8a010ffe1fdc196841906c9098e0cf831f0ea2015c30a83111402066c07987d30fc61f3c2aa8bc2833f015c341830318ca067c3ff842f0f85067e18f875118ca015c2bd80f38b7e18540cd87cf0fa60cb469b871d0e4631841b781471b9e1f6c6e883e307e61f7202bc4050622015c18180ed8b7e185465f8c550652067c1b2819d0e3a203c131880a80af10142df861509360c4402b8c5f18aa32fc1ba838f06520d9438e872318c20dbc261824f01da02ee45283e31175015e07986150622280408780bb00ad043e3e1810f0fc61f3c5e187d2880b1014225805188ca04dc6398d311912006608d80510031112e1818405940a10143e18c650ffe10be30a87f7065a34dc20cc71f19061a8c2f244058b7e185424d8a0103361f4c2ca831f0ea21f3c1968d370e3a31840a387db07e61f741e483f58a2e1f621f9c0d50df2110c644419f833e1ec21f7c46517ea37cc0ac425d82762fd412e815887d728bc1108ad887c30f8446443dd8f021dfc4088ec701350aae6288b631945097e632841a817716fc30a86c10175048602f881303361f9a033c25f1055017e02f812100ce23243ba87790dad) (q (ReplayFast.packedGroup 6 0x15c42aa8c6906223b6c3a884af025a28ac1c7816b097e127402a825d0f461464089879b081206cc3638681053a0a6c16a825b19ba1e9202cc0470bfa01240284047833a01d41fc80f300b2118c09b84bf01b6172c0988415095a0d54069810b074a011c2ae872d19e61ec422981470f56305c28d8a9f0f3634043d28e8f039e287459183ab1649051e3b88e5307be14f439487a48217042c02387a88217059c62f872c81b701d402c85fd01e601443bf872d18aa333c3af811f0eb60e7c28b877a808f12b402383f900fe33d412f40d382621d5454487a080eb067403a40bd841e02f203ac0590bfa03cc09b8075194e1cb202cc19d0bfa03cc09b805906ea051c396809b00ea3224079837502d61cb408584ad08be04dc57f8be280b303cc24e80590ed61d8c1f18dd319221d5436c80c31361016602c800b0bfa03cc24e807519e62a243d887a70f56164416340598bfa03cc028876b0ec61dfc1f18369197e32442df8329018633fc3aa405581e60f1404d807501da043402a835f049e03cc65f83291dae055c648805901860dd406980db030214f40cf8d2707c60da41f28848833f036c44e884709820f846cd418190f6227c455884b06920b540e78b2081b721a443283cb10cd034e446888910c63bbc445405586ea002c0768c9102d6356c02a8cb50d9e0ef203ac0f301a601d40c0837501b506063d88c550385036e0798c5f01e612746488cbf18aa030c194824f030206dc2348879048a222203ac0d3013603cc03a83750f5a1e8c28b811301e60dd42e5816b0f4e33f43d484af06b23bfc59c8cb5125901d628b80d3093a067c46b890f00ea1e9c3d587a101b60f2465983ba80eb026c069819f021a172c0798465026e127476b8157192232fc0cd80c30652093c03a8cfd06d6219c4558adf11150dae03a836b0e4e12bc43d888d1096073c12a8e2f159206cc3a8436b895e21a4430883f07c60954717875103662c3203ac865113e2224423853d0b2a01d20cfc0f3093a03b43d587a70f420f741dd83c881db119409b8c9101fa056a069c09b0bae03cc09b801901da217c2b6819f06ea051c3d884730f4a0dac3d380d3023636dc64440d386da118c2b6816b003204dc069846b1b6e316c6d88d0886d7164422980f306ea1e84196872b0e5e05ac2eb849d01a61ea43a183e90692155c2af88eb1b16119c36d853b0a721aa437383af07621bbc5bb8532833f03cc04d885f01da04dc0cf8c5f0f621e943d587a10b22114c196853d0ee218143d4871f19521b442aa8cd317ca1e6a0cfc00b01e615b442f816b093a06040cf85910236193c3d587a7058f0f243d0419f81e615b442f849d030216440cf836b058e0f246e988670db232441ca86af0b6d0b1e00582c686d7219444f889d0ee222220cfc49d10be06042c885cb01e612bc0cf836b0792374c3d088630dba1b446a08e9d107d0dae005856d058f04dc3d58c511d11067e2c8800b0ada05ac3d38865113e2224648862d065a14f46a080c30cc21814748884707261c7c0e78c4b19060b1a0c0c8931176229456f886e81db28ac04dc19d00a303cc04d80510f0a02ee54487b480a3026c02881cd01e6051c0768a890f621ecc3d0845303021eac05d87a30f2e31543d240bb8f4203cc22f83f9026e12fc00c811f17ce1e6c05d87a51a02073c59a8173151502ee22f83f9026e32cc1998371017506062df80f30a7a10740c087a881db051c079809b00a2073424e816b15121ec43d987a10f4e114c2c885bf07921eac08587a907d22b2c38c40bb8de21c0204dc051039a03cc09b8147013623443da88c702d6314462a8d5b112e0914442856d1946067a04dc0bb01e6093c04d8c5f0f65026e079836b0e3a2f8463085bf013603ca05dc0f301760dd43d980f306ea1ec43d680f301da32fc0b983290d7d02ee24e80bb119e21c44538d1b117902ee07985bf06d602ec127436b997e3154194836481771c743918be118c20dbc4758c930175026e649836a80f30dd43da405181363ba403c80511dba026c4698317001e0e7612a8326813701e430a809b00f218540288edd01e63b5c0ab8c9106ea1bdc1ce88950186125c05584c10a7a16540e782d50d0e329421283e5879e0f8635b867919c101e60ce807887bb0ccc33b407980a203cc0a3807911a61ed44428ed702ae2a2418b8855112e231c16a81130ace263c36386810cb60a7203cc14700a203cc1ee83e102d60dd43d987a10f5a042c3d480790f4a16541968cd90e460dbc13485170f4d09a61f48dd080f3119409b84bf19661674199826901b2035c169801d066a047403c43e181e611241ba87a31ad21eca1eec14700a20f74079849d197e3154194824f15121ecc3d087ab0f4a16fc72385950f520f240c087a687bb03cc09b8cbf1912315419480c307ba1ecc43888bd112a3b5c29e859510a601d603a860487bb03cc09b8c89018632fc1948c55089216fc6b487a310c221ec43a8ed70a7a180c03a884080a303cc02883c588ca2d8c35a437d98be1fe21bccef7196e0de21b5cc5f0f61070e0e187ac830312ac1a881810771070e3d182450f4906de43d82451119058e0d781a90561055e09b8c51097e058c48f8156833712fc02c88a11a0104460b98175140d03ce1818d2303361ce439b81c306d606dc67987df01e6049c3e8811118aa) (ReplayFast.packedGroup 6 0x325a19cc58517d90cd62c28bee862b1614272401d8b0a0072184c58509560fe474a43038f1a15fc10a83ea83d7274c55f81e91599079e1118aef158e07a44ec41e5843e079c4f681e513c1079e0f581e716490b96172821f139207ac51d42e5938a28240f48a0e852b189c1ac821f04462852129c0ff04a60efc2558dd684ab161407f80b31751094e07f83bc841316141b0410585aa0b8c449400384e209ec0e88209007618a4180843f05ca3ab417c80031792136c1818255020a0c2418a825304b2111421985bd039a2dfc57a829517250c562568126861318a4611818884ab04dc0cb81d1041200ec002827104f62f2426d862904aa0832181c27104f60744104803b0c522f2417c85d31da90b960e88209008610cc23c86e104e2049c09b82e505f716843a842e583a2082401d820f0a5618a2164c3151021082613881d104f60424104812284b3262c16a82e10fa508261648137088a10cc57d82fb1e2e08240078cbd0bbe06ec31b88388413161416482fb04e20b140e8827b1792174c0848139003a10cc78b8155026e1114181809505f20824172860b04b10c0e0cb825504e61d4217dc58504e20b140e8827b021204e446b801c84b31d4417d810104b10bee28c81cd00590b262c28271058a074413d8109027200745e485d3059210342c2843f0872124c1c2809d0c510b262c282c505f6191409c830885070c0c3b041cb9a6621420d5c7ef05aa1ffa061c991129e09d44be408f811e28f41418a30811f09d41478a3481132d84549840316b10176216843d0b79009e12a875100ba009c2a1405d81f62bb452d805d004f2bbc12a852b0ea2009c5748089141e088c573832706f62bd457683ab0671022607d8aed14b606ac06140278a561d4449c89370eca0bb45738223141e03fc07d809513aa2bb452d8af1004e2bac01f871680bb2bc4566808f04aa1d4412b80e315de150c52980ff15822754044805c8187030c12a852b03962bc20d5c24d15e1017649c8505137617745778af1000601740138aeb070e35942ce833481132bb412a808915dd03b611b8bfc811303fc4d2893701da00fc1c689bb1a9a0222076c0fb134a296c07f89d515d6009c57840898b0a06ac20d89bb0bba3354164808881b703b41af81e901b50d7e4f781e715e900b60168b011436088c589402d86be00b45d5435f843e087452a435996160874528435586aa0d645b48285171d0d661aa829104ee2dd21aacab9153609e4553434194ee2a0c10d89fc86630cc4140828d15c2085459f433191c20854547827515190ca65a48b91043628fa162c775058a0c96004873e858b0b143ba40f381e61b12182c47b1b510b962c281ad1ad50b1e43f800918590a762288db885370c943a841838c9e060c66a42739c5209cc589821915b109ce108821f16bd098e0d68d7284bf0c8c12c425d897e065a0e1c1c3095a37ea11ecdf5101d070e09d85050b4e06de16982eb05a1067e25e8963097e214400988228103002404040479312011c440419d8fee204c19887ea833739ac66d4181843229620a6c14d13a208644e741678b7e10720a3c0990a5614a4249414587f212ac0598e9680eb0a8c03a413f8e2223b2098c4ab1dc9006e003801b02120512096c1651ae1042e1ff813f047903ce13e8341051209cc53c40ed9652278c0f58ac881d30adc08482b081b707944ed40d3921e056a05dc44f0811026e18b82e4811709bc13d4059856e01641594079860a393a03ac2a115e6105a02cc2a11abd011e023800e80af046c01b815880a300644914037806e00d415b404995c607140ac404786261d42005c0ff02b100260ce8047001203cc02b800b00a1011e0ce80f3188203cc004804900b2114c02388c7110a215c2b18c5517c2225c37f85b2808f00240798c4100f203cc004804900b2012c4638047117e1ed41be8f0f04aa22a445a86ab0ea1016662088d080970024079804b033a015e09b8bd100f1012e0ce800b01e6012c0048051826e2f443c180ba809703cc620804b0092002446888c7110a091462a88968097067400480f31a4604dc3c287830f6a05ac2b682628093067400480f3009605ac0248ddd10b204c4661804302321e0c32787b4809703cc2328009026e012466187850f061ed403c88c7192231547638ed70336225c439888501da215408981cf0096145c454404b90aa221406188bf07c6012c1e588b480973b6c3a885e703662b12024c0f3026e2f44023c0090f060142004c0f30bfa011c30b80490012067451c87f913861dec5444009833a0022024c0470bfa012404d40098096002202ac9e50a320962025c0470bfa03cc09b8517194e1fe2004c0f30bfa011c30b849d00120e9402a87f90116230c0258c9106ea0fa406180e900ae366c6938dad0d610156004838f01e6016409b849d1456015439687310f4e1eb43d183e90692044c20386bd0d861b1c64486af0d5a190c0618a7b0f5601d43a889e50416221a03ac0a71a3e169202ac0f30bfa0164515800900aa0dd43b1876f0eaa1d6c1ec876a80130e3c02c80f30bfa011c2e58617093a093c00487f9011622c4648837516723c3c06180e900ae155444083e306d2044c69483ce8013093c2fe80090f521d9c02a400980b203cc2e5816b026e2ce403a80090e5a217473f83bc80eb01642fe85cb1672))) (q (ReplayFast.packedGroup 6 0xf0c04a84cb003a11240e98060883308dc73a82b308310c7e174831e877f122c2448029061903b623b848b07f202946028489090e0f0423d82e4814b07ec05283f91a6a121c23b80ed077d0ab604a801c83fb244411189b8814b07f415680a5054200641a2c48b09120b96114830c855b07f405282a1055a058e27b8162814b0d1405284fb0892156c0fe80a50546122424580190401029636f81fd00320b9424483f908ee17e4052829702ee157446288b3022a141a2aec3f90aba178405788ac82ef24344cc8177125102960fe82e50032122423b85f907f20294456881f0aba0454486455d87f60eb44d785e113290fee48085e11221029617281fd003211ec1bb82bf014a141c244847703fa00642fc82e5015e0afc1bb847b014a178408a881a814b26bc48883fb014a156e114800088f711ec2ae80af057e156c11189108abb0fe4405447b891211dc2fc83f9052e156c23d88ac8ab702bc15f82230a0f23c4201890888f70fe405388c50632240214bc92b122205dc4ce428b851624ac144898c85170a2c14b8924874723c4488828511f507f60fe8345885610d41c842e5890e11dc1dc408f8a0e023c50742df929a253c24940e983a203a4084827b00490ade46a8357103907ae1a2819683a30adc0e8802481ab035426d83a283d310e421a83ff0ab9060652f8659043e06020f2c55b0f8a079416f81eb03d2086456342118d3a084410c821f15a508465ad821116150b7e4e9821913b106060c08a5e85932d745d38211161d08764cc890d043a251a163c42d0ec9079e0f387c4806700cc01d815883cf0b940f281e68427002443f4025858e1ff200dc2130049005600a801a85530c4c16441af835e153418a41f1858a0aa20b1c16303e10b3623d895c83ef07dc16682de87a30f443fb42cd859a1f8a2afc3190626220a04dc27101351576030801c8ab71f342ad8acd043e2d1a2adc21104322bba2acc7f30002266410a893a87430e843dc41cb8396259204cc0990851155e00487ee8a8b0dbc186453b92f209dc4944539901e232429386528a6b236446d84928a67044c236c46d118114c60a4841a8a5f0b64294451f8a3e120a033c067112114ae10780bc8a53224400487fe868b1ebc0048790839709c41a281ca8a4f2324004880e81970bd4065451f895a127a283c08f0a0d140627985008a3b25dc4c18275127d143e5528d591d89142611f81a28a0f283413c8a1886b30d6461944f18f1211ba0b3c8131022201c40681671011043e44a810f112113ae41c88350c2a20ea14ccad915260a645b0424f849e2302272cb0d156e0a045b9405f91d20fb402f44df8012064c41742e985d2137c0cb42e989be0ba2270c82b0fd6091441b423d802208f226fc23904ae02f419384af09be074c235803f17a9137e6448137050513762378ea30366136401344c582320072246c1b3004d11be00c846f10fd06e60dc848d1a7911be00c84c508de00243fe44c582f6131226cc0190875131600c8c2c88df006441442d78f861ff416b87fe8197032c237433392660c2c1998aa487d70e340c241419d46095c202814107d6008473f43eb84ae10141de414184ae10140d48141027a0822025c04b11950c260d0800906ae232a08bc1171a8108964178eb3115d05164658009044901d62558dd9073236946ed84bb06720c240a2882480b311742bd805905660adc28e8074841f083c1f543e7841e0f9a1f2c20f07c90f8610783e08987083c6e34103841e040a0a3c20f028d098e1318750827f083c09f4047841e011a02cc20f00b101e603c87508557083c1554357841e0d5a0c7c20f031d12e6107899a896f083c4a041d9841e076206fc20f01bd05461078150896b083c68e44a9841e2372105c20b0ea1129e4f287508947083c4e644a1841e34e224fc20f12c1125e107891c8923083c4a24485841e39c2241c20f0a4d11ce10787ca88df083c3be446b841e1a5a234c20f09e10a9e10782a688cf083c2e44451841e3b8a225c20f0c71074e10781d28893083c6f14445841e308221ec20f0e21081e107820683e3083c0f8443b841e39ba219c20f1b9510be30e8750885b083c2954429841e35da212c95f0ea1108e1078de4883f083c4d2441d841e355220cc20f146510461078d92868f083c1a3440d841e31fa204c20f1845101e1078c36880b083c5fe43f5841e19f21f9c20f0a510fbe1078bca838307043a84235846a1d4211dc23b0ea10c8e1918750846f08dc3a8423984721d42117c22f0ea108a61148750845b08b43a8422b84561d420dfc1bf0ea1071e10781c6817f083c05f420d841e0832193c20f064d02d605a875087d7347401c88d709562f321f3c48b090a12440498c3510b60562128c2510ea10f9607f885a87c7098415843e19b2613ec4cd815886d702cc1b541838b0a060a0a2c5850289098e2c2826287bb16146db40798b0a01e2102c585040903962c280e480db1614036418d8b0a06321ecc58514510f3e2c286fc879716145ab43c98b0a293a1ddc58515090ec62c28a36875f161448b43ab8b0a32021cfc5850b450aa62c282a8872b161467943938b0a35121c7c5850add0e362c28ce4870b16141c243878b0a33ea1bec58518350dd62c285c086df1614322436b8b0a33521b4c5850dc50d862c2857886bf161437243598b0a) (q (ReplayFast.packedGroup 6 0x64162803b070a019c2c58549052d030e0218327015a17b42f784f300320b1417982f10a9a0c0c2c583f9088a106c033c3f90826117c08c811d070a019a056c46f018626fc4a782f10f15019e1be8500809b013c22c80090349010e191801b853e11bc00c8067039a02b43c4810905d60484487812717d604ac01a8043003632fc12881df0bba036a00dc46f0f120bc417580190622065c0408da71852036c00d82890572013456c828f16c101360d18b0713b62c4c0268ac883470a3c59e8bc11766142452b401b97262bd45a48a3f1c7613bc00d412180ce073423780ad0f120bac178829f00320c4420081211792135475181970102369c1448af517222d245c08239185228fc5948df1047e19a40d18bff03c6036c1018dd51711077e1288de082433a8c01840ad80ce073414f801909e630c42c685891aae1c0c6048587081602b466e82fa81cb047426240ad88de030c20080ad00d21332056c29f08de00641bb851b0106077c05680db0716048415e40ad95ea0d345c4406780320b1403384f31cce0d62033c29f0ba20a8c6768c3b058a31f403380ad0a2a146c14583150c1210c412340ad88de1e246e183d3010626ec1208b1a80cf11bc14f80190ba20a8c3c48dc3037633b461d82c5121e078430682ed066e019c072834f04723a8c04780a30159019e00c8a6708de14541e98083164e073c03342a380320424175859f0c150a7e162846f053e210c1518323057e1744333860b073e10c427a84170d16230215fc46f053e0c8c15182bf0ac611bc42182c50376199c61d8113073e2aa428a8082857f11bc14f884306460a8c0dd88cf0cce30ec16188930a4e370c195883685470a7c2378843094e073214fc46f003213cc14f82a30bde10ba15ecea305050a8e6048984853f0c8c27980190a961c0c304429793521332148c437019509e613c883280b7016c0c2400b80162db2145c26305e231f2144c80f05b21ffa142cb8715460a145b24147828e133a13ec2e3104509e62378197047a138212ac84f0fde013c6fb424b8032235c1628239093e095425a41a58ffe073c3fb404d809a08fc0d2420788aa20bc41688330e8620d20ffc55f05521ff20a3c147146a09dc51e414785220a1451840f18b5215242644027804e2db40f181ff01e22752065c2ed05e2032a078c0270a3607d428a8aed15e22b0457785230a7e296c07881471bf503c625684af06ba02f457580f1141d051e0138939126e081c2a182f5028d081e23580bd040e2f52118c48d16d9086e012844b0551041616481050432087c56b4201807a0abc012406f8ff601bc3fc41fd853e234a045c0e9011600920fcc00f129a087c4de41ef804a2a9401e41d7886211041c88cea82ef02f463481cc82c72eac5d28b9f14e601ac4fb414f960e003c10f8bb0822b2e441118a3e820b1d2416440f388f23bea076c4b70183025425a81d0815f11941ec408d85620092041c10510a20b64422404f8aae213a01ec0f304f900be28d8b6c80030294017800103f203fc5088bfa8003020c017848b087200f40608000807b00bc01e83f907fe04a415083be800300bc11b803d00020c7c04183f90fbe241c0a6402f814a0fe4602800107f2121c23b83c1115a0454484890d074e242a000c3f907fe00bc02780ed005e0fe40528c050912121c23b814f02c60a8c2fc8177078211ec114800107f2029460282a3015e09c40468911052e26bc0d3c3ad100d023629283f9014a30142f084e7063a229c34686930cca18846ef8537011a0d244844177829e0fe40528c05005e058c15180af01da06a401e8237043200041e1809502ee11240f480fb046105de04a83c3046e00f40d484cb08120f940f4416387f20294602814f08ee058c244802f0bee13e20b1c0af051600920a7c0ed005e0fe40528c0507fa0ffc21b8439003208d418f82f105d609bc00082d3043607bc48488f10866100c48840ed805e0fe40528c0507fa0ffc21b8439130e03b415f82a304de053c0b181b703de3c620b1c92913320a240bb87fc829f11cc11b40ed87f20ffc027c041054204aa017c02f130e25e4027846f046a14ec13c84111371013e0178979130e0fe40528c05135a121c23b8419078210dc21c899901da00041e182d112b20af4027817710062002027c3c312b2053c4c382bd0452069c1fc80a5180a26b419e841103fa13b42a38c0f0cfe187c32f86eb009e1484204891a829f13fc4db404f92b2013c0eb824b136d03b62458489040100be20c848b091200bc0f783c300020c342378235054e3c6410d83a2805f0fe41ff8439085603b4020814f02c6006401741638916122417280ed086e10e4168848708ee0fe40528c0508320f0424485070ab6157420882bd0bf20d141118995133a0eb413c816310ed0d161fc80a5180a24241fd889b069222620a7c42306420d12076c419091612240a7832101da13ec1cb830c829f121c23b83f9014a301420c83c1091612240a78229046a0c320a7c4d91c6e10dc21c82d10916122424384770a0e156c2ae82bd0aca1edc11188f1029e14d22b2c3f9014a30143e087d70faa029c484455d91fa088c4bf455b92ea088c47d450792a6088c47b44198352122c244803d046e0efc20c831f061a0f0c04a81d303d10efe11b803d0352122c24483ff086a10e401c830d077e) (ReplayFast.packedGroup 6 0x39fc12f852b00d5002e6918c3b0ba212f4040846f0032002c2958257010608c46f0400b801601ae6a081a300d5016e237801900b6072a035c08f08de0cc417483410a8609dc512405b818e096201cc8c901021f8200ac05b1d4600e400a808f06060a9c12b805a80730054047809702b2047419440158072080c01c8015092e0c9c02d808f08de01ac0d980b105322a4c17485ef0502378406a8b4280d7016c07d8039002a0c9c2e5809708de25344a78b1313b629845438b0d029601ac584803f094217bc42140b1807211bc10a8abb051a2e4201cc01509220c9c2e5808f00320b1401c803b0a3e127c206836f08ea12044b989bf01be085416f40ad871a322200ac05b015a02c405983270b96025c00c846f167211cc07d80cb0d2207c40ef893501020052065c0b101660c9c25785cb00320b14090838502b20da45f540ad811e02b418140b9824604c409540ad80b6025c0a080ad082202a2056c0ad064d016e0f581970506020402d846f017231541448a3f012e03bc4f7405b82120a0c0408019019604640cb8127097e04dc6918c5502d60bbc0f580f5007214ac19185891cda117c255805a81eb0bac0408097011e11bc00c815b08be13942c480f5064627a44ed821513f1046606582830102025c00c80bd0646162422f8197026e05ac7508bc502b5032e06582388213006411d847301970c9c05e80ad8b962ce204bc0970472032a04bc321019611bc00c810901fe0c9c1f280bd015a05bc2e58097090a12bc10782df051a24b2084c321011e089a065c321011e0c0c00dc323009e006a061c0ff16d902e600c8311004607d40cb408f845602e404740bf9b4e02a205cc2f705ea006421680b908a213ec002820d09b6013c2c3858b0bde198409f40b9885a0bdc17a82ed05e2006416283270bde013c33080cb0172025401483e50996134c26d8da301860eec6d084bf087e02fc1dc840f0249032e17b82ed097a0a4430540b9864e013c2f7842d05ee0bd4178846f0032046448c80cb1b46083446b80b9021214cc4c4411985da10b425f8905033a013c2378119097e23d4053837b044904660d9819f04ae0542084c8f11252088449040b988de24bc05c8118811f013c047822f064e042417b8b388213023c1178327003210f40d882f705e20bb423785f1095a051c084835506420f0c0ac82cb0686055c0d382848213023c1178327003204220a3c08f1a5e023c117832705e20064237814702130fbc084820c82af11bc18880a7115a2d044584091900e203c0be880a811f023c17884f0811f013c115808f09960bc4237878705ee0064193857d11ae0832047c2ed01220bc4237878705ee0b1459c839f04661fec4c480a7011d02461628090817311bc4bd894d050224b202dc05b088d013e0ab8081050611bc04080b900ce013c17084dc82af02040aac257050504d64648113801230b40c9827d106d041e2a9831481a71fbc16e87fe818f315405cc0810835021e26c82348103119428c80810b3a04ec0db85051df102060f080190a1e021c69f839d0101021e0438ea30101021e0f0851900320c9c2b985ef0ae215a404380c7001600e446b80b8818f021c0f083270bda17bc2b98465049631d2043c1e1064e15a42b885ef0ae6006428c8433010e0b1428580c705ea0bb42168cbf06f6041c1dd80d31209041e193846f0a3a034e28b817902260592063c4650a32020400c81e108660c9c2f68573010e0b142378543144a06ac13b827506820e1c19d830f0eda05b415d85170226222205cc46500320b142038dc1026a041c06383c8810f02040f0851908ca00642ce815702760b4417d8505064e38142ee857301a50206285851902aa0c9c04081db0de232cc17d408182aa078428c808702b22b8c13c8381038a065c0f5846f00320c4402780810a52013416a80b913b907160d0826f032d055628c825e810f065c28c801903c207142858e05051600d45b78155097e021a145c38104f214642378691032e2db419186f70a52013416a897084f31664308819684df036c02741e184f209bc0f04279851609e4237878904de1efc28c89bb1d9e0a2c13c846f0dee14a40268f14851709bc17583271d46049a13cc26f064e08d20bcc8130ffe0cbc3f541659d7220b2089c22515b6059405383e90ce611bc1888113069205e43a3416588de20d446088af02ca044c274856084df0b1465e859704de0d7c1d7822b01e509be28c8b6d08ca14643df8cbd0b2e33a400c8bc908c211bc16285cb1db22ce424f808f070e37841128231014e06aa128c265003909061fc84ad058d00ce01983e7083a3a8211fc4ab0ec908f613f83a912d62e12101c01905d2130a0fac13717a202020f0c32705f5035662a8019058a0bac2a8826f1b4e0dac04b80d483bf0064162841b192a19ec1f541a385d6049a0a8c2ed024f065c65f828282430b14141841b05d60daa08ec0190622280420d82d71a460202084c67b02a2235a033c7c300121f82021c52718aa14ba00ac043064e17b42f7801909e6030c16280ad0232019c08480ff03ea02a420d823d080e00ec0f88bf5079e005413c411982de2f34249809d0605030e1fc84d080cf11bc061869100860c9c05685ed0bde00640848067182a041c222410981960c0a033c46f0186106c3488043064e02b42f685ef09e6)))) (q (q (ReplayFast.packedGroup 6 0x12615e804901be01de07685710ad2142c131404980d20a6c02480ec80bb058c3f58835093a065c20d814900ba118c03f8d4d1056032c12a85170a720b7403b80a702ee255430c8144814f01fc23184c107be20c41b6887d0722046c01f8ea30222029c06040778836065c03f84631a9a20ac72887eb106a12743a68415023e05144a18c770c3201dc4aa801d07be390c41840cb84ae065a02ec19701de032c02e40ef81de28ac39284ea81df106c3418833029220d403687eb19fa05cc00740cb8fd620d420d8539019610540a2861902bd032e03681e3029220d41f487eb10660e6c0c48cfd02e205cc0658eeb01dd06264198539029220d403683e90fd6003c30c861702e6051441d8c5d02460cfc385806303ad05de41a841b082a20cc3f5849d032e118c03f8d4d1056095c12a81770a720b742c9800f02e6365c0c3c55501d905de5fa84d682c71fac094819682bf14e441a841b029201b410382690dba1b4474e882b190e24c4616414f902600244664149831a22ba094c025001e0c4c751411d906a004c085c7250a71041603f806c80ef116c03b8d18817f073425685f5008e10ba057c39900cb353c036404d84aa0134032409584160d82036c8a3015e061a02ec25704a901660718b6c80a321b400487f6807b06bc07a4039900e00244574021823a055c1e38104802f005c09a80ff01f600840a180950b96042420380a903120be4157803d00d9008600b80ff01f6095c010809507e60424203817905f202fa010c08f00ba124442785dd02bd005e010801700ba232c09e880c802f008400781ff01ce095c07d819f1326068c07f8095041a10b4203801705f200e40288725069608fc7314051801e07fc07381cd067606042dd876919ee042c7554017812a083426583f3035a003c0ff80fb13260e7c02881cd003a005c0c085bb0e823aaa010c0fb033e264c0d180ff028605dc02c841b035a02545fa8407079e069c0a7860f012a08342658407029206b4094836f004238ac1b14129812a101c1f98129033a0aac5f5826103fa0c640b141a797ea05240a1809500b20bf417c82ff18660aac106833b02c633dc0ff8e630561068e07d814b028606b404a80ac833f03fc0ac817901f6106c0a5814305f2369a0a5cd230295063626f880682a72e0c5c583ad04fd02ee0a980ba830315ec00b4115822a003a0bec209003612c4180842d1a19002e005821a82f3002c1004177801607e20b1c00b02c505be00582b682db002c0f7414f8016053a0b2c00b0ab10536005814c820b002c082415f801607920adc00b03cd055e00582108133002c04c415580160b320a8c00b0a89011e00580468297002c184402d801600b20a3c00b0529000e00580028287002c139413f80160eca03cc00b00f104f60058356826b002c2a041318016112a095c00b1dd904a60058428824f002c18341258016382a01ec00b0079048e0058e728243002c722411d8016060208cc00b1205044e0058e028213002c63340f580160cd2079c00b127903be0058b9881db002c2f940e9801617da06fc00b0c510356005830a8197002c52140c780160c32060c00b149102ce0058ba48037002c00d899681632ec41118a4c815f228c0048804812f002445c408f801631a2019c2830066065a046c00b1d7d022e0058d7c8113203c17387c2810f002c2e5816b0665020e1928774810317ac18a406d84261ff2035c337031901861bb8cb4801f002c007405d8016130410840538272014c0af404b8632012a027c00b009e016c0cb801704e63afc0bb405b80160304027405980162602027c127001618a417c80388087002c0e840418016087410f822311e500e6005827b0119009e58a821f177d005e00580170a32107c0e8803b01d20b1428b850b0a2201743cf802708ba30f4220859d07560ce425481d301fe076c12380610559009e0058519002e107c0e8803b01d20b142858511004e010401c8095003a3aac00584650e8203b2020c00b01d207440458f01025100e6005855900ba07441628039015e03cc19c85eb090500e600580e91d560742013c00b03a203a43df8eaa802f002c2888519002e009c01c862907c6009417c827a804f002c16280170a16144428c8339004e18a417c83471a92022a00bc0170016144428c859d007218a40e880e90f3e23943df8c3d059e0fd413081288073071c233804104c20aca00bc02700161444162839f0a2e1464314829516da17cc0ec842d005a1bdc0f380fd07ae005c12981d4804f144428c81c70082002c013850b0a22146403684051806119c0738001077a17cc21682b306022daa013c00b004e18a200dc01b16be088c5174027801613dc0fd840508760acc13380590352142c5158aa1077a0ce418a852d091e07b4184899700360a4c04488ac8037085c10c8a548033353420d400b810e002a00ac8c1116e0f7c456400b8036023c0058543002a055402d401581020054047800b0a86010c2374015811e002c2a18015003211bc20d8081032e095c0418c3b1312258c17181348017002c141800b064e172c01c816b00d6023c23780191cfe03ec0a18da7009e0bac1a18331004d01ae25f8019183a14ac09e8e7e8073106c005c01508de00640a4808100162624035819704ae258c11882e3022600e2035c3270b96006425f816b026e) (q (ReplayFast.packedGroup 6 0xa425385550a062f8437f8005004a002c01885b31121002e015800502522622002c0291d46001c2eb8029001e09c418e868f0ca200ac05f846d011e1fec29c844d131205cc25385550a061af4357842f08f204d40028027119a002c0f5819705063a842b687c71caa22e41d883dd00da048c22b801f0382046c73b81b514fd00a60158989004e02fc2368007011e1fec01788b9000207ac0cb828301d604dc014806c805f000401580470a72002c0cb828302d63a842b683dd1d362db2002c02b000e023c3fd8005000200bc02f40058056001c04780051d4601ba002c007085e11e423b8113094e00ac29c800b017e262404787fb0416376c0028129032e017c1418031026e0db423180f1088d009e0158539004e2622015c001048500a65f28b6c804f185c00480179bd620ea005c7830c2e1dd2003c017000e348c0054017802e006e00081ea802f05ec00ac0e3032d0046231806c8017002c41c88370c3220d2005c725000f00040e6851916da0734007800b11961dd400885110a16082c0d0800700fd004600588cd039a00040f580ab1172004428b806d0f26223c35b863500c602ac00081eb018a003c07b8175034100460008011021e073467b82828023004400780a700d1004600082830016233437b8011000207ac00580ab001e232c45c85d906f1004600881cd0a1600045b6800b0eea025410240118016003c01288cb062e0682005c00b09d600240d0400b83260682003c3610756041a002c38f0849000675180070022001402e82571d460014000800f000e004412a800b0626009400a801b02562b6c095841b018205cc0c98581118214e40768c8f089a15546c7401584ae3a8c0028001001e002c1898025000e095400b8027002a04b43248c83018228ac6478538804f000400d800a802f000400580170037064c44840178002001419d82571d46003c0058313004a001c12a80150182064c51580c9039e14e445c82dd12de2c7a00ac32b1c0e21ca005c001000a005419d87f70ffe0cac00585391312004a005cea3000e0044403873f04ae003c12a83950a2e28ac405806d02460094005834903662c0a003cea3000e003c0278015901a01d40854007801e000400282571d46001c027833b04aa06940d089bb166d001e0ce831903f9000661d8ea304ae0004003813b002a16743df846518e6040c00b8119001e04fc0208025054a282a00ac00f0a72001c09d800104ae00147518319062600940a28c87194e0984047856d067e01b40a4805d068e004c0c9855507c211b43ba837f02f222e408d839307e1004600c83050211001e002841a8003001475182570002030c36f802b1d46095c00780fb000a14e44c48011004e050c3f4883b0a7a10b40148e351a121fb2000cea30002108c01680e1028d00060028ea3000200b4015898880033a8c0078005033a095c2028001077a001c00a8a2b026100560d081ff003602c407386cd09620b1a003c001080a003c0ce8989003602c4216818f07860bfc17c82fd01ce124c00380ed0962340c29883a0800f0954208819b01120452002c007000a095c12a8ea3002a03ec07e846902b50056751800702d610b4002825704aa12fc6488cb31b4e322417f812f0872110c24983db092a00dc01680330202051c294800f011e090407680630982203403380150aaa05cc16d844f017500de00b8ea2800f0014751801701bd001636f8ea304ae119c751800501fa034407781410002095c20281a9097e032c00380571456060401b814b02fa12c4216816b0eca026202bcd23000a03f4077815902823a8c12b840518aa07dc08a80930ff5001612b8ea3000a132c25c8100806f0564079400581de3a8c12b800507c213ec25184b901e500160778ea304ae032c7518005006e015c10680f3829a019a077cea304ae040a070c4c11019032e27b81c6818323fc3fb408b86da01b203fc317004901d661d84530966348c20d8075011604ac02e814903261ffc405859302660304036807f01da155428d80cb01a6335a065c4631d1a3a9428140c18256202c06086bd030e109a060c12b10160fdc3648c9906ce20241ea8479024101d603a80b7828a204203acd230836114c2d5849b0c320044415805d00ea02dc36d86dd00da2f843688eb11d3a009412a8d41098e043422a8ef5049d01d630c80110936106c3a687eb105602dc0368dd310620e646d280751d46093c00c8245004a15b410440b7802220ac2c9874d0b56118c03f8d071d461154127801904ae0e440b48ad11b91024e11e8152807f148c0de4021824e2ef200cc019018200fc04980b70042101205bc0c1007e006400b8093016d03061c180188043095c05b4019803207ec01040198042006406f8257085a0dec0cb8033829600b2010c405003200840198109005a06ec09e8144806700840848405003200cc016800f035a2a84053c1a1009f0c640a240338032037a010c0f900330edc1da8019006611c4027840501f60fcc0478157028600841eb84c102dd013e12b8033876e00ca00cc0a707f2029400c804f16da146c6224019814e029421c83b5076e198473f8018814b0fe40528c0480330edc238847f086a10dc21c803f02ca038407f8257035a07a400c81d8814f0ed41db849301ce009421e825d04ae09540d980f3011e0aa202dc25700b5) (ReplayFast.packedGroup 5 0x16d4128400d808a06a400680490835011e03d80450052011a03dc0570705011e02b81a9009608a40f685b5015900a611b80f88027004c0234001800200a203bc001012101d600080d280e700041e840718002059a037c001101101b600087fe80a300043fb404780021faa00bc2370cb90046008845f0069003e0078017003900060008051008d01ae43680011019019e0728cda809f013c00e403981c600e2031c0e301b9017e08081ea80bb04140f54057816a07aa02ac0d103d5013e06681ea809b01c40f5404b81fa07aa024c16b00d5010e0b68042808f000447f403986ee021201ac37706c500ce1a8806c8063145c036402f8a1a01b200fc51300d9005e039806c801f01ec03640098386009c2e584e30afa082c18a40018002065c62a80088017053c00b40098016002401a400b80660124002800b00621dd441a8039119a0cb4017871f0e421b4433a804704aa3bdc0f5801f0a72001c1e2800e803f3a7400f4047806200cc41a81370eea0124002804703d63b5c03e8c8918a214e406883cb1182091401281171d36060a023c00b000a00cc0248039119a0cb401787210d66223c020c51b00d900e60198835188200c2019c191003500be29e8f068017002c0368041006600bc0098046805f00c428d8255000a118c02481cf00720cec01789a6807305fc01c80478a2e14e201cc5ab0062146c041800103d6053c09b80090e6a12ec2318039008e14341ba83fd19ce16a407640478146095416e85ab065a073c0028031016e0d9404d895100b21c7c01288c10da2320c1fc811f05821b54680825b0842288c2aa823705690106018800b00da0104067804718820172024c5291055011e0dc80130a71010645c80970091002e00580470082001408e800b008e0104024c193032e1d3403a8aa10a71011e02088cd032620ea020cd23029d002e0058032801f02dc04d8024801700d42948001001e07ac00280410bfa00d40078009000a02dc04d802502d600c4041800103d614a409b800500d2013429c800b0309003e00280270096003a020c0070a7200de034804c806b00040cb40339172025c0c988308063006c20d819900cd00be196832b107500b60008282804f009c2e580e88053201c1f6880c804f000401381fb16d9009e00284af000202f40164013800a004a00fcc5f00d9002e09b8ea917a631cc01a83dc800f002c02480070aea0004116808f0f7a00a2005c0010015001e0008054800b00040038005004e012404787bd003e03b403b8029810e065a013c00b0009007e00280070536002e28c8b6c800b001c047802b0ff6003c29c8989017e11b4226802702e6))) (q (ReplayFast.packedGroup 4 0x7ec02c80108007000c002808f00360e9400b8019001a02dc3ca8bb9161a2eec00e80210a46018418d8ab6802f006c3ca83bd0dbe00141d280b317722c345dd8bb5003a087c01f4003803e00bc00182c50671000e020801f005e05ac002801b024a0164011826b03b6000c114822d077a00cc6eb80db04a9000e13584db07fa010400d8059003e00c4017816b097e00f407a82670a9e09b401280170086000c06f803b071202e2011c263010100760598b8d050e2c32009c01b18aa0052007c42d097e0b1c768816b0132003a008c00d0779003e25f8765031500360e4800d1a6a00b400786830a71003e69a8353002500360df804509fa02940d48029001a008c00882370452007423c847d02aa12ac1508261006a15b40738d01008e027c024800f032a014a023c15d026e0194031401d804615b401480e7014a331427e8045002206a400e813902c2003c65580348047008c006c04700ae003402f404780ae0e0c01480450352011c025822901aa0544132804f1c11012e02a822903d9011e0068029009601541148047018d012e014800d008a06a41148151011a011e15080a8801b012c03d800d00ae00a4073804509fa02940d4805d0ada013401a8079003a0124255809d0ec90036014804700ae01ec02284fd035200341cb804982a2) (q (ReplayFast.packedGroup 3 0x140358149053a1b6c5f082c50012217c03b8024801f000c00585390b2201ac0a4829d0db62f8436c8c6b026e01441628753014233643ac824f00da093412489b514ea117c59d837101b2035c0ee81f300cd0036001814900d60144015800b000a022c689800f1b761b64635800d002602dc050806c801f01ac22980310a710036001814900d6126400d80150056002c1628005000e14e4020801f005e1644252831504d601d429c400380360054002801b000602bc2c7835b088610d41b98c2901ae0034007806904aa036c6908038801f0034002808f003601640a1800f041a146428a805b09563982006c01b0dbe) (ReplayFast.packedGroup 2 0x14001800100350016001802b00160524002801b00a2002403780730a7a0f3436c806b00e2394c00384530a71002600d8015001a0024001800500d6052414e86d918d60144015800b000e02dc0508c5500d90026006801b002a00b401580050a72003c05b8027001200dc03640098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22258 : (runProg 6 (evenMask 217) (s22258,get4 s22258 0) p22258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h87 h88 h92 h93 h96 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u119 := (R u120 (R u116 (R u88 Z2873 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2879 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2884 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2885 88) 116) 120)
  have good : Claims4 f s22258 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5129 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R Z6907 u92 92),Z1042,Z1042⟩,Z2155,Z3234⟩,⟨⟨Z187,(R (R Z5614 u32 32) u96 96),Z187,Z187⟩,⟨Z1315,(R Z7196 u104 104),Z1315,Z1315⟩,(R u109 Z2319 109),Z3570⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6066,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1509 93),(R Z7460 u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u116 (R u113 Z2603 113) 116),Z3860⟩,⟨⟨Z750,(R Z6536 u92 92),Z750,Z750⟩,⟨Z1859,(R (R Z7747 u92 92) u128 128),Z1859,Z1859⟩,Z2991,(R (R Z4584 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5185 u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z6956 u119 119),Z1114,Z1114⟩,(R u43 Z2214 43),Z3328⟩,⟨⟨Z261,(R (R Z5755 u32 32) u96 96),Z261,Z261⟩,⟨Z1341,(R Z7248 u92 92),Z1341,Z1341⟩,(R u45 Z2335 45),Z3654⟩,⟨⟨Z505,Z6174,Z505,Z505⟩,⟨(R u93 Z1552 93),(R Z7524 u92 92),(R u93 Z1552 93),(R u93 Z1552 93)⟩,Z2681,Z3884⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6598 u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),(R (R Z7783 u104 104) u118 118),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u107 Z3041 107),(R (R (R Z4816 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5342 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,Z7002,Z1160,Z1160⟩,(R u107 Z2238 107),Z3456⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5774 u32 32) u96 96) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1381,(R Z7401 u92 92),Z1381,Z1381⟩,(R u16 Z2455 16),Z3710⟩,⟨⟨(R u107 Z556 107),Z6320,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7584 u118 118),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2811 u56 56),(R (R (R Z4151 u32 32) u78 78) u96 96)⟩,⟨⟨Z926,(R Z6710 u128 128),Z926,Z926⟩,⟨(R Z1994 u118 118),(R (R Z7851 u118 118) u128 128),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R u45 Z3117 45),(R Z4909 u78 78)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5511 u32 32) u87 87) u96 96),Z139,Z139⟩,⟨(R u93 Z1281 93),(R Z7081 u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u107 Z2276 107),Z3506⟩,⟨⟨(R Z352 u87 87),Z5978,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1427,(R Z7440 u118 118),Z1427,Z1427⟩,(R u113 Z2518 113),Z3762⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6406,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1780,(R Z7632 u128 128),Z1780,Z1780⟩,Z2961,(R (R Z4476 u32 32) u96 96)⟩,⟨⟨(R Z988 u87 87),(R Z6802 u118 118),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2053,Z3176,(R (R (R Z5016 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z6932,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2178,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z193,(R (R Z5663 u32 32) u96 96),Z193,Z193⟩,⟨Z1319,(R Z7205 u92 92),Z1319,Z1319⟩,(R u109 Z2323 109),Z3578⟩,⟨⟨(R u65 Z440 65),Z6074,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1515 93),(R Z7473 u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u113 Z2617 113),Z3866⟩,⟨⟨(R Z774 u80 80),(R (R Z6556 u92 92) u118 118),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u116 Z1866 116),(R (R Z7753 u92 92) u128 128),(R u116 Z1866 116),(R u116 Z1866 116)⟩,Z2995,Z4616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5237 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1122 88),Z6962,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u43 Z2225 43),Z3372⟩,⟨⟨Z268,(R (R Z5760 u32 32) u96 96),Z268,Z268⟩,⟨Z1351,(R Z7255 u92 92),Z1351,Z1351⟩,(R u45 Z2339 45),Z3672⟩,⟨⟨Z509,(R Z6218 u118 118),Z509,Z509⟩,⟨Z1572,(R (R Z7530 u92 92) u128 128),Z1572,Z1572⟩,(R u113 Z2725 113),Z3984⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6628 u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1956,(R Z7792 u118 118),Z1956,Z1956⟩,Z3047,(R (R Z4860 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5374 u32 32) u96 96),Z88,Z88⟩,⟨Z1166,(R Z7008 u128 128),Z1166,Z1166⟩,(R u43 Z2243 43),Z3463⟩,⟨⟨Z320,(R (R (R Z5780 u32 32) u96 96) u112 112),Z320,Z320⟩,⟨Z1404,(R Z7410 u128 128),Z1404,Z1404⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨Z565,(R Z6336 u118 118),Z565,Z565⟩,⟨Z1742,(R (R Z7596 u92 92) u128 128),Z1742,Z1742⟩,(R u113 Z2921 113),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z933,(R Z6727 u118 118),Z933,Z933⟩,Z2017,(R u109 Z3139 109),(R (R Z4942 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5544 u32 32) u87 87) u96 96),Z162,Z162⟩,⟨(R u93 Z1292 93),(R Z7128 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2300 45),Z3521⟩,⟨⟨Z357,(R Z6016 u118 118),Z357,Z357⟩,⟨(R Z1434 u32 32),(R Z7445 u92 92),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u49 Z2528 49),Z3771⟩,⟨⟨(R u109 Z659 109),Z6422,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),(R (R Z7693 u92 92) u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2973,(R (R Z4560 u32 32) u96 96)⟩,⟨⟨Z997,(R Z6817 u128 128),Z997,Z997⟩,Z2060,Z3182,(R (R Z5059 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,Z6937,Z1100,Z1100⟩,Z2202,(R Z3263 u119 119)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,Z7218,Z1323,Z1323⟩,(R u109 Z2327 109),Z3602⟩,⟨⟨Z475,Z6094,Z475,Z475⟩,⟨Z1519,(R Z7484 u118 118),Z1519,Z1519⟩,(R u120 (R u116 Z2665 116) 120),Z3875⟩,⟨⟨(R u16 Z779 16),(R (R Z6568 u92 92) u128 128),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1885 u104 104),(R (R (R Z7765 u92 92) u118 118) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u43 Z3005 43),(R (R (R Z4758 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5270 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R Z6982 u92 92),Z1127,Z1127⟩,(R u107 Z2229 107),Z3388⟩,⟨⟨Z277,(R (R Z5765 u32 32) u96 96),Z277,Z277⟩,⟨(R Z1355 u92 92),(R Z7264 u128 128),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R (R Z2381 u78 78) u112 112),Z3682⟩,⟨⟨(R u43 Z522 43),Z6296,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1592,(R Z7535 u118 118),Z1592,Z1592⟩,Z2754,(R (R Z4012 u32 32) u96 96)⟩,⟨⟨Z883,(R Z6650 u128 128),Z883,Z883⟩,⟨Z1965,(R (R Z7814 u118 118) u128 128),Z1965,Z1965⟩,Z3075,(R (R Z4865 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5379 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1239 88),(R (R Z7023 u104 104) u118 118),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u43 Z2247 43),Z3491⟩,⟨⟨Z331,(R (R Z5787 u32 32) u96 96),Z331,Z331⟩,⟨(R Z1410 u92 92),Z7415,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2510 113),Z3733⟩,⟨⟨(R u16 Z582 16),Z6350,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1768,(R Z7601 u118 118),Z1768,Z1768⟩,(R u113 Z2937 113),(R (R Z4330 u32 32) u96 96)⟩,⟨⟨Z957,(R Z6760 u118 118),Z957,Z957⟩,Z2022,(R u109 (R u93 Z3147 93) 109),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5549 u32 32) u87 87) u96 96),Z172,Z172⟩,⟨Z1307,(R Z7142 u119 119),Z1307,Z1307⟩,(R u45 Z2311 45),Z3531⟩,⟨⟨Z366,Z6034,Z366,Z366⟩,⟨(R u93 Z1497 93),(R (R Z7450 u92 92) u119 119),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2532 49),Z3817⟩,⟨⟨(R u16 Z682 16),Z6442,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u107 Z1827 107),(R Z7704 u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2983,(R (R Z4568 u32 32) u96 96)⟩,⟨⟨Z1018,(R Z6850 u104 104),Z1018,Z1018⟩,(R Z2072 u56 56),(R (R Z3205 u118 118) u128 128),(R (R Z5083 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5167 u78 78) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,Z6944,Z1104,Z1104⟩,Z2206,Z3276⟩,⟨⟨(R u65 Z232 65),Z5678,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R Z7242 u104 104),Z1327,Z1327⟩,(R u45 Z2331 45),Z3632⟩,⟨⟨Z489,Z6136,Z489,Z489⟩,⟨Z1539,Z7492,Z1539,Z1539⟩,(R u120 (R u116 Z2672 116) 120),Z3880⟩,⟨⟨(R u16 Z788 16),(R Z6586 u118 118),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u109 Z1918 109),(R Z7776 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u107 Z3031 107),(R (R Z4774 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5275 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1135 88),(R (R Z6995 u92 92) u104 104),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u107 Z2234 107),Z3433⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5769 u32 32) u96 96) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1360,(R Z7288 u118 118),Z1360,Z1360⟩,(R u45 (R u43 Z2395 43) 45),Z3691⟩,⟨⟨(R u107 Z547 107),(R Z6312 u92 92),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1617,(R (R Z7554 u104 104) u119 119),Z1617,Z1617⟩,Z2802,(R (R Z4084 u32 32) u96 96)⟩,⟨⟨Z906,(R Z6694 u118 118),Z906,Z906⟩,⟨(R (R Z1990 u104 104) u118 118),(R (R (R Z7839 u104 104) u118 118) u128 128),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,(R u116 Z3080 116),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5444 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),Z7069,(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,(R u43 Z2252 43),Z3498⟩,⟨⟨Z344,Z5954,Z344,Z344⟩,⟨Z1417,(R Z7422 u128 128),Z1417,Z1417⟩,(R u113 Z2514 113),Z3758⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z6386 u118 118),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1774,(R Z7617 u128 128),Z1774,Z1774⟩,Z2952,(R Z4388 u87 87)⟩,⟨⟨(R Z983 u87 87),(R Z6789 u118 118),(R Z983 u87 87),(R Z983 u87 87)⟩,(R (R Z2047 u104 104) u119 119),Z3162,(R (R Z5012 u32 32) u96 96)⟩⟩,⟨⟨⟨Z181,(R (R Z5608 u32 32) u96 96),Z181,Z181⟩,⟨Z1311,Z7191,Z1311,Z1311⟩,(R u109 Z2315 109),Z3543⟩,⟨⟨Z380,Z6050,Z380,Z380⟩,⟨(R u93 Z1503 93),(R Z7455 u104 104),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2556 113),Z3830⟩,⟨⟨Z696,(R Z6518 u118 118),Z696,Z696⟩,⟨Z1838,(R (R Z7735 u92 92) u104 104),Z1838,Z1838⟩,Z2987,(R (R (R Z4572 u32 32) u96 96) u112 112)⟩,⟨⟨(R u88 Z1027 88),(R (R Z6880 u118 118) u128 128),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 (R u107 Z2129 107) 109),(R Z3209 u118 118),(R (R Z5108 u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5130 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1064 u29 29),Z6908,(R Z1064 u29 29),(R Z1064 u29 29)⟩,Z2175,Z3235⟩,⟨⟨Z188,(R (R Z5615 u32 32) u96 96),Z188,Z188⟩,⟨Z1316,(R Z7198 u118 118),Z1316,Z1316⟩,(R u109 Z2320 109),Z3572⟩,⟨⟨(R u1 Z414 1),Z6068,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1510 93),Z7461,(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u116 (R u113 Z2604 113) 116),Z3861⟩,⟨⟨Z764,(R Z6538 u92 92),Z764,Z764⟩,⟨(R Z1861 u52 52),(R (R Z7748 u92 92) u104 104),(R Z1861 u52 52),(R Z1861 u52 52)⟩,Z2992,(R (R Z4586 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5198 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,(R Z6958 u128 128),Z1115,Z1115⟩,(R u43 Z2222 43),Z3337⟩,⟨⟨Z262,(R (R (R Z5756 u32 32) u96 96) u112 112),Z262,Z262⟩,⟨Z1342,(R Z7250 u92 92),Z1342,Z1342⟩,(R u45 Z2336 45),Z3656⟩,⟨⟨(R Z506 u78 78),Z6182,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1554 93),(R (R Z7525 u92 92) u104 104),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u49 Z2682 49),Z3885⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6600 u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1939,(R (R Z7784 u104 104) u119 119),Z1939,Z1939⟩,(R u107 Z3042 107),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R Z7003 u104 104),Z1161,Z1161⟩,(R u107 Z2239 107),Z3458⟩,⟨⟨Z300,(R (R Z5776 u32 32) u96 96),Z300,Z300⟩,⟨Z1382,Z7402,Z1382,Z1382⟩,Z2456,Z3712⟩,⟨⟨(R u107 Z557 107),(R Z6325 u104 104),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7587 u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2812 u56 56),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩,⟨⟨Z930,(R Z6712 u128 128),Z930,Z930⟩,⟨(R (R Z1995 u104 104) u118 118),(R (R Z7852 u119 119) u128 128),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,(R u45 Z3119 45),(R (R (R Z4911 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5522 u32 32) u87 87) u96 96),Z141,Z141⟩,⟨Z1283,Z7086,Z1283,Z1283⟩,(R u107 Z2277 107),Z3512⟩,⟨⟨Z353,Z5988,Z353,Z353⟩,⟨Z1428,Z7442,Z1428,Z1428⟩,(R u113 Z2519 113),Z3763⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z6410 u92 92),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1781,(R Z7688 u92 92),Z1781,Z1781⟩,Z2962,(R (R Z4554 u32 32) u96 96)⟩,⟨⟨Z989,(R Z6805 u128 128),Z989,Z989⟩,Z2054,Z3179,(R (R Z5018 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z6933,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2197,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z5664 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1320,(R Z7214 u128 128),Z1320,Z1320⟩,(R u109 Z2324 109),Z3585⟩,⟨⟨Z455,(R Z6078 u104 104),Z455,Z455⟩,⟨(R u93 Z1516 93),(R (R Z7475 u104 104) u118 118),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u120 (R u116 Z2659 116) 120),Z3868⟩,⟨⟨(R Z775 u80 80),(R (R Z6560 u92 92) u119 119),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u116 Z1873 116),(R (R (R Z7755 u92 92) u104 104) u118 118),(R u116 Z1873 116),(R u116 Z1873 116)⟩,Z2996,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5248 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1123 88),Z6963,(R u88 Z1123 88),(R u88 Z1123 88)⟩,(R u107 Z2226 107),Z3375⟩,⟨⟨Z271,(R (R Z5761 u32 32) u96 96),Z271,Z271⟩,⟨Z1352,(R (R Z7256 u92 92) u128 128),Z1352,Z1352⟩,(R u109 Z2360 109),Z3674⟩,⟨⟨(R Z510 u78 78),Z6226,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1589,Z7531,Z1589,Z1589⟩,(R u113 Z2726 113),(R (R Z4009 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6630 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1959,(R (R Z7793 u118 118) u128 128),Z1959,Z1959⟩,Z3052,(R (R Z4861 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5375 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z7012 u118 118),Z1167,Z1167⟩,(R u43 Z2244 43),Z3465⟩,⟨⟨Z323,(R (R (R Z5781 u32 32) u96 96) u112 112),Z323,Z323⟩,⟨(R Z1407 u92 92),Z7412,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2507 113),Z3718⟩,⟨⟨(R u16 Z576 16),(R Z6340 u119 119),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1754,Z7597,Z1754,Z1754⟩,(R u113 Z2924 113),(R Z4184 u78 78)⟩,⟨⟨Z934,Z6739,Z934,Z934⟩,Z2018,(R u109 (R u93 Z3141 93) 109),Z4946⟩⟩,⟨⟨⟨Z163,(R (R (R Z5545 u32 32) u87 87) u96 96),Z163,Z163⟩,⟨(R u93 Z1293 93),Z7138,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2307 45),Z3524⟩,⟨⟨(R u16 Z358 16),(R Z6020 u119 119),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1493 93),(R Z7446 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2529 49),Z3774⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6426 u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u43 Z1792 43),(R Z7695 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2976,(R (R Z4562 u32 32) u96 96)⟩,⟨⟨Z1003,(R Z6839 u92 92),Z1003,Z1003⟩,Z2062,Z3184,(R (R (R Z5063 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z6938,Z1101,Z1101⟩,Z2203,Z3265⟩,⟨⟨(R u65 Z225 65),(R (R Z5669 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1324,(R Z7226 u128 128),Z1324,Z1324⟩,(R u109 Z2328 109),Z3604⟩,⟨⟨Z478,Z6112,Z478,Z478⟩,⟨Z1536,(R (R Z7485 u118 118) u128 128),Z1536,Z1536⟩,(R u120 (R u116 Z2666 116) 120),Z3876⟩,⟨⟨(R u16 Z781 16),Z6572,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1890,(R (R Z7768 u92 92) u128 128),Z1890,Z1890⟩,(R u43 Z3009 43),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5271 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R Z6988 u118 118),Z1129,Z1129⟩,(R u107 Z2230 107),Z3390⟩,⟨⟨Z286,(R (R Z5766 u32 32) u96 96),Z286,Z286⟩,⟨(R Z1356 u92 92),(R Z7266 u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u45 (R u43 Z2383 43) 45),Z3684⟩,⟨⟨(R u43 Z531 43),Z6298,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1610 93),(R Z7536 u119 119),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R Z2756 u56 56),(R Z4068 u87 87)⟩,⟨⟨Z894,(R (R Z6658 u104 104) u118 118),Z894,Z894⟩,⟨Z1967,(R Z7817 u128 128),Z1967,Z1967⟩,(R Z3076 u52 52),(R (R Z4866 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5380 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z7026 u104 104) u128 128),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R u43 Z2248 43),Z3493⟩,⟨⟨Z333,(R (R Z5788 u32 32) u96 96),Z333,Z333⟩,⟨(R Z1411 u92 92),(R Z7417 u104 104),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2511 113),Z3735⟩,⟨⟨Z589,Z6366,Z589,Z589⟩,⟨Z1770,(R Z7602 u119 119),Z1770,Z1770⟩,Z2942,(R Z4376 u87 87)⟩,⟨⟨Z958,Z6780,Z958,Z958⟩,Z2035,(R u109 (R u93 Z3150 93) 109),(R (R Z4992 u32 32) u96 96)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5550 u32 32) u87 87) u96 96),Z176,Z176⟩,⟨Z1308,(R Z7144 u128 128),Z1308,Z1308⟩,(R u45 Z2312 45),Z3539⟩,⟨⟨(R u16 Z368 16),Z6042,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1498 93),(R Z7451 u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u116 (R u113 Z2550 113) 116),Z3820⟩,⟨⟨(R u16 Z683 16),(R Z6448 u128 128),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u107 Z1828 107),(R (R Z7722 u104 104) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2984,(R (R (R Z4569 u32 32) u96 96) u112 112)⟩,⟨⟨(R u88 Z1021 88),(R Z6852 u118 118),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R Z2073 u56 56),(R (R Z3206 u118 118) u128 128),(R (R (R Z5092 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5170 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z6945 u128 128),Z1105,Z1105⟩,(R u43 Z2210 43),Z3321⟩,⟨⟨(R u65 Z233 65),Z5685,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1332,(R Z7244 u118 118),Z1332,Z1332⟩,(R u45 Z2332 45),Z3635⟩,⟨⟨Z499,(R Z6154 u118 118),Z499,Z499⟩,⟨(R (R Z1540 u29 29) u32 32),(R Z7512 u92 92),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,(R u120 (R u116 Z2673 116) 120),Z3881⟩,⟨⟨(R u16 Z790 16),(R Z6588 u118 118),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u109 Z1924 109),(R Z7778 u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u107 Z3033 107),(R (R Z4789 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5276 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,(R (R Z6997 u92 92) u118 118),Z1138,Z1138⟩,(R u107 Z2235 107),Z3451⟩,⟨⟨Z296,(R (R Z5771 u32 32) u96 96),Z296,Z296⟩,⟨Z1361,(R (R Z7289 u118 118) u128 128),Z1361,Z1361⟩,(R u109 (R u107 Z2419 107) 109),Z3696⟩,⟨⟨(R u107 Z548 107),Z6314,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z7556 u104 104) u128 128),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,Z2805,(R Z4143 u78 78)⟩,⟨⟨Z907,(R Z6696 u118 118),Z907,Z907⟩,⟨(R Z1991 u104 104),(R (R (R Z7841 u104 104) u119 119) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u116 Z3092 116),(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5466 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z7072 u92 92),Z1254,Z1254⟩,(R u107 Z2270 107),Z3500⟩,⟨⟨(R Z349 u87 87),Z5956,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1421,(R Z7434 u92 92),Z1421,Z1421⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨(R Z613 u80 80),(R Z6388 u118 118),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1775,(R (R Z7619 u104 104) u118 118),Z1775,Z1775⟩,Z2958,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R Z984 u87 87),(R Z6792 u128 128),(R Z984 u87 87),(R Z984 u87 87)⟩,(R Z2048 u119 119),Z3169,(R (R Z5013 u32 32) u96 96)⟩⟩,⟨⟨⟨Z182,(R (R Z5610 u32 32) u96 96),Z182,Z182⟩,⟨Z1312,(R Z7192 u92 92),Z1312,Z1312⟩,(R u109 Z2316 109),Z3553⟩,⟨⟨(R u88 Z382 88),Z6058,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1504 93),(R Z7457 u118 118),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨Z724,(R Z6530 u128 128),Z724,Z724⟩,⟨Z1844,(R (R Z7737 u92 92) u118 118),Z1844,Z1844⟩,Z2988,(R (R Z4578 u32 32) u96 96)⟩,⟨⟨(R u116 (R u88 Z1028 88) 116),Z6892,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,(R u109 (R u107 Z2139 107) 109),(R (R Z3210 u118 118) u128 128),(R (R (R Z5110 u78 78) u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z6915,Z1065,Z1065⟩,Z2176,Z3236⟩,⟨⟨Z190,(R (R Z5616 u32 32) u96 96),Z190,Z190⟩,⟨Z1317,Z7200,Z1317,Z1317⟩,(R u109 Z2321 109),Z3574⟩,⟨⟨(R u65 Z434 65),Z6070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1513 93),(R Z7464 u118 118),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u116 (R u113 Z2605 113) 116),Z3862⟩,⟨⟨(R Z772 u80 80),(R Z6540 u92 92),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1862 u52 52),(R (R Z7750 u92 92) u118 118),(R Z1862 u52 52),(R Z1862 u52 52)⟩,Z2993,(R (R Z4588 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5212 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),Z6960,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u43 Z2223 43),Z3357⟩,⟨⟨Z263,(R (R Z5758 u32 32) u96 96),Z263,Z263⟩,⟨Z1343,(R (R Z7251 u92 92) u104 104),Z1343,Z1343⟩,(R u45 Z2337 45),Z3665⟩,⟨⟨(R Z507 u78 78),(R Z6194 u92 92),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1563,(R (R Z7527 u92 92) u118 118),Z1563,Z1563⟩,(R u49 Z2688 49),Z3976⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6616 u118 118),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,(R (R Z7786 u104 104) u128 128),Z1943,Z1943⟩,(R u107 Z3044 107),(R (R Z4839 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5353 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1163,(R Z7005 u118 118),Z1163,Z1163⟩,(R u107 Z2240 107),Z3460⟩,⟨⟨Z310,(R (R Z5777 u32 32) u96 96),Z310,Z310⟩,⟨Z1383,(R Z7405 u104 104),Z1383,Z1383⟩,(R u49 Z2495 49),Z3713⟩,⟨⟨(R u107 Z558 107),(R Z6326 u104 104),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7588 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2893,(R Z4166 u78 78)⟩,⟨⟨Z931,Z6716,Z931,Z931⟩,Z2003,(R u109 Z3134 109),(R Z4918 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5542 u32 32) u87 87) u96 96),Z160,Z160⟩,⟨(R u93 Z1286 93),Z7098,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u107 Z2278 107),Z3517⟩,⟨⟨Z354,Z5994,Z354,Z354⟩,⟨Z1429,(R Z7443 u128 128),Z1429,Z1429⟩,(R u113 Z2521 113),Z3767⟩,⟨⟨(R u45 Z622 45),Z6414,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1782,(R Z7690 u92 92),Z1782,Z1782⟩,Z2963,(R (R Z4556 u32 32) u96 96)⟩,⟨⟨Z991,(R Z6808 u92 92),Z991,Z991⟩,Z2056,Z3180,(R (R Z5019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),Z6935,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2199,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨(R u1 Z200 1),(R (R Z5665 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,Z7216,Z1321,Z1321⟩,(R u109 Z2325 109),Z3598⟩,⟨⟨Z459,(R Z6086 u118 118),Z459,Z459⟩,⟨(R u93 Z1517 93),(R (R Z7478 u104 104) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u120 (R u116 Z2660 116) 120),Z3873⟩,⟨⟨Z776,(R Z6562 u92 92),Z776,Z776⟩,⟨(R u116 Z1877 116),(R (R (R Z7758 u92 92) u104 104) u128 128),(R u116 Z1877 116),(R u116 Z1877 116)⟩,Z2997,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5268 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1124 88),(R Z6967 u118 118),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u107 Z2227 107),Z3376⟩,⟨⟨Z272,(R (R Z5762 u32 32) u96 96),Z272,Z272⟩,⟨Z1353,(R Z7261 u118 118),Z1353,Z1353⟩,(R u109 Z2361 109),Z3675⟩,⟨⟨(R Z511 u78 78),(R Z6230 u128 128),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1590,Z7532,Z1590,Z1590⟩,(R (R Z2731 u118 118) u119 119),(R (R Z4010 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6638 u118 118),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R (R Z7795 u119 119) u128 128),Z1962,Z1962⟩,(R Z3073 u52 52),(R (R Z4862 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5376 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R Z7015 u128 128),Z1168,Z1168⟩,(R u43 Z2245 43),Z3488⟩,⟨⟨Z328,(R (R (R Z5782 u32 32) u96 96) u112 112),Z328,Z328⟩,⟨(R Z1408 u92 92),(R Z7413 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2508 113),Z3719⟩,⟨⟨(R u16 Z577 16),(R Z6346 u128 128),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1755,Z7598,Z1755,Z1755⟩,(R u113 Z2928 113),(R (R Z4214 u32 32) u96 96)⟩,⟨⟨Z936,Z6751,Z936,Z936⟩,Z2020,(R u109 Z3143 109),(R (R Z4956 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),Z164,Z164⟩,⟨(R u93 Z1299 93),(R Z7139 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2309 45),Z3525⟩,⟨⟨Z360,(R Z6026 u128 128),Z360,Z360⟩,⟨(R u93 Z1494 93),(R (R Z7447 u92 92) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2530 49),Z3810⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6434 u118 118),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1815 107),(R (R Z7696 u92 92) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2978,(R (R Z4564 u32 32) u96 96)⟩,⟨⟨(R (R Z1014 u24 24) u52 52),(R (R Z6844 u92 92) u118 118),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z2064,Z3191,(R Z5066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5160 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R Z6940 u104 104),Z1102,Z1102⟩,Z2204,Z3267⟩,⟨⟨(R u65 Z226 65),(R (R Z5670 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1325,(R Z7238 u92 92),Z1325,Z1325⟩,Z2329,Z3613⟩,⟨⟨Z480,Z6116,Z480,Z480⟩,⟨Z1537,(R (R Z7487 u119 119) u128 128),Z1537,Z1537⟩,(R u120 (R u116 Z2667 116) 120),Z3877⟩,⟨⟨(R u16 Z784 16),Z6574,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u45 Z1892 45),(R Z7773 u119 119),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u43 Z3018 43),(R (R Z4763 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1132 88),Z6990,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u107 Z2232 107),Z3399⟩,⟨⟨Z289,(R (R Z5767 u32 32) u96 96),Z289,Z289⟩,⟨Z1358,Z7270,Z1358,Z1358⟩,(R u45 (R u43 Z2393 43) 45),Z3686⟩,⟨⟨(R u107 Z542 107),(R Z6309 u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1611 93),(R Z7538 u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R Z2757 u56 56),Z4076⟩,⟨⟨Z904,(R (R Z6670 u104 104) u128 128),Z904,Z904⟩,⟨Z1976,(R (R Z7822 u104 104) u128 128),Z1976,Z1976⟩,(R Z3077 u52 52),(R (R Z4867 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5381 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z7033 u118 118) u128 128),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,(R u43 Z2249 43),Z3495⟩,⟨⟨Z335,(R Z5845 u112 112),Z335,Z335⟩,⟨Z1415,(R Z7419 u118 118),Z1415,Z1415⟩,(R u113 Z2512 113),Z3739⟩,⟨⟨Z593,Z6368,Z593,Z593⟩,⟨Z1771,(R Z7604 u128 128),Z1771,Z1771⟩,Z2946,(R (R (R Z4382 u32 32) u87 87) u96 96)⟩,⟨⟨Z959,(R Z6783 u92 92),Z959,Z959⟩,(R (R Z2043 u104 104) u119 119),(R u109 (R u93 Z3151 93) 109),Z4993⟩⟩,⟨⟨⟨Z178,(R (R Z5588 u32 32) u96 96),Z178,Z178⟩,⟨Z1309,(R (R Z7162 u104 104) u128 128),Z1309,Z1309⟩,(R u109 Z2313 109),Z3540⟩,⟨⟨(R u16 Z371 16),Z6044,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1500 93),(R (R Z7452 u92 92) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u116 (R u113 Z2551 113) 116),Z3823⟩,⟨⟨(R u16 Z685 16),Z6498,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1833,(R Z7728 u118 118),Z1833,Z1833⟩,Z2985,(R (R (R Z4570 u32 32) u96 96) u112 112)⟩,⟨⟨(R u116 (R u88 Z1022 88) 116),(R Z6853 u119 119),(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,(R Z2074 u56 56),(R Z3207 u128 128),(R (R Z5097 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5173 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R Z6949 u92 92),Z1112,Z1112⟩,(R u43 Z2212 43),Z3322⟩,⟨⟨(R u65 Z239 65),(R (R Z5753 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1333,Z7246,Z1333,Z1333⟩,(R u45 Z2333 45),Z3641⟩,⟨⟨Z500,(R Z6156 u118 118),Z500,Z500⟩,⟨(R (R Z1541 u29 29) u32 32),(R Z7522 u92 92),(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,(R u116 Z2674 116),Z3882⟩,⟨⟨(R u16 Z792 16),Z6594,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u109 Z1925 109),(R Z7779 u119 119),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u107 Z3035 107),Z4791⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5317 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u118 118),(R Z6999 u92 92),(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R u107 Z2236 107),Z3452⟩,⟨⟨(R Z297 u78 78),(R (R Z5772 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1362,(R Z7292 u128 128),Z1362,Z1362⟩,(R u109 (R u107 Z2420 107) 109),Z3707⟩,⟨⟨(R u107 Z551 107),Z6316,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7566 u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2807,(R (R (R Z4149 u32 32) u78 78) u96 96)⟩,⟨⟨Z908,(R (R Z6698 u118 118) u128 128),Z908,Z908⟩,⟨(R (R Z1992 u104 104) u118 118),(R (R Z7842 u104 104) u128 128),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,(R (R Z3101 u92 92) u128 128),(R Z4906 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5468 u32 32) u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1276 u29 29),Z7073,(R Z1276 u29 29),(R Z1276 u29 29)⟩,(R u107 Z2271 107),Z3501⟩,⟨⟨(R Z350 u87 87),Z5972,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1422,Z7435,Z1422,Z1422⟩,(R u113 Z2516 113),Z3760⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z6398 u128 128),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1778,(R (R Z7627 u118 118) u119 119),Z1778,Z1778⟩,Z2959,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R Z985 u87 87),(R Z6796 u92 92),(R Z985 u87 87),(R Z985 u87 87)⟩,Z2050,Z3171,(R (R Z5014 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,(R (R Z5611 u32 32) u96 96),Z184,Z184⟩,⟨Z1313,Z7193,Z1313,Z1313⟩,(R u109 Z2317 109),Z3559⟩,⟨⟨(R u88 Z385 88),(R Z6062 u92 92),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1506 93),(R Z7458 u119 119),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2558 113),Z3858⟩,⟨⟨(R u16 Z729 16),(R Z6532 u128 128),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1850,(R Z7739 u92 92),Z1850,Z1850⟩,Z2989,(R (R Z4580 u32 32) u96 96)⟩,⟨⟨(R u116 Z1031 116),Z6902,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u109 (R u107 Z2140 107) 109),Z3211,(R (R (R Z5117 u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1067 u29 29),(R Z6916 u128 128),(R Z1067 u29 29),(R Z1067 u29 29)⟩,Z2177,Z3237⟩,⟨⟨Z192,Z5630,Z192,Z192⟩,⟨Z1318,(R Z7201 u128 128),Z1318,Z1318⟩,(R u109 Z2322 109),Z3575⟩,⟨⟨(R u65 Z437 65),Z6072,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1514 93),(R Z7467 u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2616 113),Z3863⟩,⟨⟨(R Z773 u80 80),(R (R Z6554 u92 92) u118 118),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1863 u52 52),(R Z7752 u92 92),(R Z1863 u52 52),(R Z1863 u52 52)⟩,Z2994,Z4600⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5225 u32 32) u87 87) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),(R Z6961 u92 92),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u43 Z2224 43),Z3359⟩,⟨⟨Z267,(R (R Z5759 u32 32) u96 96),Z267,Z267⟩,⟨Z1350,(R (R Z7253 u92 92) u118 118),Z1350,Z1350⟩,(R u45 Z2338 45),Z3671⟩,⟨⟨(R Z508 u78 78),Z6198,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z7529 u92 92),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,(R u49 Z2694 49),(R Z3980 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6626 u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,(R (R Z7791 u118 118) u119 119),Z1955,Z1955⟩,(R u107 Z3045 107),(R (R Z4859 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5373 u32 32) u96 96),Z87,Z87⟩,⟨Z1164,(R Z7006 u119 119),Z1164,Z1164⟩,(R u107 Z2241 107),Z3462⟩,⟨⟨Z314,(R (R Z5778 u32 32) u96 96),Z314,Z314⟩,⟨Z1385,(R Z7407 u118 118),Z1385,Z1385⟩,(R u49 Z2505 49),Z3715⟩,⟨⟨Z559,(R Z6334 u118 118),Z559,Z559⟩,⟨Z1731,(R (R Z7593 u92 92) u118 118),Z1731,Z1731⟩,(R u49 Z2902 49),(R Z4168 u78 78)⟩,⟨⟨Z932,Z6722,Z932,Z932⟩,Z2006,(R u109 Z3137 109),(R (R Z4927 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5543 u32 32) u87 87) u96 96),Z161,Z161⟩,⟨(R u93 Z1287 93),(R Z7103 u118 118),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2299 45),Z3519⟩,⟨⟨(R u16 Z355 16),Z5996,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1433,(R Z7444 u92 92),Z1433,Z1433⟩,(R u49 Z2527 49),Z3769⟩,⟨⟨(R u109 Z657 109),Z6418,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,(R (R Z7691 u92 92) u104 104),Z1784,Z1784⟩,Z2965,(R (R Z4558 u32 32) u96 96)⟩,⟨⟨Z992,Z6809,Z992,Z992⟩,Z2058,Z3181,(R (R Z5020 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5154 u32 32) u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z6936 u92 92),Z1095,Z1095⟩,Z2201,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R u1 Z206 1),(R (R Z5666 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,(R Z7217 u92 92),Z1322,Z1322⟩,(R u109 Z2326 109),Z3601⟩,⟨⟨Z471,(R Z6088 u118 118),Z471,Z471⟩,⟨(R u93 Z1518 93),(R (R Z7483 u118 118) u119 119),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u120 (R u116 Z2661 116) 120),Z3874⟩,⟨⟨(R u16 Z778 16),(R (R Z6566 u92 92) u128 128),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u116 Z1879 116),(R (R Z7764 u92 92) u118 118),(R u116 Z1879 116),(R u116 Z1879 116)⟩,Z2998,(R (R Z4741 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5269 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,(R Z6970 u128 128),Z1126,Z1126⟩,(R u107 Z2228 107),Z3378⟩,⟨⟨Z273,(R (R (R Z5763 u32 32) u96 96) u112 112),Z273,Z273⟩,⟨(R Z1354 u92 92),Z7263,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2363 109),Z3680⟩,⟨⟨Z512,(R Z6232 u128 128),Z512,Z512⟩,⟨Z1591,(R Z7533 u104 104),Z1591,Z1591⟩,Z2743,(R (R Z4011 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6646,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,(R Z7796 u128 128),Z1964,Z1964⟩,(R Z3074 u52 52),(R (R (R Z4863 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5377 u32 32) u96 96) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R Z7021 u128 128),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u43 Z2246 43),Z3489⟩,⟨⟨Z330,(R (R Z5786 u32 32) u96 96),Z330,Z330⟩,⟨(R Z1409 u92 92),Z7414,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2509 113),Z3722⟩,⟨⟨Z579,(R Z6348 u128 128),Z579,Z579⟩,⟨Z1756,(R Z7599 u104 104),Z1756,Z1756⟩,(R u113 Z2934 113),(R (R Z4216 u32 32) u96 96)⟩,⟨⟨Z941,Z6755,Z941,Z941⟩,Z2021,(R u109 Z3145 109),(R (R (R Z4969 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5548 u32 32) u87 87) u96 96),Z165,Z165⟩,⟨Z1304,(R Z7141 u118 118),Z1304,Z1304⟩,(R u45 Z2310 45),Z3528⟩,⟨⟨(R u16 Z364 16),(R Z6028 u128 128),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1496 93),(R (R Z7449 u92 92) u118 118),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2531 49),Z3813⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6438 u119 119),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1819 107),Z7703,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2979,(R (R Z4566 u32 32) u96 96)⟩,⟨⟨(R u88 Z1016 88),(R (R Z6847 u92 92) u128 128),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2067,Z3203,(R (R (R Z5078 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5165 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z6942 u118 118),Z1103,Z1103⟩,Z2205,Z3270⟩,⟨⟨(R u65 Z227 65),(R (R Z5671 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1326,Z7239,Z1326,Z1326⟩,(R u45 Z2330 45),Z3620⟩,⟨⟨Z488,Z6118,Z488,Z488⟩,⟨Z1538,(R Z7488 u128 128),Z1538,Z1538⟩,(R u120 (R u116 Z2671 116) 120),Z3878⟩,⟨⟨(R u16 Z786 16),(R Z6578 u104 104),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1913,(R Z7775 u128 128),Z1913,Z1913⟩,(R u107 Z3028 107),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5274 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1133 88),(R Z6994 u92 92),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u107 Z2233 107),Z3417⟩,⟨⟨(R Z294 u78 78),(R (R Z5768 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z7282 u104 104) u128 128),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3688⟩,⟨⟨(R u107 Z545 107),(R Z6310 u92 92),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1614 93),(R Z7545 u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2759,(R (R Z4082 u32 32) u96 96)⟩,⟨⟨Z905,(R (R Z6690 u118 118) u119 119),Z905,Z905⟩,⟨Z1987,(R (R Z7829 u118 118) u128 128),Z1987,Z1987⟩,(R Z3078 u52 52),Z4868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5421 u32 32) u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z7036 u128 128),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,(R u43 Z2250 43),Z3496⟩,⟨⟨Z341,(R Z5867 u112 112),Z341,Z341⟩,⟨Z1416,(R Z7420 u119 119),Z1416,Z1416⟩,(R u113 Z2513 113),Z3756⟩,⟨⟨Z606,Z6372,Z606,Z606⟩,⟨Z1772,(R Z7608 u118 118),Z1772,Z1772⟩,Z2949,(R (R (R Z4384 u32 32) u87 87) u96 96)⟩,⟨⟨Z962,Z6784,Z962,Z962⟩,(R (R Z2046 u104 104) u119 119),Z3158,Z4994⟩⟩,⟨⟨⟨Z180,Z5590,Z180,Z180⟩,⟨Z1310,Z7189,Z1310,Z1310⟩,(R u109 Z2314 109),Z3542⟩,⟨⟨(R Z376 u24 24),Z6046,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u93 Z1501 93),Z7454,(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u116 (R u113 Z2552 113) 116),Z3825⟩,⟨⟨Z688,Z6502,Z688,Z688⟩,⟨Z1837,(R Z7732 u128 128),Z1837,Z1837⟩,Z2986,(R (R (R Z4571 u32 32) u96 96) u112 112)⟩,⟨⟨(R u116 Z1025 116),(R Z6855 u128 128),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3208 u118 118) u128 128),(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5181 u78 78),Z35,Z35⟩,⟨Z1113,Z6950,Z1113,Z1113⟩,(R u43 Z2213 43),Z3324⟩,⟨⟨Z244,(R (R Z5754 u32 32) u96 96),Z244,Z244⟩,⟨Z1339,(R Z7247 u128 128),Z1339,Z1339⟩,(R u45 Z2334 45),Z3653⟩,⟨⟨Z501,(R Z6168 u128 128),Z501,Z501⟩,⟨(R u93 Z1550 93),(R Z7523 u92 92),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u116 Z2678 116),Z3883⟩,⟨⟨(R u16 Z795 16),Z6596,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u109 Z1930 109),(R Z7781 u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u107 Z3037 107),(R (R Z4803 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5330 u32 32) u87 87) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1159,(R (R Z7000 u92 92) u128 128),Z1159,Z1159⟩,(R u107 Z2237 107),Z3454⟩,⟨⟨(R Z298 u78 78),(R (R Z5773 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1365,Z7398,Z1365,Z1365⟩,(R u109 (R u107 Z2421 107) 109),Z3708⟩,⟨⟨(R u107 Z554 107),Z6318,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7578 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2810 u56 56),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩,⟨⟨Z920,(R (R Z6700 u118 118) u128 128),Z920,Z920⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R (R Z7850 u118 118) u119 119) u128 128),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,(R u45 Z3108 45),(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5472 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u29 29),(R Z7078 u118 118),(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u107 Z2272 107),Z3503⟩,⟨⟨(R Z351 u87 87),Z5976,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1423,(R Z7438 u104 104),Z1423,Z1423⟩,(R u113 Z2517 113),Z3761⟩,⟨⟨(R Z615 u92 92),(R Z6400 u128 128),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1779,(R (R Z7629 u118 118) u128 128),Z1779,Z1779⟩,Z2960,(R (R Z4474 u32 32) u96 96)⟩,⟨⟨Z986,Z6797,Z986,Z986⟩,Z2051,Z3173,(R (R Z5015 u32 32) u96 96)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5612 u32 32) u96 96) u112 112),Z185,Z185⟩,⟨Z1314,Z7195,Z1314,Z1314⟩,(R u109 Z2318 109),Z3561⟩,⟨⟨(R u88 Z391 88),(R Z6064 u92 92),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1507 93),Z7459,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u49 Z2588 49),Z3859⟩,⟨⟨(R u16 Z730 16),(R Z6534 u92 92),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R Z1858 u52 52),(R (R Z7740 u92 92) u128 128),(R Z1858 u52 52),(R Z1858 u52 52)⟩,Z2990,(R (R Z4582 u32 32) u96 96)⟩,⟨⟨(R u116 (R u88 Z1034 88) 116),Z6906,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,(R u109 (R u107 Z2141 107) 109),Z3232,(R (R (R Z5128 u32 32) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22258 ok22258)
