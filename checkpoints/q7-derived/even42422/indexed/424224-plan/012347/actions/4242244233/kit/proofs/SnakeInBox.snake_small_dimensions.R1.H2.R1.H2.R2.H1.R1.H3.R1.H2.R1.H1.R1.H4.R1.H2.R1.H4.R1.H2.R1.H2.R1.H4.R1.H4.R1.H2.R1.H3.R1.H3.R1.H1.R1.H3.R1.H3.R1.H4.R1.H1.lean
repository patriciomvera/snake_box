import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32155 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33337176092) (lf 3589) (lf 3589)) (node (lf 91699) (lf 7471477617092638) (lf 91699) (lf 91699)) (node (lf 29718055573) (lf 14525087119402) (lf 29718055573) (lf 29718055573)) (node (lf 65400551) (lf 7329639273875476) (lf 65400551) (lf 65400551))) (node (node (lf 13764332424324) (lf 17345813477460) (lf 13764332424324) (lf 13764332424324)) (node (lf 7664855593) (lf 28479367208) (lf 7664855593) (lf 7664855593)) (node (lf 108187) (lf 17622171189328) (lf 108187) (lf 108187)) (node (lf 9024618093459644) (lf 8597240898675748) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 12389946041476) (lf 8738251655375896) (lf 12389946041476) (lf 12389946041476)) (node (lf 102083) (lf 17481623715912) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 16236078460936) (lf 64346853) (lf 64346853)) (node (lf 198949) (lf 8597241703982122) (lf 198949) (lf 198949))) (node (node (lf 22051) (lf 14592710305820) (lf 22051) (lf 22051)) (node (lf 14649952781) (lf 15972885909516) (lf 14649952781) (lf 14649952781)) (node (lf 6597710727469374510) (lf 12250872046604) (lf 6597710727469374510) (lf 6597710727469374510)) (node (lf 209257) (lf 16386402865208) (lf 209257) (lf 209257)))) (node (node (node (lf 83603) (lf 14594742986782) (lf 83603) (lf 83603)) (node (lf 7664330261) (lf 8739489411272734) (lf 7664330261) (lf 7664330261)) (node (lf 111303) (lf 28366630962) (lf 111303) (lf 111303)) (node (lf 6777679273082794040) (lf 8315763772384276) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 20191755) (lf 14039194286104) (lf 20191755) (lf 20191755)) (node (lf 50166427) (lf 27674057774) (lf 50166427) (lf 50166427)) (node (lf 58043085) (lf 5779876012365832) (lf 58043085) (lf 58043085)) (node (lf 33881725) (lf 9020140561659940) (lf 33881725) (lf 33881725))) (node (node (lf 41758343) (lf 8739900922829848) (lf 41758343) (lf 41758343)) (node (lf 7473132551373956) (lf 17350626701408) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60657319) (lf 8317823746088968) (lf 60657319) (lf 60657319)) (node (lf 205107) (lf 9020278805920810) (lf 205107) (lf 205107))) (node (node (lf 5299825684777029154) (lf 17069305270300) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 7754883078391948) (lf 16246153730062) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 33870417) (lf 8597924872222732) (lf 33870417) (lf 33870417)) (node (lf 214393) (lf 8388199470112828) (lf 214393) (lf 214393)))) (node (node (node (lf 51712645) (lf 26220194862) (lf 51712645) (lf 51712645)) (node (lf 15719492117) (lf 8951420279105566) (lf 15719492117) (lf 15719492117)) (node (lf 31765077) (lf 31733897272) (lf 31765077) (lf 31765077)) (node (lf 129787) (lf 8317825356701716) (lf 129787) (lf 129787))) (node (node (lf 14177456166022) (lf 8736602387921944) (lf 14177456166022) (lf 14177456166022)) (node (lf 17205148865690) (lf 8739492364062772) (lf 17205148865690) (lf 17205148865690)) (node (lf 6381115388755739682) (lf 7328538151626760) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203659) (lf 9023576535522340) (lf 203659) (lf 203659))) (node (node (lf 29031214216) (lf 12528165338140) (lf 29031214216) (lf 29031214216)) (node (lf 10890807817) (lf 29966233608) (lf 10890807817) (lf 10890807817)) (node (lf 120427) (lf 6273007517968396) (lf 120427) (lf 120427)) (node (lf 204101) (lf 8175717504284722) (lf 204101) (lf 204101))) (node (node (lf 7661177353) (lf 17483234322460) (lf 7661177353) (lf 7661177353)) (node (lf 8389164252630158) (lf 15348377084964) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16271059509) (lf 9023985631160332) (lf 16271059509) (lf 16271059509)) (node (lf 215423) (lf 9023580025183294) (lf 215423) (lf 215423)))) (node (node (node (lf 52252295) (lf 14045667956808) (lf 52252295) (lf 52252295)) (node (lf 93751) (lf 24184383528) (lf 93751) (lf 93751)) (node (lf 63069) (lf 17617452574268) (lf 63069) (lf 63069)) (node (lf 34560407285) (lf 8314941286140964) (lf 34560407285) (lf 34560407285))) (node (node (lf 7400970914441363) (lf 14176633773080) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17062190623) (lf 8880504999811126) (lf 17062190623) (lf 17062190623)) (node (lf 8530729332999330) (lf 8314937528044552) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203021) (lf 8386822127777830) (lf 203021) (lf 203021))) (node (node (lf 81439) (lf 25186332) (lf 81439) (lf 81439)) (node (lf 8177095005538440) (lf 14519710525452) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64109) (lf 8385169370662924) (lf 64109) (lf 64109)) (node (lf 214359) (lf 16380497262648) (lf 214359) (lf 214359))) (node (node (lf 28604965) (lf 17338547064862) (lf 28604965) (lf 28604965)) (node (lf 54893257) (lf 17622159654948) (lf 54893257) (lf 54893257)) (node (lf 33484548789) (lf 12938336301070) (lf 33484548789) (lf 33484548789)) (node (lf 17480959458328) (lf 9023585662327912) (lf 17480959458328) (lf 17480959458328))))) (node (node (node (node (lf 69253) (lf 21918928926) (lf 69253) (lf 69253)) (node (lf 10774259140945442) (lf 8949221255833630) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 7755433910044820) (lf 14526160865322) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66973415) (lf 9018489146722324) (lf 66973415) (lf 66973415))) (node (node (lf 11279883) (lf 33874049120) (lf 11279883) (lf 11279883)) (node (lf 16255315497) (lf 34124382248) (lf 16255315497) (lf 16255315497)) (node (lf 8811378329097370) (lf 16798746208360) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6886012574026480702) (lf 14315683868708) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 14592727393412) (lf 7261744967225368) (lf 14592727393412) (lf 14592727393412)) (node (lf 5840188786643076100) (lf 17344721109068) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342693) (lf 7331286930716680) (lf 64342693) (lf 64342693)) (node (lf 208165) (lf 15965762908202) (lf 208165) (lf 208165))) (node (node (lf 87715) (lf 17478939338780) (lf 87715) (lf 87715)) (node (lf 31863445189) (lf 16385202773004) (lf 31863445189) (lf 31863445189)) (node (lf 34154075342) (lf 13075507343372) (lf 34154075342) (lf 34154075342)) (node (lf 213361) (lf 17623895038008) (lf 213361) (lf 213361)))) (node (node (node (lf 3412485) (lf 17339227109406) (lf 3412485) (lf 3412485)) (node (lf 15719492147) (lf 14040004859934) (lf 15719492147) (lf 15719492147)) (node (lf 126675) (lf 15971285258290) (lf 126675) (lf 126675)) (node (lf 9024343486091480) (lf 13076581085204) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 53811845) (lf 17062862796824) (lf 53811845) (lf 53811845)) (node (lf 49632923) (lf 17345794844718) (lf 49632923) (lf 49632923)) (node (lf 49759) (lf 6624300948789256) (lf 49759) (lf 49759)) (node (lf 33881697) (lf 8598065532402724) (lf 33881697) (lf 33881697))) (node (node (lf 3361483273) (lf 8740313239693336) (lf 3361483273) (lf 3361483273)) (node (lf 101959) (lf 14518635730952) (lf 101959) (lf 101959)) (node (lf 31773257) (lf 8319473013542920) (lf 31773257) (lf 31773257)) (node (lf 214327) (lf 8319477576945706) (lf 214327) (lf 214327))) (node (node (lf 31052353159) (lf 14595931543580) (lf 31052353159) (lf 31052353159)) (node (lf 8318658068973708) (lf 15346493835284) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 25305976197200) (lf 8386956077071372) (lf 25305976197200) (lf 25305976197200)) (node (lf 199555) (lf 8600954971672636) (lf 199555) (lf 199555)))) (node (node (node (lf 43330181) (lf 34142485550) (lf 43330181) (lf 43330181)) (node (lf 32932981427) (lf 8883525435584542) (lf 32932981427) (lf 32932981427)) (node (lf 25473561) (lf 15349993995324) (lf 25473561) (lf 25473561)) (node (lf 128755) (lf 8390118246766612) (lf 128755) (lf 128755))) (node (node (lf 54861449) (lf 12389920559128) (lf 54861449) (lf 54861449)) (node (lf 32799285) (lf 14592713467956) (lf 32799285) (lf 32799285)) (node (lf 117443) (lf 5992631513925640) (lf 117443) (lf 117443)) (node (lf 209815) (lf 8174478943081510) (lf 209815) (lf 209815))) (node (node (lf 41760395) (lf 14589757504540) (lf 41760395) (lf 41760395)) (node (lf 5912387943877872708) (lf 14526151952392) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65919723) (lf 8384069859026956) (lf 65919723) (lf 65919723)) (node (lf 211277) (lf 9020142440708146) (lf 211277) (lf 211277))) (node (node (lf 87595) (lf 17350626701340) (lf 87595) (lf 87595)) (node (lf 13040393805) (lf 15349719267364) (lf 13040393805) (lf 13040393805)) (node (lf 6705586425683814452) (lf 11289067800590) (lf 6705586425683814452) (lf 6705586425683814452)) (node (lf 26212317208) (lf 9023443391535172) (lf 26212317208) (lf 26212317208)))) (node (node (node (lf 9291426234108932) (lf 26894712904) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 7664848407) (lf 17066889341992) (lf 7664848407) (lf 7664848407)) (node (lf 6237280849675981850) (lf 16385215880254) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34560404205) (lf 11704337454116) (lf 34560404205) (lf 34560404205))) (node (node (lf 11422413333) (lf 17337741761560) (lf 11422413333) (lf 11422413333)) (node (lf 50163359) (lf 17341768319030) (lf 50163359) (lf 50163359)) (node (lf 27576901) (lf 6626362533106696) (lf 27576901) (lf 27576901)) (node (lf 198933) (lf 8316590822030374) (lf 198933) (lf 198933))) (node (node (lf 15277104901262) (lf 24172846108) (lf 15277104901262) (lf 15277104901262)) (node (lf 104011) (lf 14522126453772) (lf 104011) (lf 104011)) (node (lf 34019330765) (lf 8174200575511564) (lf 34019330765) (lf 34019330765)) (node (lf 211297) (lf 16243326221368) (lf 211297) (lf 211297))) (node (node (lf 8468059687) (lf 13765120646174) (lf 8468059687) (lf 8468059687)) (node (lf 108227) (lf 14525086070822) (lf 108227) (lf 108227)) (node (lf 32943483573) (lf 8175712672446478) (lf 32943483573) (lf 32943483573)) (node (lf 51138588) (lf 9023998784497774) (lf 51138588) (lf 51138588))))) (node (node (node (node (lf 99973) (lf 12391424747550) (lf 99973) (lf 99973)) (node (lf 47539859) (lf 7471615056047134) (lf 47539859) (lf 47539859)) (node (lf 48729) (lf 15972893773866) (lf 48729) (lf 48729)) (node (lf 127609) (lf 6274520420209684) (lf 127609) (lf 127609))) (node (node (lf 53287563) (lf 17488084270200) (lf 53287563) (lf 53287563)) (node (lf 16255314457) (lf 14180391872558) (lf 16255314457) (lf 16255314457)) (node (lf 32817757) (lf 16799283079276) (lf 32817757) (lf 32817757)) (node (lf 34290392767) (lf 16789594468388) (lf 34290392767) (lf 34290392767))) (node (node (lf 14430743) (lf 7262019845134360) (lf 14430743) (lf 14430743)) (node (lf 30789702341) (lf 17482429022286) (lf 30789702341) (lf 30789702341)) (node (lf 62771943) (lf 9020136803563528) (lf 62771943) (lf 62771943)) (node (lf 204071) (lf 6697972791801898) (lf 204071) (lf 204071))) (node (node (lf 5263726380768838660) (lf 24452819996) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 31864494789) (lf 15346492262414) (lf 31864494789) (lf 31864494789)) (node (lf 33873517) (lf 16786373242892) (lf 33873517) (lf 33873517)) (node (lf 199029) (lf 8316593774820412) (lf 199029) (lf 199029)))) (node (node (node (lf 9705989) (lf 17475986556446) (lf 9705989) (lf 9705989)) (node (lf 8202250789) (lf 7473264323501086) (lf 8202250789) (lf 8202250789)) (node (lf 114327) (lf 17622163324978) (lf 114327) (lf 114327)) (node (lf 17625670865112) (lf 6697969839011860) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 9502945590383622) (lf 10878090492952) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 50157211) (lf 17350626701358) (lf 50157211) (lf 50157211)) (node (lf 114383) (lf 9016838268655624) (lf 114383) (lf 114383)) (node (lf 33878625) (lf 8317827504185380) (lf 33878625) (lf 33878625))) (node (node (lf 14955017) (lf 17337741787160) (lf 14955017) (lf 14955017)) (node (lf 52792967) (lf 14521856968712) (lf 52792967) (lf 52792967)) (node (lf 6489412817325690920) (lf 9023572777425928) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 207161) (lf 9023577340828714) (lf 207161) (lf 207161))) (node (node (lf 15829951136902) (lf 14596199980060) (lf 15829951136902) (lf 15829951136902)) (node (lf 6020121941324106766) (lf 14525081352212) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64875251) (lf 9021511729979404) (lf 64875251) (lf 64875251)) (node (lf 213919) (lf 9023442317793340) (lf 213919) (lf 213919)))) (node (node (node (lf 69127) (lf 26219692084) (lf 69127) (lf 69127)) (node (lf 25414683285) (lf 27400363048) (lf 25414683285) (lf 25414683285)) (node (lf 56994505) (lf 15972898492476) (lf 56994505) (lf 56994505)) (node (lf 17346914877) (lf 9023986704902164) (lf 17346914877) (lf 17346914877))) (node (node (lf 107145) (lf 14588952203288) (lf 107145) (lf 107145)) (node (lf 96949) (lf 17478939361332) (lf 96949) (lf 96949)) (node (lf 118467) (lf 7329637663262728) (lf 118467) (lf 118467)) (node (lf 198921) (lf 16240104992806) (lf 198921) (lf 198921))) (node (node (lf 7616013) (lf 17475986537500) (lf 7616013) (lf 7616013)) (node (lf 31325523593) (lf 15971274248200) (lf 31325523593) (lf 31325523593)) (node (lf 62772939) (lf 5992632050796556) (lf 62772939) (lf 62772939)) (node (lf 216399) (lf 8601228507404338) (lf 216399) (lf 216399))) (node (node (lf 31451858058) (lf 12390725865502) (lf 31451858058) (lf 31451858058)) (node (lf 25469519) (lf 15971281588260) (lf 25469519) (lf 25469519)) (node (lf 33484564181) (lf 9018488341415950) (lf 33484564181) (lf 33484564181)) (node (lf 13770107686936) (lf 8389851421921360) (lf 13770107686936) (lf 13770107686936)))) (node (node (node (lf 9293627408781830) (lf 27431583820) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 5588619561984085014) (lf 26868748328) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128733) (lf 15971289976900) (lf 128733) (lf 128733)) (node (lf 34021432029) (lf 8174478674646052) (lf 34021432029) (lf 34021432029))) (node (node (lf 4974933053049678340) (lf 12389932099608) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 66944695) (lf 14045642004552) (lf 66944695) (lf 66944695)) (node (lf 28625445) (lf 8174474916549640) (lf 28625445) (lf 28625445)) (node (lf 220441) (lf 8317827772620838) (lf 220441) (lf 220441))) (node (node (lf 7824008685366414) (lf 28476202012) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 53843595) (lf 28356669452) (lf 53843595) (lf 53843595)) (node (lf 33885115596) (lf 11701116228620) (lf 33885115596) (lf 33885115596)) (node (lf 218465) (lf 15969252575288) (lf 218465) (lf 218465))) (node (node (lf 14914706987) (lf 21231590430) (lf 14914706987) (lf 14914706987)) (node (lf 15725791765) (lf 15972892725286) (lf 15725791765) (lf 15725791765)) (node (lf 8742593090398388) (lf 8600948797657102) (lf 8742593090398388) (lf 8742593090398388)) (lf 26220194844)))) (node (node (node (node (lf 99975) (lf 13770109259806) (lf 99975) (lf 99975)) (node (lf 8527149196461202) (lf 8949358694788126) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 60999) (lf 16385210637354) (lf 60999) (lf 60999)) (node (lf 17345860153) (lf 8596688995374100) (lf 17345860153) (lf 17345860153))) (node (node (lf 44906123) (lf 20413167640) (lf 44906123) (lf 44906123)) (node (lf 10985778093516824) (lf 17341499861038) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 24422941) (lf 17624188387438) (lf 24422941) (lf 24422941)) (node (lf 9024755801373886) (lf 8175715625236516) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 40185479) (lf 8880500973279256) (lf 40185479) (lf 40185479)) (node (lf 30791801541) (lf 17483234328660) (lf 30791801541) (lf 30791801541)) (node (lf 64872167) (lf 7331836686534664) (lf 64872167) (lf 64872167)) (node (lf 216365) (lf 8386822664648746) (lf 216365) (lf 216365))) (node (node (lf 15692243223684) (lf 14045636759580) (lf 15692243223684) (lf 15692243223684)) (node (lf 31867640517) (lf 14525079779342) (lf 31867640517) (lf 31867640517)) (node (lf 33873489) (lf 7331287467587596) (lf 33873489) (lf 33873489)) (node (lf 207221) (lf 8317006091683900) (lf 207221) (lf 207221)))) (node (node (node (lf 18106885) (lf 42778664) (lf 18106885) (lf 18106885)) (node (lf 15718443557) (lf 8951007962242078) (lf 15718443557) (lf 15718443557)) (node (lf 8670640303869078) (lf 28374507576) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32831083) (lf 8597925945964564) (lf 32831083) (lf 32831083))) (node (node (lf 54337163) (lf 7188490004479000) (lf 54337163) (lf 54337163)) (node (lf 13081980261530) (lf 12531129150516) (lf 13081980261530) (lf 13081980261530)) (node (lf 33866321) (lf 6694807132445704) (lf 33866321) (lf 33866321)) (node (lf 67500793) (lf 9023164218658852) (lf 67500793) (lf 67500793))) (node (node (lf 20574709896) (lf 8954168252889112) (lf 20574709896) (lf 20574709896)) (node (lf 14112034373) (lf 14522662278152) (lf 14112034373) (lf 14112034373)) (node (lf 31333140680) (lf 8172551308057612) (lf 31333140680) (lf 31333140680)) (node (lf 222127) (lf 16241715605554) (lf 222127) (lf 222127))) (node (node (lf 14103629349) (lf 17482429013020) (lf 14103629349) (lf 14103629349)) (node (lf 32132404879) (lf 15346766466084) (lf 32132404879) (lf 32132404879)) (node (lf 8813030826419378) (lf 8390117173024780) (lf 8813030826419378) (lf 8813030826419378)) (node (lf 221565) (lf 8319480261300286) (lf 221565) (lf 221565)))) (node (node (node (lf 37556871) (lf 14044993460278) (lf 37556871) (lf 37556871)) (node (lf 12943601780884) (lf 33855396904) (lf 12943601780884) (lf 12943601780884)) (node (lf 56988313) (lf 16383604743228) (lf 56988313) (lf 56988313)) (node (lf 6849983639570143292) (lf 6696460157996068) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 40708755) (lf 17475181236248) (lf 40708755) (lf 40708755)) (node (lf 97855) (lf 7191380249055286) (lf 97855) (lf 97855)) (node (lf 120483) (lf 9018487536109576) (lf 120483) (lf 120483)) (node (lf 206089) (lf 6909078489036838) (lf 206089) (lf 206089))) (node (node (lf 24394253) (lf 26862440476) (lf 24394253) (lf 24394253)) (node (lf 31325522569) (lf 16383591111688) (lf 31325522569) (lf 31325522569)) (node (lf 8812479994762410) (lf 6696319497816076) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 214357) (lf 13494268229688) (lf 214357) (lf 214357))) (node (node (lf 16012813) (lf 14177439076382) (lf 16012813) (lf 16012813)) (node (lf 25469513) (lf 16385209064484) (lf 25469513) (lf 25469513)) (node (lf 34022484693) (lf 11701384664078) (lf 34022484693) (lf 34022484693)) (node (lf 14594741413912) (lf 9023582441102416) (lf 14594741413912) (lf 14594741413912)))) (node (node (node (lf 27017941639) (lf 27700019278) (lf 27017941639) (lf 27017941639)) (node (lf 16930540709030) (lf 17344721098792) (lf 16930540709030) (lf 16930540709030)) (node (lf 128735) (lf 15971293122640) (lf 128735) (lf 128735)) (node (lf 9024618900871356) (lf 12254093272100) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 24333593221) (lf 7190139271932952) (lf 24333593221) (lf 24333593221)) (node (lf 131773) (lf 14595397822536) (lf 131773) (lf 131773)) (node (lf 62247653) (lf 7330599735944200) (lf 62247653) (lf 62247653)) (node (lf 213279) (lf 9023439365003302) (lf 213279) (lf 213279))) (node (node (lf 25442841) (lf 34124356636) (lf 25442841) (lf 25442841)) (node (lf 105037) (lf 14526153000972) (lf 105037) (lf 105037)) (node (lf 33349199) (lf 8174475453420556) (lf 33349199) (lf 33349199)) (node (lf 207203) (lf 16245742149688) (lf 207203) (lf 207203))) (node (node (lf 14914706959) (lf 6415946446563358) (lf 14914706959) (lf 14914706959)) (node (lf 6128983214008076308) (lf 17622160179238) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 31780407) (lf 6274108103346196) (lf 31780407) (lf 31780407)) (lf 28496930844))))) (node (node (node (node (node (lf 5639) (lf 33865660444) (lf 5639) (lf 5639)) (node (lf 7395894803) (lf 12390737405982) (lf 7395894803) (lf 7395894803)) (node (lf 32941386389) (lf 15349720840234) (lf 32941386389) (lf 32941386389)) (node (lf 65400503) (lf 8314801699702804) (lf 65400503) (lf 65400503))) (node (node (lf 71179) (lf 33328787552) (lf 71179) (lf 71179)) (node (lf 7664855577) (lf 17070915889192) (lf 7664855577) (lf 7664855577)) (node (lf 128715) (lf 16248990390376) (lf 128715) (lf 128715)) (node (lf 130687) (lf 9019453366887460) (lf 130687) (lf 130687))) (node (node (lf 14588969297028) (lf 8878989144779800) (lf 14588969297028) (lf 14588969297028)) (node (lf 104131) (lf 14183617829964) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 16785836371976) (lf 62245573) (lf 62245573)) (node (lf 199973) (lf 12942094397482) (lf 199973) (lf 199973))) (node (node (lf 26147) (lf 24184383516) (lf 26147) (lf 26147)) (node (lf 5984586550283113484) (lf 16246153205772) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17486886587598) (lf 6626912825795596) (lf 17486886587598) (lf 17486886587598)) (node (lf 197999) (lf 16798721298488) (lf 197999) (lf 197999)))) (node (node (node (lf 99987) (lf 26213924894) (lf 99987) (lf 99987)) (node (lf 15718443571) (lf 8880226900676638) (lf 15718443571) (lf 15718443571)) (node (lf 126681) (lf 29977243698) (lf 126681) (lf 126681)) (node (lf 6777925770114281528) (lf 8597238751192084) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 20199949) (lf 14176633763864) (lf 20199949) (lf 20199949)) (node (lf 49637035) (lf 17344989535278) (lf 49637035) (lf 49637035)) (node (lf 66435797) (lf 5850244757067784) (lf 66435797) (lf 66435797)) (node (lf 17347443297) (lf 8175853064191012) (lf 17347443297) (lf 17347443297))) (node (node (lf 48053911) (lf 8880638412233752) (lf 48053911) (lf 48053911)) (node (lf 8036082504795268) (lf 17488066179168) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8671741968485542) (lf 8388192490790920) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 208179) (lf 9020691122784298) (lf 208179) (lf 208179))) (node (node (lf 5299825134215644166) (lf 17344184225820) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8317833031813260) (lf 16385203297294) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 12956659814027344) (lf 9020137340434444) (lf 12956659814027344) (lf 12956659814027344)) (node (lf 215971) (lf 9021518172430396) (lf 215971) (lf 215971)))) (node (node (node (lf 39131781) (lf 27431573550) (lf 39131781) (lf 39131781)) (node (lf 15717386773) (lf 17063668138014) (lf 15717386773) (lf 15717386773)) (node (lf 23374361) (lf 32804497464) (lf 23374361) (lf 23374361)) (node (lf 66975475) (lf 8388194101403668) (lf 66975475) (lf 66975475))) (node (node (lf 37558921) (lf 8877339877325848) (lf 37558921) (lf 37558921)) (node (lf 17205417301146) (lf 14042957649972) (lf 17205417301146) (lf 17205417301146)) (node (lf 118501) (lf 8313700577454088) (lf 118501) (lf 118501)) (node (lf 205711) (lf 9023988852385828) (lf 205711) (lf 205711))) (node (node (lf 29031213192) (lf 13765120637980) (lf 29031213192) (lf 29031213192)) (node (lf 14116229701) (lf 14525078206472) (lf 14116229701) (lf 14116229701)) (node (lf 28628523) (lf 10189287729164) (lf 28628523) (lf 28628523)) (node (lf 209221) (lf 8316454993688626) (lf 209221) (lf 209221))) (node (node (lf 14107824677) (lf 33317503004) (lf 14107824677) (lf 14107824677)) (node (lf 8389164117101710) (lf 28362960932) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16807938645) (lf 8595176361568270) (lf 16807938645) (lf 16807938645)) (node (lf 217471) (lf 9023992342046782) (lf 217471) (lf 217471)))) (node (node (node (lf 6977933276680327) (lf 14183106911304) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8470687283) (lf 17066620905512) (lf 8470687283) (lf 8470687283)) (node (lf 47643) (lf 17620555333692) (lf 47643) (lf 47643)) (node (lf 34560407277) (lf 8385310030842916) (lf 34560407277) (lf 34560407277))) (node (node (lf 76309) (lf 14588952206360) (lf 76309) (lf 76309)) (node (lf 97975) (lf 8950873744513078) (lf 97975) (lf 97975)) (node (lf 117349) (lf 8385306272746504) (lf 117349) (lf 117349)) (node (lf 197903) (lf 8597928361883686) (lf 197903) (lf 197903))) (node (node (lf 16530959) (lf 33317474332) (lf 16530959) (lf 16530959)) (node (lf 8177644761352328) (lf 15344344246284) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 55885) (lf 9018488072980492) (lf 55885) (lf 55885)) (node (lf 218455) (lf 16792815695928) (lf 218455) (lf 218455))) (node (node (lf 28592653) (lf 17475986542622) (lf 28592653) (lf 28592653)) (node (lf 28105611464) (lf 14522670142502) (lf 28105611464) (lf 28105611464)) (node (lf 34021427925) (lf 15962004811790) (lf 34021427925) (lf 34021427925)) (node (lf 21918923804) (lf 9023997979191400) (lf 21918923804) (lf 21918923804))))) (node (node (node (node (lf 71301) (lf 26213896222) (lf 71301) (lf 71301)) (node (lf 5516420680164066322) (lf 7049402587835422) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8600134121530516) (lf 14527771484202) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973367) (lf 11427312061460) (lf 66973367) (lf 66973367))) (node (node (lf 37558923) (lf 34134096992) (lf 37558923) (lf 37558923)) (node (lf 16255315481) (lf 17350626701352) (lf 16255315481) (lf 16255315481)) (node (lf 113245) (lf 17623383081064) (lf 113245) (lf 113245)) (node (lf 6886012573489609790) (lf 15964957601828) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 14592728181380) (lf 13764321644568) (lf 14592728181380) (lf 14592728181380)) (node (lf 5840189336398889988) (lf 17482160586828) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60132005) (lf 8175711867140104) (lf 60132005) (lf 60132005)) (node (lf 197927) (lf 16240641863722) (lf 197927) (lf 197927))) (node (node (lf 91811) (lf 13768341875740) (lf 91811) (lf 91811)) (node (lf 27567950477) (lf 16795909023756) (lf 27567950477) (lf 27567950477)) (node (lf 34154073294) (lf 13487825776652) (lf 34154073294) (lf 34154073294)) (node (lf 216433) (lf 17624163474488) (lf 216433) (lf 216433)))) (node (node (node (lf 9703941) (lf 17343522076702) (lf 9703941) (lf 9703941)) (node (lf 7126927893) (lf 8739764289181726) (lf 7126927893) (lf 7126927893)) (node (lf 108183) (lf 16246163167282) (lf 108183) (lf 108183)) (node (lf 17625670871272) (lf 16237689073684) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 27417449604) (lf 17337741752344) (lf 27417449604) (lf 27417449604)) (node (lf 65895083) (lf 33317503022) (lf 65895083) (lf 65895083)) (node (lf 48719) (lf 7327988395808776) (lf 48719) (lf 48719)) (node (lf 33880697) (lf 9020278000614436) (lf 33880697) (lf 33880697))) (node (node (lf 6564361) (lf 8881050729097240) (lf 6564361) (lf 6564361)) (node (lf 20746823) (lf 15343269451784) (lf 20746823) (lf 20746823)) (node (lf 31773225) (lf 8389841758244872) (lf 31773225) (lf 31773225)) (node (lf 220471) (lf 9023165023965226) (lf 220471) (lf 220471))) (node (node (lf 24471487622) (lf 27405621276) (lf 24471487622) (lf 24471487622)) (node (lf 106063) (lf 14522128550932) (lf 106063) (lf 106063)) (node (lf 25305975672912) (lf 9020687096252428) (lf 25305975672912) (lf 25305975672912)) (node (lf 201607) (lf 9023167439884348) (lf 201607) (lf 201607)))) (node (node (node (lf 51718789) (lf 12531146714164) (lf 51718789) (lf 51718789)) (node (lf 24340417173) (lf 8953894180286494) (lf 24340417173) (lf 24340417173)) (node (lf 31765065) (lf 14526165583932) (lf 31765065) (lf 31765065)) (node (lf 128747) (lf 8601224480872468) (lf 128747) (lf 128747))) (node (node (lf 107151) (lf 13764315336728) (lf 107151) (lf 107151)) (node (lf 16793233949) (lf 8951423231895604) (lf 16793233949) (lf 16793233949)) (node (lf 117411) (lf 11288262494216) (lf 117411) (lf 117411)) (node (lf 215971) (lf 12941557526566) (lf 215971) (lf 215971))) (node (node (lf 81563) (lf 21231582236) (lf 81563) (lf 81563)) (node (lf 5912387943877872648) (lf 14311926571016) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248651) (lf 8595176093132812) (lf 62248651) (lf 62248651)) (node (lf 212301) (lf 9020279879662642) (lf 212301) (lf 212301))) (node (node (lf 12342795) (lf 17488066179100) (lf 12342795) (lf 12342795)) (node (lf 21274189) (lf 15349987703844) (lf 21274189) (lf 21274189)) (node (lf 6705727163172169780) (lf 6625951021549582) (lf 6705727163172169780) (lf 6705727163172169780)) (node (lf 13421544225816) (lf 9023580830489668) (lf 13421544225816) (lf 13421544225816)))) (node (node (node (lf 9293625257364484) (lf 17344202864712) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 15986880039) (lf 17479207775272) (lf 15986880039) (lf 15986880039)) (node (lf 114397) (lf 17620555857982) (lf 114397) (lf 114397)) (node (lf 34560404189) (lf 6626366291203108) (lf 34560404189) (lf 34560404189))) (node (node (lf 11422415381) (lf 17475181239320) (lf 11422415381) (lf 11422415381)) (node (lf 66944695) (lf 17479207796790) (lf 66944695) (lf 66944695)) (node (lf 27576869) (lf 6696731277808648) (lf 27576869) (lf 27576869)) (node (lf 205077) (lf 8386959566732326) (lf 205077) (lf 205077))) (node (node (lf 15281266963606) (lf 24441805852) (lf 15281266963606) (lf 15281266963606)) (node (lf 20748875) (lf 14522663326732) (lf 20748875) (lf 20748875)) (node (lf 17349179197644) (lf 8314938064915468) (lf 17349179197644) (lf 17349179197644)) (node (lf 213345) (lf 16380765699128) (lf 213345) (lf 213345))) (node (node (lf 6319525391) (lf 14039999601694) (lf 6319525391) (lf 6319525391)) (node (lf 124627) (lf 15349719791654) (lf 124627) (lf 124627)) (node (lf 8883537143515348) (lf 8316450161850382) (lf 8883537143515348) (lf 8883537143515348)) (lf 51141660)))) (node (node (node (node (lf 71303) (lf 13424498599966) (lf 71303) (lf 71303)) (node (lf 63793843) (lf 12528176360478) (lf 63793843) (lf 63793843)) (node (lf 45639) (lf 16246161070122) (lf 45639) (lf 45639)) (node (lf 17345866345) (lf 11702189970452) (lf 17345866345) (lf 17345866345))) (node (node (lf 40705675) (lf 17488621141116) (lf 40705675) (lf 40705675)) (node (lf 16255308313) (lf 14592710305838) (lf 16255308313) (lf 16255308313)) (node (lf 25475613) (lf 16799286225004) (lf 25475613) (lf 25475613)) (node (lf 9024756340350174) (lf 17614231334948) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 14433815) (lf 7473126079240216) (lf 14433815) (lf 14433815)) (node (lf 27567426181) (lf 8954175500646478) (lf 27567426181) (lf 27567426181)) (node (lf 64869095) (lf 7331424369671176) (lf 64869095) (lf 64869095)) (node (lf 207143) (lf 7331291494119466) (lf 207143) (lf 207143))) (node (node (lf 24202527876) (lf 17066889341980) (lf 24202527876) (lf 24202527876)) (node (lf 28105345677) (lf 15346760698894) (lf 28105345677) (lf 28105345677)) (node (lf 29153873) (lf 17611010109452) (lf 29153873) (lf 29153873)) (node (lf 200053) (lf 8386962519522364) (lf 200053) (lf 200053)))) (node (node (node (lf 18094597) (lf 17480961031198) (lf 18094597) (lf 18094597)) (node (lf 8202250773) (lf 14177443814430) (lf 8202250773) (lf 8202250773)) (node (lf 126663) (lf 28369254456) (lf 126663) (lf 126663)) (node (lf 17625670340824) (lf 8175713477752852) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 9505144613639174) (lf 6344065068055576) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 65896107) (lf 17488066179118) (lf 65896107) (lf 65896107)) (node (lf 130783) (lf 5780013451320328) (lf 130783) (lf 130783)) (node (lf 34560932601) (lf 9021514951204900) (lf 34560932601) (lf 34560932601))) (node (node (lf 5047131659050690568) (lf 17475181264920) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 60661447) (lf 15346490689544) (lf 60661447) (lf 60661447)) (node (lf 33481412297) (lf 9023985094289416) (lf 33481412297) (lf 33481412297)) (node (lf 199997) (lf 9023989657692202) (lf 199997) (lf 199997))) (node (node (lf 15829951136902) (lf 27674057756) (lf 15829951136902) (lf 15829951136902)) (node (lf 6020685853485732878) (lf 14526155098132) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349875) (lf 8319473550413836) (lf 64349875) (lf 64349875)) (node (lf 215421) (lf 9023579756747836) (lf 215421) (lf 215421)))) (node (node (node (lf 3936775) (lf 17068649934900) (lf 3936775) (lf 3936775)) (node (lf 32932981413) (lf 27669322792) (lf 32932981413) (lf 32932981413)) (node (lf 65385173) (lf 16243057796668) (lf 65385173) (lf 65385173)) (node (lf 17346910781) (lf 5992772710976548) (lf 17346910781) (lf 17346910781))) (node (node (lf 27954583688) (lf 20426280984) (lf 27954583688) (lf 27954583688)) (node (lf 129725) (lf 8883528388374580) (lf 129725) (lf 129725)) (node (lf 118435) (lf 8174062599686152) (lf 118435) (lf 118435)) (node (lf 200969) (lf 16377544470566) (lf 200969) (lf 200969))) (node (node (lf 7612941) (lf 12079132) (lf 7612941) (lf 7612941)) (node (lf 31327621829) (lf 15972884860936) (lf 31327621829) (lf 31327621829)) (node (lf 62772907) (lf 6274107029604364) (lf 62772907) (lf 62772907)) (node (lf 218447) (lf 9023440975616050) (lf 218447) (lf 218447))) (node (node (lf 16012837) (lf 12528165343262) (lf 16012837) (lf 16012837)) (node (lf 13040392777) (lf 15972892200996) (lf 13040392777) (lf 13040392777)) (node (lf 33484564149) (lf 6626088460504078) (lf 33484564149) (lf 33484564149)) (node (lf 14044985595928) (lf 8600957656027216) (lf 14044985595928) (lf 14044985595928)))) (node (node (node (lf 9293627408781828) (lf 17344739735628) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 25683650215) (lf 17069305270312) (lf 25683650215) (lf 25683650215)) (node (lf 113307) (lf 16246167885892) (lf 113307) (lf 113307)) (node (lf 34021431997) (lf 8315216164049956) (lf 34021431997) (lf 34021431997))) (node (node (lf 24333593235) (lf 8738114216421400) (lf 24333593235) (lf 24333593235)) (node (lf 66944671) (lf 8739769926326344) (lf 66944671) (lf 66944671)) (node (lf 30722629) (lf 8315212405953544) (lf 30722629) (lf 30722629)) (node (lf 215325) (lf 8319477040074790) (lf 215325) (lf 215325))) (node (node (lf 8141337) (lf 25189404) (lf 8141337) (lf 8141337)) (node (lf 61710027) (lf 14525079255052) (lf 61710027) (lf 61710027)) (node (lf 17349179197644) (lf 6626363069977612) (lf 17349179197644) (lf 17349179197644)) (node (lf 220075) (lf 16244131530808) (lf 220075) (lf 220075))) (node (node (lf 14910510607) (lf 17063668112414) (lf 14910510607) (lf 14910510607)) (node (lf 6128138514200037396) (lf 16246160021542) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883330578753716) (lf 9023436143777806) (lf 8883330578753716) (lf 8883330578753716)) (lf 26894700572)))) (node (node (node (node (lf 75403) (lf 14044987168798) (lf 75403) (lf 75403)) (node (lf 92725) (lf 7191377027829790) (lf 92725) (lf 92725)) (node (lf 6165082517612825622) (lf 16795916888106) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6777925770117435480) (lf 9018901463585812) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 53302923) (lf 12389920552984) (lf 53302923) (lf 53302923)) (node (lf 10985778092986392) (lf 24452820014) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 32815693) (lf 17624990548084) (lf 32815693) (lf 32815693)) (node (lf 8989227831901374) (lf 8316453114640420) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 48050839) (lf 8950869717981208) (lf 48050839) (lf 48050839)) (node (lf 28642216581) (lf 8883532683341908) (lf 28642216581) (lf 28642216581)) (node (lf 62770887) (lf 8387367857063944) (lf 62770887) (lf 62770887)) (node (lf 210223) (lf 9020141366966314) (lf 210223) (lf 210223))) (node (node (lf 15692243223684) (lf 14183076237340) (lf 15692243223684) (lf 15692243223684)) (node (lf 31863442061) (lf 15349713500174) (lf 31863442061) (lf 31863442061)) (node (lf 33872489) (lf 8175712404011020) (lf 33872489) (lf 33872489)) (node (lf 203659) (lf 9020693538703420) (lf 203659) (lf 203659)))) (node (node (node (lf 37032581) (lf 51167272) (lf 37032581) (lf 37032581)) (node (lf 15718443541) (lf 14589760677918) (lf 15718443541) (lf 15718443541)) (node (lf 111193) (lf 31193878584) (lf 111193) (lf 111193)) (node (lf 66976507) (lf 9020138414176276) (lf 66976507) (lf 66976507))) (node (node (lf 41754247) (lf 7258858749180952) (lf 41754247) (lf 41754247)) (node (lf 17205419926698) (lf 8738255413472308) (lf 17205419926698) (lf 17205419926698)) (node (lf 6345578553394901072) (lf 8383657005292552) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34560669944) (lf 8390120394250276) (lf 34560669944) (lf 34560669944))) (node (node (lf 14863981684872) (lf 21216902172) (lf 14863981684872) (lf 14863981684872)) (node (lf 9816541705) (lf 15347295998984) (lf 9816541705) (lf 9816541705)) (node (lf 17073763371208) (lf 8313288797461516) (lf 17073763371208) (lf 17073763371208)) (node (lf 198981) (lf 16379155083314) (lf 198981) (lf 198981))) (node (node (lf 7661178377) (lf 28479367196) (lf 7661178377) (lf 7661178377)) (node (lf 8389164252632262) (lf 14522669618212) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 125557) (lf 8601223407130636) (lf 125557) (lf 125557)) (node (lf 210303) (lf 9023167708319806) (lf 210303) (lf 210303)))) (node (node (node (lf 43848327) (lf 24470405174) (lf 43848327) (lf 43848327)) (node (lf 16792832795812) (lf 34124356648) (lf 16792832795812) (lf 16792832795812)) (node (lf 65385113) (lf 16385215355964) (lf 65385113) (lf 65385113)) (node (lf 6849983639570135100) (lf 6907566392101924) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 47000211) (lf 12389920562200) (lf 47000211) (lf 47000211)) (node (lf 8470158879) (lf 8880230121902134) (lf 8470158879) (lf 8470158879)) (node (lf 124611) (lf 6626087655197704) (lf 124611) (lf 124611)) (node (lf 208137) (lf 7331290957248550) (lf 208137) (lf 208137))) (node (node (lf 24410653) (lf 27400359964) (lf 24410653) (lf 24410653)) (node (lf 31327621769) (lf 17620541702152) (lf 31327621769) (lf 31327621769)) (node (lf 121453) (lf 7329638200133644) (lf 121453) (lf 121453)) (node (lf 218453) (lf 14318905096248) (lf 218453) (lf 218453))) (node (node (lf 28604971) (lf 14589757509662) (lf 28604971) (lf 28604971)) (node (lf 28105874121) (lf 16795915315236) (lf 28105874121) (lf 28105874121)) (node (lf 34022484661) (lf 6626363338413070) (lf 34022484661) (lf 34022484661)) (node (lf 26212352024) (lf 9023994757965904) (lf 26212352024) (lf 26212352024)))) (node (node (node (lf 40178309) (lf 28496937044) (lf 40178309) (lf 40178309)) (node (lf 16930540709014) (lf 27674057768) (lf 16930540709014) (lf 16930540709014)) (node (lf 114331) (lf 16246171031632) (lf 114331) (lf 114331)) (node (lf 9024618900863164) (lf 6626916047021092) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 28628560517) (lf 7260508016634904) (lf 28628560517) (lf 28628560517)) (node (lf 67206332) (lf 8881057171548232) (lf 67206332) (lf 67206332)) (node (lf 64344805) (lf 12937530994696) (lf 64344805) (lf 64344805)) (node (lf 217375) (lf 9023576803957798) (lf 217375) (lf 217375))) (node (node (lf 38662584344) (lf 12531118139420) (lf 38662584344) (lf 38662584344)) (node (lf 14651005509) (lf 14527763619852) (lf 14651005509) (lf 14651005509)) (node (lf 33349167) (lf 8315212942824460) (lf 33349167) (lf 33349167)) (node (lf 209251) (lf 16383181627448) (lf 209251) (lf 209251))) (node (node (lf 10633247847109670) (lf 7049265148880926) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 32940337861) (lf 14523744937002) (lf 32940337861) (lf 32940337861)) (node (lf 33353271) (lf 11289873106964) (lf 33353271) (lf 33353271)) (lf 28505319452))))) (node (node (node (node (node (lf 9735) (lf 33874049052) (lf 9735) (lf 9735)) (node (lf 15449483827) (lf 8738115021727774) (lf 15449483827) (lf 15449483827)) (node (lf 32939281045) (lf 14525355555882) (lf 32939281045) (lf 32939281045)) (node (lf 66973427) (lf 8385170444404756) (lf 66973427) (lf 66973427))) (node (node (lf 3938827) (lf 33337176160) (lf 3938827) (lf 3938827)) (node (lf 16255315509) (lf 33317503016) (lf 16255315509) (lf 16255315509)) (node (lf 104091) (lf 16248993536104) (lf 104091) (lf 104091)) (node (lf 6886012574028586078) (lf 12941289091108) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14592728181394) (lf 8949357889481752) (lf 14592728181394) (lf 14592728181394)) (node (lf 100933) (lf 14595934693452) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 17610473238536) (lf 62245541) (lf 62245541)) (node (lf 204069) (lf 13079533875242) (lf 204069) (lf 204069))) (node (node (lf 84643) (lf 17066620905500) (lf 84643) (lf 84643)) (node (lf 28105348805) (lf 16247763818508) (lf 28105348805) (lf 28105348805)) (node (lf 34154075366) (lf 8597237677450252) (lf 34154075366) (lf 34154075366)) (node (lf 205711) (lf 17623358165048) (lf 205711) (lf 205711)))) (node (node (node (lf 6836920372497540) (lf 17064349200414) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8201201189) (lf 8950595645378590) (lf 8201201189) (lf 8201201189)) (node (lf 111255) (lf 14525089216562) (lf 111255) (lf 111255)) (node (lf 6777925769845846072) (lf 9019451219403796) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 9434638161548292) (lf 14588952197144) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 49637019) (lf 28479367214) (lf 49637019) (lf 49637019)) (node (lf 66435789) (lf 5990982246471688) (lf 66435789) (lf 66435789)) (node (lf 33881721) (lf 8316590553594916) (lf 33881721) (lf 33881721))) (node (node (lf 48049799) (lf 8951007156935704) (lf 48049799) (lf 48049799)) (node (lf 8036632260609156) (lf 17488603052128) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 8599298724896776) (lf 119401) (lf 119401)) (node (lf 214325) (lf 8317828309491754) (lf 214325) (lf 214325))) (node (node (lf 5299825683971458054) (lf 17481623703580) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8318658068976780) (lf 17622153887758) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 25305976199272) (lf 8175849842965516) (lf 25305976199272) (lf 25305976199272)) (node (lf 219513) (lf 8319479992864828) (lf 219513) (lf 219513)))) (node (node (node (lf 43326085) (lf 42778670) (lf 43326085) (lf 43326085)) (node (lf 5552520258378024980) (lf 17338547093534) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 25473609) (lf 32807643192) (lf 25473609) (lf 25473609)) (node (lf 66975467) (lf 8319474624155668) (lf 66975467) (lf 66975467))) (node (node (lf 73357) (lf 8947708622027800) (lf 73357) (lf 73357)) (node (lf 96829) (lf 8880504731375668) (lf 96829) (lf 96829)) (node (lf 120549) (lf 9017388024473608) (lf 120549) (lf 120549)) (node (lf 206083) (lf 11704605889574) (lf 206083) (lf 206083))) (node (node (lf 8141339) (lf 14039999593500) (lf 8141339) (lf 8141339)) (node (lf 14112033289) (lf 15349711927304) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 6624851241478156) (lf 29152811) (lf 29152811)) (node (lf 213321) (lf 8386823738390578) (lf 213321) (lf 213321))) (node (node (lf 14103628297) (lf 33855422492) (lf 14103628297) (lf 14103628297)) (node (lf 107089) (lf 29973573668) (lf 107089) (lf 107089)) (node (lf 16807930421) (lf 5851894829828110) (lf 16807930421) (lf 16807930421)) (node (lf 219519) (lf 8317831799152708) (lf 219519) (lf 219519)))) (node (node (node (lf 70153) (lf 14595423774792) (lf 70153) (lf 70153)) (node (lf 7664854567) (lf 14043220831272) (lf 7664854567) (lf 7664854567)) (node (lf 63051) (lf 17622165946428) (lf 63051) (lf 63051)) (node (lf 34023009005) (lf 9018628733160484) (lf 34023009005) (lf 34023009005))) (node (node (lf 7121154581) (lf 20426284056) (lf 7121154581) (lf 7121154581)) (node (lf 97951) (lf 14592981903414) (lf 97951) (lf 97951)) (node (lf 28627557) (lf 9018624975064072) (lf 28627557) (lf 28627557)) (node (lf 204047) (lf 9020140830095398) (lf 204047) (lf 204047))) (node (node (lf 5155429569463331854) (lf 33855393820) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8177645701663880) (lf 14521858017292) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32823885) (lf 11426238319628) (lf 32823885) (lf 32823885)) (node (lf 210267) (lf 17617452562488) (lf 210267) (lf 210267))) (node (node (lf 28604941) (lf 12390725868574) (lf 28604941) (lf 28604941)) (node (lf 43603) (lf 15347303863334) (lf 43603) (lf 43603)) (node (lf 34021427893) (lf 16374323245070) (lf 34021427893) (lf 34021427893)) (node (lf 26213891100) (lf 9023586199198828) (lf 26213891100) (lf 26213891100))))) (node (node (node (node (lf 75397) (lf 21918931998) (lf 75397) (lf 75397)) (node (lf 48065203) (lf 7190140077239326) (lf 48065203) (lf 48065203)) (node (lf 8599858840176788) (lf 15352405205034) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64868023) (lf 6626089265810452) (lf 64868023) (lf 64868023))) (node (node (lf 40704651) (lf 34142485600) (lf 40704651) (lf 40704651)) (node (lf 7664325145) (lf 17488066179112) (lf 7664325145) (lf 7664325145)) (node (lf 25475669) (lf 16386966215788) (lf 25475669) (lf 25475669)) (node (lf 34560931567) (lf 16239836557348) (lf 34560931567) (lf 34560931567))) (node (node (lf 77335) (lf 8739488605966360) (lf 77335) (lf 77335)) (node (lf 5840189336935760900) (lf 8954175232211020) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 8316449356544008) (lf 27577895) (lf 27577895)) (node (lf 200999) (lf 16790399774762) (lf 200999) (lf 200999))) (node (node (lf 84517) (lf 14043220831260) (lf 84517) (lf 84517)) (node (lf 31863445133) (lf 17620542750732) (lf 31863445133) (lf 31863445133)) (node (lf 17486886587598) (lf 15961736376332) (lf 17486886587598) (lf 17486886587598)) (node (lf 218023) (lf 17624968783928) (lf 218023) (lf 218023)))) (node (node (node (lf 18092549) (lf 17475986540062) (lf 18092549) (lf 18092549)) (node (lf 15717393957) (lf 8880501778585630) (lf 15717393957) (lf 15717393957)) (node (lf 114375) (lf 16795918985266) (lf 114375) (lf 114375)) (node (lf 17625670871256) (lf 16787446984724) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 73231) (lf 17475181230104) (lf 73231) (lf 73231)) (node (lf 50161323) (lf 33855422510) (lf 50161323) (lf 50161323)) (node (lf 65119) (lf 8172413332232200) (lf 65119) (lf 65119)) (node (lf 17346916961) (lf 8176265381054500) (lf 17346916961) (lf 17346916961))) (node (node (lf 14955029) (lf 8951419473799192) (lf 14955029) (lf 14955029)) (node (lf 54366919) (lf 14519709476872) (lf 54366919) (lf 54366919)) (node (lf 27562537) (lf 9023160460562440) (lf 27562537) (lf 27562537)) (node (lf 201017) (lf 8390121199556650) (lf 201017) (lf 201017))) (node (node (lf 30917873314) (lf 17344721098780) (lf 30917873314) (lf 30917873314)) (node (lf 14919441935) (lf 14522665423892) (lf 14919441935) (lf 14919441935)) (node (lf 32303731) (lf 8177086793555980) (lf 32303731) (lf 32303731)) (node (lf 211325) (lf 8390123615475772) (lf 211325) (lf 211325)))) (node (node (node (lf 51726981) (lf 14594748753972) (lf 51726981) (lf 51726981)) (node (lf 32930883237) (lf 8954169058195486) (lf 32930883237) (lf 32930883237)) (node (lf 23368217) (lf 15352409923644) (lf 23368217) (lf 23368217)) (node (lf 129661) (lf 9023436949084180) (lf 129661) (lf 129661))) (node (node (lf 72329) (lf 14039194292248) (lf 72329) (lf 72329)) (node (lf 32799261) (lf 17066620928052) (lf 32799261) (lf 32799261)) (node (lf 120551) (lf 6625950216243208) (lf 120551) (lf 120551)) (node (lf 220075) (lf 13078997004326) (lf 220075) (lf 220075))) (node (node (lf 79507) (lf 17063668104220) (lf 79507) (lf 79507)) (node (lf 5912387943877871624) (lf 14527762571272) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248619) (lf 9017388561344524) (lf 62248619) (lf 62248619)) (node (lf 210255) (lf 8600953629495346) (lf 210255) (lf 210255))) (node (node (lf 10492233332311050) (lf 17488603052060) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 13040393801) (lf 14526159292452) (lf 13040393801) (lf 13040393801)) (node (lf 6705727369733253172) (lf 8174063404992526) (lf 6705727369733253172) (lf 6705727369733253172)) (node (lf 26212326424) (lf 9023993147353156) (lf 26212326424) (lf 26212326424)))) (node (node (node (lf 9293627404848132) (lf 14183643782220) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8470160935) (lf 14045636759592) (lf 8470160935) (lf 8470160935)) (node (lf 113363) (lf 17622166470718) (lf 113363) (lf 113363)) (node (lf 34560404157) (lf 6696735035905060) (lf 34560404157) (lf 34560404157))) (node (node (lf 4973805503337735172) (lf 7260370577680408) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 66944671) (lf 8883528656810038) (lf 66944671) (lf 66944671)) (node (lf 30726757) (lf 6907837511914504) (lf 30726757) (lf 30726757)) (node (lf 206101) (lf 9020278269049894) (lf 206101) (lf 206101))) (node (node (lf 15281266963598) (lf 26862443548) (lf 15281266963598) (lf 15281266963598)) (node (lf 54368971) (lf 15347297047564) (lf 54368971) (lf 54368971)) (node (lf 33885115620) (lf 9018625511934988) (lf 33885115620) (lf 33885115620)) (node (lf 215393) (lf 16793084132408) (lf 215393) (lf 215393))) (node (node (lf 14910510631) (lf 14177439079454) (lf 14910510631) (lf 14910510631)) (node (lf 108179) (lf 14527770435622) (lf 108179) (lf 108179)) (node (lf 8883537143515316) (lf 8386818906552334) (lf 8883537143515316) (lf 8883537143515316)) (lf 24201947164)))) (node (node (node (node (lf 75399) (lf 12528863702046) (lf 75399) (lf 75399)) (node (lf 48064147) (lf 8738252460682270) (lf 48064147) (lf 48064147)) (node (lf 61017) (lf 16247771682858) (lf 61017) (lf 61017)) (node (lf 17345866297) (lf 6626364143719444) (lf 17345866297) (lf 17345866297))) (node (node (lf 44899979) (lf 10878086297624) (lf 44899979) (lf 44899979)) (node (lf 10981448363298840) (lf 24184383534) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 24422989) (lf 17623916806252) (lf 24422989) (lf 24422989)) (node (lf 9024756340341950) (lf 6697971986495524) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 40185491) (lf 14039199553560) (lf 40185491) (lf 40185491)) (node (lf 30791799493) (lf 17070915895380) (lf 30791799493) (lf 30791799493)) (node (lf 61198023) (lf 8175849306094600) (lf 61198023) (lf 61198023)) (node (lf 199979) (lf 8175716430542890) (lf 199979) (lf 199979))) (node (node (lf 30648912546) (lf 17341768297500) (lf 30648912546) (lf 30648912546)) (node (lf 31867642573) (lf 14522663851022) (lf 31867642573) (lf 31867642573)) (node (lf 33873513) (lf 6697968765270028) (lf 33873513) (lf 33873513)) (node (lf 202101) (lf 9020281221839932) (lf 202101) (lf 202101)))) (node (node (node (lf 9710085) (lf 24201947176) (lf 9710085) (lf 9710085)) (node (lf 15719494197) (lf 8739901728136222) (lf 15719494197) (lf 15719494197)) (node (lf 102039) (lf 29979867192) (lf 102039) (lf 102039)) (node (lf 33356411) (lf 8316450967156756) (lf 33356411) (lf 33356411))) (node (node (lf 9505146761122822) (lf 6414433812757528) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 47011483) (lf 17488603052078) (lf 47011483) (lf 47011483)) (node (lf 114335) (lf 5991119685426184) (lf 114335) (lf 114335)) (node (lf 67501821) (lf 8319476771639332) (lf 67501821) (lf 67501821))) (node (node (lf 20574972553) (lf 8883524630278168) (lf 20574972553) (lf 20574972553)) (node (lf 54365831) (lf 14522125405192) (lf 54365831) (lf 54365831)) (node (lf 17073763371208) (lf 5780013988191244) (lf 17073763371208) (lf 17073763371208)) (node (lf 203069) (lf 12943168139314) (lf 203069) (lf 203069))) (node (node (lf 7661178405) (lf 17070110579740) (lf 7661178405) (lf 7661178405)) (node (lf 6020685853485730830) (lf 15971277393940) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64874163) (lf 8600948529221644) (lf 64874163) (lf 64874163)) (node (lf 217469) (lf 9023992073611324) (lf 217469) (lf 217469)))) (node (node (node (lf 10228231) (lf 17343527843892) (lf 10228231) (lf 10228231)) (node (lf 32932981397) (lf 25189416) (lf 32932981397) (lf 32932981397)) (node (lf 56994457) (lf 16246165788732) (lf 56994457) (lf 56994457)) (node (lf 16807942717) (lf 11429459545124) (lf 16807942717) (lf 16807942717))) (node (node (lf 13380115) (lf 17062862802968) (lf 13380115) (lf 13380115)) (node (lf 66419381) (lf 8953897133076532) (lf 66419381) (lf 66419381)) (node (lf 124651) (lf 8314800089090056) (lf 124651) (lf 124651)) (node (lf 201993) (lf 16789862903846) (lf 201993) (lf 201993))) (node (node (lf 16005653) (lf 24172843036) (lf 16005653) (lf 16005653)) (node (lf 28104297097) (lf 16246152157192) (lf 28104297097) (lf 28104297097)) (node (lf 65918635) (lf 11288799365132) (lf 65918635) (lf 65918635)) (node (lf 211285) (lf 9023990731434034) (lf 211285) (lf 211285))) (node (node (lf 11291149) (lf 13765120643102) (lf 11291149) (lf 11291149)) (node (lf 21273161) (lf 16246159497252) (lf 21273161) (lf 21273161)) (node (lf 34021435093) (lf 8385307078052878) (lf 34021435093) (lf 34021435093)) (node (lf 14182424550424) (lf 8601232533936208) (lf 14182424550424) (lf 14182424550424)))) (node (node (node (lf 40178311) (lf 17482178690124) (lf 40178311) (lf 40178311)) (node (lf 25683650199) (lf 27405621288) (lf 25683650199) (lf 25683650199)) (node (lf 114387) (lf 16383606840388) (lf 114387) (lf 114387)) (node (lf 34019326653) (lf 8385584908751908) (lf 34019326653) (lf 34019326653))) (node (node (lf 28628560531) (lf 8878851705825304) (lf 28628560531) (lf 28628560531)) (node (lf 97981) (lf 8880507415730248) (lf 97981) (lf 97981)) (node (lf 30722597) (lf 8385581150655496) (lf 30722597) (lf 30722597)) (node (lf 218397) (lf 8389845784776742) (lf 218397) (lf 218397))) (node (node (lf 25443869) (lf 33317477404) (lf 25443869) (lf 25443869)) (node (lf 54367883) (lf 15349712975884) (lf 54367883) (lf 54367883)) (node (lf 33885112524) (lf 6696731814679564) (lf 33885112524) (lf 33885112524)) (node (lf 197987) (lf 16793889441848) (lf 197987) (lf 197987))) (node (node (lf 8468057615) (lf 17338547067934) (lf 8468057615) (lf 8468057615)) (node (lf 6128983214411523092) (lf 16247770634278) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8883537139837108) (lf 9023985899595790) (lf 8883537139837108) (lf 8883537139837108)) (lf 27431573532)))) (node (node (node (node (lf 83595) (lf 14182426123294) (lf 83595) (lf 83595)) (node (lf 8202250803) (lf 7472852006637598) (lf 8202250803) (lf 8202250803)) (node (lf 111315) (lf 17620550615082) (lf 111315) (lf 111315)) (node (lf 6777925770117435448) (lf 12251945788436) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 7118946179815563) (lf 12527360030744) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 50166451) (lf 17344184225838) (lf 50166451) (lf 50166451)) (node (lf 24418845) (lf 17624993693812) (lf 24418845) (lf 24418845)) (node (lf 131713) (lf 8386821859342372) (lf 131713) (lf 131713))) (node (node (lf 41758355) (lf 7473263518194712) (lf 41758355) (lf 41758355)) (node (lf 30791797381) (lf 8953901428043860) (lf 30791797381) (lf 30791797381)) (node (lf 62770855) (lf 9020686559381512) (lf 62770855) (lf 62770855)) (node (lf 216367) (lf 8316591358901290) (lf 216367) (lf 216367))) (node (node (lf 85543) (lf 14595394670620) (lf 85543) (lf 85543)) (node (lf 31867640461) (lf 15349981936654) (lf 31867640461) (lf 31867640461)) (node (lf 28627537) (lf 8316449893414924) (lf 28627537) (lf 28627537)) (node (lf 211321) (lf 8177093236006972) (lf 211321) (lf 211321)))) (node (node (node (lf 39129733) (lf 33865660456) (lf 39129733) (lf 39129733)) (node (lf 8201194005) (lf 8740314044999710) (lf 8201194005) (lf 8201194005)) (node (lf 25473621) (lf 31197024312) (lf 25473621) (lf 25473621)) (node (lf 66451187) (lf 8386957150813204) (lf 66451187) (lf 66451187))) (node (node (lf 54337159) (lf 7469964983286808) (lf 54337159) (lf 54337159)) (node (lf 17205419926682) (lf 7261748725321780) (lf 17205419926682) (lf 17205419926682)) (node (lf 52837) (lf 5991532002289672) (lf 52837) (lf 52837)) (node (lf 199555) (lf 8601226628356132) (lf 199555) (lf 199555))) (node (node (lf 29031214228) (lf 21218475036) (lf 29031214228) (lf 29031214228)) (node (lf 14112034313) (lf 14523736024072) (lf 14112034313) (lf 14112034313)) (node (lf 33347194056) (lf 5780426305054732) (lf 33347194056) (lf 33347194056)) (node (lf 200005) (lf 16791473516594) (lf 200005) (lf 200005))) (node (node (lf 14107824679) (lf 17070915889180) (lf 14107824679) (lf 14107824679)) (node (lf 7825252091006094) (lf 15347303339044) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16808995413) (lf 9023435875342348) (lf 16808995413) (lf 16808995413)) (node (lf 211867) (lf 8390123883911230) (lf 211867) (lf 211867)))) (node (node (node (lf 43851399) (lf 26220216374) (lf 43851399) (lf 43851399)) (node (lf 16792832795796) (lf 12531118139432) (lf 16792832795796) (lf 16792832795796)) (node (lf 48733) (lf 16795921606716) (lf 48733) (lf 48733)) (node (lf 6849983639568037948) (lf 7329778860313636) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 47001235) (lf 12527360039960) (lf 47001235) (lf 47001235)) (node (lf 17062194735) (lf 7262023871666230) (lf 17062194735) (lf 17062194735)) (node (lf 124579) (lf 7329775102217224) (lf 124579) (lf 124579)) (node (lf 198925) (lf 8175715893671974) (lf 198925) (lf 198925))) (node (node (lf 8194894349) (lf 27669319708) (lf 8194894349) (lf 8194894349)) (node (lf 8177645701663940) (lf 17622152314888) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 55915) (lf 8174063136557068) (lf 55915) (lf 55915)) (node (lf 221525) (lf 15968178829368) (lf 221525) (lf 221525))) (node (node (lf 28595725) (lf 21231587358) (lf 28595725) (lf 28595725)) (node (lf 54894285) (lf 16797525927972) (lf 54894285) (lf 54894285)) (node (lf 33484557013) (lf 8315213211259918) (lf 33484557013) (lf 33484557013)) (node (lf 17068642594840) (lf 8601235755161704) (lf 17068642594840) (lf 17068642594840)))) (node (node (node (lf 52761221) (lf 28505325652) (lf 52761221) (lf 52761221)) (node (lf 16929599868054) (lf 17344989535272) (lf 16929599868054) (lf 16929599868054)) (node (lf 108235) (lf 16383609986128) (lf 108235) (lf 108235)) (node (lf 9024618898766012) (lf 8315765919867940) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 28635902613) (lf 7471614250740760) (lf 28635902613) (lf 28635902613)) (node (lf 35395) (lf 17069305282632) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 14311925772296) (lf 61196997) (lf 61196997)) (node (lf 218399) (lf 12254898578474) (lf 218399) (lf 218399))) (node (node (lf 18979) (lf 13768073439260) (lf 18979) (lf 18979)) (node (lf 10891856397) (lf 15352397340684) (lf 10891856397) (lf 10891856397)) (node (lf 29138479) (lf 8385581687526412) (lf 29138479) (lf 29138479)) (node (lf 201065) (lf 17620136927288) (lf 201065) (lf 201065))) (node (node (lf 10633245832530958) (lf 7190002638284830) (lf 10633245832530958) (lf 10633245832530958)) (node (lf 29181184661) (lf 28364533802) (lf 29181184661) (lf 29181184661)) (node (lf 65400563) (lf 6625951826855956) (lf 65400563) (lf 65400563)) (lf 42778652))))) (node (node (node (node (node (lf 4650039322884967428) (lf 34142485532) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10770135703634962) (lf 8878852511131678) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 8600134121530564) (lf 15349989276714) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64874167) (lf 8596276678510612) (lf 64874167) (lf 64874167))) (node (node (lf 11278859) (lf 33865660512) (lf 11278859) (lf 11278859)) (node (lf 7664849433) (lf 33855422504) (lf 7664849433) (lf 7664849433)) (node (lf 128667) (lf 16386432490600) (lf 128667) (lf 128667)) (node (lf 6886012574028577854) (lf 13078728568868) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 7471476828873860) (lf 7191376222523416) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 11428729413) (lf 17069842153548) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 6697968228399112) (lf 64342725) (lf 64342725)) (node (lf 207141) (lf 13491852308522) (lf 207141) (lf 207141))) (node (node (lf 85667) (lf 17341499861020) (lf 85667) (lf 85667)) (node (lf 31864494795) (lf 16383592160268) (lf 31864494795) (lf 31864494795)) (node (lf 32139496654) (lf 12938067865612) (lf 32139496654) (lf 32139496654)) (node (lf 211313) (lf 16799258171448) (lf 211313) (lf 211313)))) (node (node (node (lf 68101) (lf 17068644167710) (lf 68101) (lf 68101)) (node (lf 8201201173) (lf 7473126884546590) (lf 8201201173) (lf 8201201173)) (node (lf 108231) (lf 14526162962482) (lf 108231) (lf 108231)) (node (lf 34559355625) (lf 12939141607444) (lf 34559355625) (lf 34559355625))) (node (node (lf 53811851) (lf 20426274840) (lf 53811851) (lf 53811851)) (node (lf 65895091) (lf 17070915889198) (lf 65895091) (lf 65895091)) (node (lf 33880910028) (lf 9638995040264) (lf 33880910028) (lf 33880910028)) (node (lf 17347441249) (lf 8386959298296868) (lf 17347441249) (lf 17347441249))) (node (node (lf 78361) (lf 14588955371544) (lf 78361) (lf 78361)) (node (lf 8036632797480068) (lf 8954181137791096) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577929) (lf 9021511193108488) (lf 27577929) (lf 27577929)) (node (lf 210231) (lf 9021515756511274) (lf 210231) (lf 210231))) (node (node (lf 5299825684776764422) (lf 14183613110300) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8318657665534092) (lf 14521860114452) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 25305976199248) (lf 8316587332369420) (lf 25305976199248) (lf 25305976199248)) (node (lf 221561) (lf 8389848737566780) (lf 221561) (lf 221561)))) (node (node (node (lf 51714693) (lf 51167278) (lf 51714693) (lf 51714693)) (node (lf 25414690469) (lf 17475986571294) (lf 25414690469) (lf 25414690469)) (node (lf 31769177) (lf 34418262072) (lf 31769177) (lf 31769177)) (node (lf 130811) (lf 9023162071175188) (lf 130811) (lf 130811))) (node (node (lf 73353) (lf 20413173784) (lf 73353) (lf 73353)) (node (lf 16017949) (lf 14180396604468) (lf 16017949) (lf 16017949)) (node (lf 124645) (lf 5851894024521736) (lf 124645) (lf 124645)) (node (lf 207763) (lf 6626366559638566) (lf 207763) (lf 207763))) (node (node (lf 41760403) (lf 14177439071260) (lf 41760403) (lf 41760403)) (node (lf 14114132489) (lf 14525346642952) (lf 14114132489) (lf 14114132489)) (node (lf 62773995) (lf 8172963624921100) (lf 62773995) (lf 62773995)) (node (lf 214345) (lf 8597929972496434) (lf 214345) (lf 214345))) (node (node (lf 14107824649) (lf 34124382236) (lf 14107824649) (lf 14107824649)) (node (lf 10892384841) (lf 14525085546532) (lf 10892384841) (lf 10892384841)) (node (lf 6705727369736931380) (lf 5992632319232014) (lf 6705727369736931380) (lf 6705727369736931380)) (node (lf 221567) (lf 9021519246172228) (lf 221567) (lf 221567)))) (node (node (node (lf 9808654857) (lf 26886324296) (lf 9808654857) (lf 9808654857)) (node (lf 8470687271) (lf 24452820008) (lf 8470687271) (lf 8470687271)) (node (lf 63003) (lf 16247776925758) (lf 63003) (lf 63003)) (node (lf 34023004861) (lf 6274522567693348) (lf 34023004861) (lf 34023004861))) (node (node (lf 11416121877) (lf 17062862806040) (lf 11416121877) (lf 11416121877)) (node (lf 130751) (lf 17066889363510) (lf 130751) (lf 130751)) (node (lf 30724709) (lf 11700579357704) (lf 30724709) (lf 30724709)) (node (lf 206095) (lf 8175853332626470) (lf 206095) (lf 206095))) (node (node (lf 21381328527) (lf 34124353564) (lf 21381328527) (lf 21381328527)) (node (lf 8177645701662856) (lf 15346491738124) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34019333837) (lf 6626088192068620) (lf 34019333837) (lf 34019333837)) (node (lf 207763) (lf 15968447265848) (lf 207763) (lf 207763))) (node (node (lf 20630354285604) (lf 12528165346334) (lf 20630354285604) (lf 20630354285604)) (node (lf 109267) (lf 29974097958) (lf 109267) (lf 109267)) (node (lf 34021419701) (lf 17611278544910) (lf 34021419701) (lf 34021419701)) (node (lf 42749980) (lf 9023998516062316) (lf 42749980) (lf 42749980))))) (node (node (node (node (lf 83589) (lf 26213899294) (lf 83589) (lf 83589)) (node (lf 24609384083) (lf 7260508821941278) (lf 24609384083) (lf 24609384083)) (node (lf 8600133718083732) (lf 15971283161130) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 8953906156129462) (lf 8596414117465108) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 44898955) (lf 17350645315704) (lf 44898955) (lf 44898955)) (node (lf 16255314473) (lf 17488603052072) (lf 16255314473) (lf 16255314473)) (node (lf 25475661) (lf 16386969361516) (lf 25475661) (lf 25475661)) (node (lf 34560925375) (lf 16377276035108) (lf 34560925375) (lf 34560925375))) (node (node (lf 8139287) (lf 8880226095370264) (lf 8139287) (lf 8139287)) (node (lf 28642218693) (lf 14596203128910) (lf 28642218693) (lf 28642218693)) (node (lf 29150759) (lf 8386818101245960) (lf 29150759) (lf 29150759)) (node (lf 202023) (lf 17615036641322) (lf 202023) (lf 202023))) (node (node (lf 13914661) (lf 14592978742300) (lf 13914661) (lf 13914661)) (node (lf 29717011141) (lf 17622153363468) (lf 29717011141) (lf 29717011141)) (node (lf 29153897) (lf 16236615331852) (lf 29153897) (lf 29153897)) (node (lf 219505) (lf 8175856285416508) (lf 219505) (lf 219505)))) (node (node (node (lf 5511685) (lf 17476666063902) (lf 5511685) (lf 5511685)) (node (lf 15717393941) (lf 8950870523287582) (lf 15717393941) (lf 15717393941)) (node (lf 126687) (lf 16797529598002) (lf 126687) (lf 126687)) (node (lf 17144231350488) (lf 17612083851284) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10615537167) (lf 10878088920088) (lf 10615537167) (lf 10615537167)) (node (lf 50161307) (lf 34124382254) (lf 50161307) (lf 50161307)) (node (lf 48671) (lf 8313150821636104) (lf 48671) (lf 48671)) (node (lf 33880673) (lf 8177090014781476) (lf 33880673) (lf 33880673))) (node (node (lf 7656974857) (lf 17062862831640) (lf 7656974857) (lf 7656974857)) (node (lf 60658375) (lf 15344343197704) (lf 60658375) (lf 60658375)) (node (lf 16267907625) (lf 9023435338471432) (lf 16267907625) (lf 16267907625)) (node (lf 205113) (lf 9023439901874218) (lf 205113) (lf 205113))) (node (node (lf 30913938566) (lf 17482160576540) (lf 30913938566) (lf 30913938566)) (node (lf 6020685853485732934) (lf 28358766612) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 30729779) (lf 8317824282959884) (lf 30729779) (lf 30729779)) (node (lf 212349) (lf 8601229849581628) (lf 212349) (lf 212349)))) (node (node (node (lf 6907426824589445) (lf 24201969716) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 32930883221) (lf 24441805864) (lf 32930883221) (lf 32930883221)) (node (lf 31765017) (lf 15971287879740) (lf 31765017) (lf 31765017)) (node (lf 17346914925) (lf 9023574388038676) (lf 17346914925) (lf 17346914925))) (node (node (lf 107149) (lf 14176633770008) (lf 107149) (lf 107149)) (node (lf 21732013664284) (lf 17341499883572) (lf 21732013664284) (lf 21732013664284)) (node (lf 124647) (lf 6696318960945160) (lf 124647) (lf 124647)) (node (lf 222127) (lf 15965226037286) (lf 222127) (lf 222127))) (node (node (lf 79499) (lf 17338547059740) (lf 79499) (lf 79499)) (node (lf 31325523653) (lf 14311929716744) (lf 31325523653) (lf 31325523653)) (node (lf 65920747) (lf 5851894561392652) (lf 65920747) (lf 65920747)) (node (lf 215375) (lf 9023166097707058) (lf 215375) (lf 215375))) (node (node (lf 61691531) (lf 21218480158) (lf 61691531) (lf 61691531)) (node (lf 21274185) (lf 14527769911332) (lf 21274185) (lf 21274185)) (node (lf 34022484723) (lf 8314800894396430) (lf 34022484723) (lf 34022484723)) (node (lf 13424765463576) (lf 8319482677219408) (lf 13424765463576) (lf 13424765463576)))) (node (node (node (lf 4758337233296296964) (lf 27423195212) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5588619561984091158) (lf 14595394670632) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113355) (lf 14527778299972) (lf 113355) (lf 113355)) (node (lf 34560400093) (lf 7330053738222628) (lf 34560400093) (lf 34560400093))) (node (node (lf 4974933052512019460) (lf 7471476811786264) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 50163359) (lf 7262026287585352) (lf 50163359) (lf 50163359)) (node (lf 28625477) (lf 7330049980126216) (lf 28625477) (lf 28625477)) (node (lf 211225) (lf 8177090283216934) (lf 211225) (lf 211225))) (node (node (lf 15281266961550) (lf 27669322780) (lf 15281266961550) (lf 15281266961550)) (node (lf 61709003) (lf 14523737072652) (lf 61709003) (lf 61709003)) (node (lf 31871060172) (lf 6274519346467852) (lf 31871060172) (lf 31871060172)) (node (lf 217441) (lf 17617720998968) (lf 217441) (lf 217441))) (node (node (lf 8468059663) (lf 14589757512734) (lf 8468059663) (lf 8468059663)) (node (lf 109141) (lf 15971282112550) (lf 109141) (lf 109141)) (node (lf 8883537143507124) (lf 9020137608869902) (lf 8883537143507124) (lf 8883537143507124)) (lf 24470383644)))) (node (node (node (node (lf 83591) (lf 13424767036446) (lf 83591) (lf 83591)) (node (lf 63794867) (lf 8878989950086174) (lf 63794867) (lf 63794867)) (node (lf 45591) (lf 16383600024618) (lf 45591) (lf 45591)) (node (lf 16271069753) (lf 8385582761268244) (lf 16271069753) (lf 16271069753))) (node (node (lf 53288587) (lf 20411594776) (lf 53288587) (lf 53288587)) (node (lf 10985778093516840) (lf 17066620905518) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 32815701) (lf 17623919951980) (lf 32815701) (lf 32815701)) (node (lf 9024756338244798) (lf 7331290688813092) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 41759383) (lf 8739763483875352) (lf 41759383) (lf 41759383)) (node (lf 28641168005) (lf 17345794850900) (lf 28641168005) (lf 28641168005)) (node (lf 61197991) (lf 8386955540200456) (lf 61197991) (lf 61197991)) (node (lf 207147) (lf 8316453919946794) (lf 207147) (lf 207147))) (node (node (lf 30644978820) (lf 17479207775260) (lf 30644978820) (lf 30644978820)) (node (lf 31864494733) (lf 15347297571854) (lf 31864494733) (lf 31864494733)) (node (lf 29151825) (lf 6909074999375884) (lf 29151825) (lf 29151825)) (node (lf 205173) (lf 7331843665856572) (lf 205173) (lf 205173)))) (node (node (node (lf 18098693) (lf 26894700584) (lf 18098693) (lf 18098693)) (node (lf 7664323093) (lf 8880639217540126) (lf 7664323093) (lf 7664323093)) (node (lf 126615) (lf 28371355704) (lf 126615) (lf 126615)) (node (lf 32831091) (lf 8386819711858708) (lf 32831091) (lf 32831091))) (node (node (lf 41754251) (lf 7047752515075096) (lf 41754251) (lf 41754251)) (node (lf 65889963) (lf 7190143030029364) (lf 65889963) (lf 65889963)) (node (lf 25475665) (lf 6624438387743752) (lf 25475665) (lf 25475665)) (node (lf 67501817) (lf 8389845516341284) (lf 67501817) (lf 67501817))) (node (node (lf 29165431433) (lf 8953893374980120) (lf 29165431433) (lf 29165431433)) (node (lf 102985) (lf 15346759126024) (lf 102985) (lf 102985)) (node (lf 33347194084) (lf 6624438924614668) (lf 33347194084) (lf 33347194084)) (node (lf 209815) (lf 15966836650034) (lf 209815) (lf 209815))) (node (node (lf 5513169417) (lf 17344989535260) (lf 5513169417) (lf 5513169417)) (node (lf 32132931215) (lf 16246155302932) (lf 32132931215) (lf 32132931215)) (node (lf 65922739) (lf 9023160997433356) (lf 65922739) (lf 65922739)) (node (lf 219517) (lf 8388199738548286) (lf 219517) (lf 219517)))) (node (node (node (lf 10231303) (lf 17478949076020) (lf 10231303) (lf 10231303)) (node (lf 32930876053) (lf 33317477416) (lf 32930876053) (lf 32930876053)) (node (lf 65385161) (lf 16247776401468) (lf 65385161) (lf 65385161)) (node (lf 6849983639570143324) (lf 6626091413294116) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 39660179) (lf 17337741758488) (lf 39660179) (lf 39660179)) (node (lf 66419381) (lf 8954172010985524) (lf 66419381) (lf 66419381)) (node (lf 120515) (lf 8385168833792008) (lf 120515) (lf 120515)) (node (lf 204041) (lf 17614499770406) (lf 204041) (lf 204041))) (node (node (lf 16005645) (lf 24441802780) (lf 16005645) (lf 16005645)) (node (lf 31329718981) (lf 16247762769928) (lf 31329718981) (lf 31329718981)) (node (lf 61707947) (lf 6625950753114124) (lf 61707947) (lf 61707947)) (node (lf 212309) (lf 13081949796408) (lf 212309) (lf 212309))) (node (node (lf 28595749) (lf 14039999598622) (lf 28595749) (lf 28595749)) (node (lf 25469517) (lf 16247770109988) (lf 25469517) (lf 25469517)) (node (lf 34022484709) (lf 9018625780370446) (lf 34022484709) (lf 34022484709)) (node (lf 14590446446616) (lf 9023445002147920) (lf 14590446446616) (lf 14590446446616)))) (node (node (node (lf 52761223) (lf 27691630670) (lf 52761223) (lf 52761223)) (node (lf 13081309170838) (lf 17069842143272) (lf 13081309170838) (lf 13081309170838)) (node (lf 114379) (lf 17620557430852) (lf 114379) (lf 114379)) (node (lf 9024618900871388) (lf 9018903611069476) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 28635900563) (lf 7049401782529048) (lf 28635900563) (lf 28635900563)) (node (lf 131775) (lf 14183080959048) (lf 131775) (lf 131775)) (node (lf 26511909) (lf 9018899852973064) (lf 26511909) (lf 26511909)) (node (lf 220445) (lf 9023164487094310) (lf 220445) (lf 220445))) (node (node (lf 25443865) (lf 33855396892) (lf 25443865) (lf 25443865)) (node (lf 8247326714725514) (lf 15349981412364) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 122479) (lf 7330050516997132) (lf 122479) (lf 122479)) (node (lf 204131) (lf 17618526308408) (lf 204131) (lf 204131))) (node (node (lf 14910508559) (lf 17475986545694) (lf 14910508559) (lf 14910508559)) (node (lf 6128982939130169364) (lf 16797526452262) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33354359) (lf 5992633124538388) (lf 33354359) (lf 33354359)) (lf 27700010012)))) (node (node (node (node (lf 99979) (lf 14590448019486) (lf 99979) (lf 99979)) (node (lf 7664330277) (lf 13765126950942) (lf 7664330277) (lf 7664330277)) (node (lf 114393) (lf 17622161227818) (lf 114393) (lf 114393)) (node (lf 6777925770117427256) (lf 6626913899537428) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 72205) (lf 13764315330584) (lf 72205) (lf 72205)) (node (lf 50166443) (lf 27405621294) (lf 50166443) (lf 50166443)) (node (lf 32815645) (lf 5216926054750216) (lf 32815645) (lf 32815645)) (node (lf 17347443321) (lf 8597928093448228) (lf 17347443321) (lf 17347443321))) (node (node (lf 48049811) (lf 14176638508056) (lf 48049811) (lf 48049811)) (node (lf 8036632798268098) (lf 8954176305952852) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64868007) (lf 8177086256685064) (lf 64868007) (lf 64868007)) (node (lf 197939) (lf 8386960103603242) (lf 197939) (lf 197939))) (node (node (lf 7394316839) (lf 26868748316) (lf 7394316839) (lf 7394316839)) (node (lf 8318658068976836) (lf 15352397864974) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 33872465) (lf 8386818638116876) (lf 33872465) (lf 33872465)) (node (lf 213369) (lf 8317830725410876) (lf 213369) (lf 213369)))) (node (node (node (lf 43324037) (lf 24201947182) (lf 43324037) (lf 43324037)) (node (lf 15719492133) (lf 8881051534403614) (lf 15719492133) (lf 15719492133)) (node (lf 23374409) (lf 31730751544) (lf 23374409) (lf 23374409)) (node (lf 66451179) (lf 8598063384919060) (lf 66451179) (lf 66451179))) (node (node (lf 54345359) (lf 10878103600152) (lf 54345359) (lf 54345359)) (node (lf 17205419922586) (lf 13768079740980) (lf 17205419922586) (lf 17205419922586)) (node (lf 58983) (lf 6624850704607240) (lf 58983) (lf 58983)) (node (lf 201607) (lf 9023439096567844) (lf 201607) (lf 201607))) (node (node (lf 14863981684872) (lf 12390725860380) (lf 14863981684872) (lf 14863981684872)) (node (lf 14114132549) (lf 28355620872) (lf 14114132549) (lf 14114132549)) (node (lf 33347193032) (lf 5850795049756684) (lf 33347193032) (lf 33347193032)) (node (lf 202053) (lf 17616110383154) (lf 202053) (lf 202053))) (node (node (lf 14103629321) (lf 17345794844700) (lf 14103629321) (lf 14103629321)) (node (lf 8389164252632206) (lf 14523743364132) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16808995381) (lf 9023573314296844) (lf 16808995381) (lf 16808995381)) (node (lf 213375) (lf 9023442586228798) (lf 213375) (lf 213375)))) (node (node (node (lf 43855495) (lf 17341778556982) (lf 43855495) (lf 43855495)) (node (lf 16792832788628) (lf 13768073439272) (lf 16792832788628) (lf 16792832788628)) (node (lf 47691) (lf 16797532219452) (lf 47691) (lf 47691)) (node (lf 6849983638762731580) (lf 8174203796737060) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 47003283) (lf 14039194295320) (lf 47003283) (lf 47003283)) (node (lf 17062194719) (lf 14043226085430) (lf 17062194719) (lf 17062194719)) (node (lf 100003) (lf 8174200038640648) (lf 100003) (lf 100003)) (node (lf 199949) (lf 8316453383075878) (lf 199949) (lf 199949))) (node (node (lf 5119330265992800268) (lf 28476198940) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 7614145052117128) (lf 15343538936844) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32823885) (lf 8314800625960972) (lf 32823885) (lf 32823885)) (node (lf 210263) (lf 16243057784888) (lf 210263) (lf 210263))) (node (node (lf 16009741) (lf 17063668109342) (lf 16009741) (lf 16009741)) (node (lf 54894281) (lf 17620549042212) (lf 54894281) (lf 54894281)) (node (lf 33484556981) (lf 8386131711779854) (lf 33484556981) (lf 33484556981)) (node (lf 17343520503832) (lf 9023448223373416) (lf 17343520503832) (lf 17343520503832)))) (node (node (node (lf 52769417) (lf 17070935568468) (lf 52769417) (lf 52769417)) (node (lf 16930540702870) (lf 17482429013032) (lf 16930540702870) (lf 16930540702870)) (node (lf 128723) (lf 17620560576592) (lf 128723) (lf 128723)) (node (lf 8918858818762940) (lf 8386134664569892) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 28635900549) (lf 12527371054104) (lf 28635900549) (lf 28635900549)) (node (lf 101059) (lf 17344184238152) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 15961199505416) (lf 61196965) (lf 61196965)) (node (lf 205089) (lf 6626916852327466) (lf 205089) (lf 205089))) (node (node (lf 20003) (lf 14180391872540) (lf 20003) (lf 20003)) (node (lf 14651005453) (lf 15971275296780) (lf 14651005453) (lf 14651005453)) (node (lf 17074789935) (lf 9018900389843980) (lf 17074789935) (lf 17074789935)) (node (lf 207209) (lf 16248963387448) (lf 207209) (lf 207209))) (node (node (lf 10633247847107598) (lf 7260371382986782) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 32940337813) (lf 29975146538) (lf 32940337813) (lf 32940337813)) (node (lf 66974455) (lf 6696320571557908) (lf 66974455) (lf 66974455)) (lf 51167260))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6857937fc2fe1328411378ca0a2b6464f17f8736193461b17e89e61f886190cdc30a02484a20cd4ddb1cc87122444dd33d48e3d367cd9e3784d03241874933cccf22388d01365c5fe1934d1f3478b09364ca2229c4d8f2888a6d2e5c5fa1868b96361ce823c28f2d0c9c30a0228325360c0ba0d74d7f3d48e1535ec30a0268a160cc4b933608e1d276c9823648ef5167cf0a37f448f2a48a96244440f2a38b090d4c9c20128352270804a306824a13f41df0c28a122d983360068431002c00a10d848d048cf5638a400b00286866778122689830a103832e0048356139808a65584c2167848e2ba9a3227681de12983b26844123002859e048848d103c00a261830a0d684c227699822849a4a0028aea27f86c239899fa68f8c2e271859e123812268984e610346870c285320cb8986262a019167c48e0c283020c199de67c85320cb8986106835914cc012005835e26683a1123c30a0ca9fea0c9412327699822ba9a321a19a4a1f889e667e830a167808a0cb89fe2829a3e6908c2e35e8122684848e103d9f22d7840e2e48e3e3d48f21048d9821f889e667e8caa2e68f2635f8e5a048853135ec986002830a80a459f00299fa0c2859e13084c667c848e684a03e282832e0048355167d95627699820028aea68c868669287e227999fa077848e684a03e0ae8a0a80d859e39a8d823ca8b9a3088c2e68f8b5b28b8a6d077d98269287e201b99f206a840e38f8d7a37481dd1a1c30a284832e0ca801602284a66559a120f283b269099de135ca9a0e8400b0c2800a6928a121359a121298329103c1aa10344d713599de1a199562d6800a6928a120c280160cb4b8f3618e412d6c30a0e88a9a80746870029a4a14bca12134c30a13444d70029a4a284830a0ec9956134c08a0cb400b66e89da66099fa0c28b8e67c800a1339a2614e84d268f89fe2ba832e68c804e02287e265585ee80c44d32e399f267e84ce689853a68484d23288e65134d9fa0de8a1a30b89ce2e399f21339a2614e89da660852e298866e3988b9a3c88d7a38599fa30b89ce27699820de8a1a14b8a6219b8e622e68f323638dda3cb8d863a084d613484ce3be8b021a19a312c0c5fe0268a161914687276998219b8e6267e837a273969e5a585fa182806e1a1867218688363b08d963a78f822c08ac66904b033c18eea28689ce0bf969e2828ade2a08a8e2a6898269199de6768b5a2ca9a363438b021b587613bec9da66086f23be9a3217e806e1864efb68499fa1339a2627699823be9a421cd995601782ba04881e13becb36399c5ee6934e631f787e268c86cf17f809a285864914bd9fa30b89ce1339a262e399f227699820c28efa35f8e663c98b9a1f787e268c85fe0268a1619383361239a1214b9a420ed855a677452f684873665582ba167400b66e89da66099fa2ba9a3217e89e601b87e280e9a3e30ba0422e68c9a0028e1635e8e7618686f22af8ae2690400b67e837a0bf86ce002852d077c122077452f66099fa14b812239881de3638dd9810c37a3c98d7e396852d80dc9da66099560ae8a0a68c87e22dd969a328a036693603b2e399f20c289fe0cb832a022848e684a03a80fe01e655603b2ba9a32276998201b87e227f8b8e67c830a0ca848e0cb808a6559a120aea0322dd969a80de0360ec99dd80dca9a2b68cde106881e4c7603368489e617e99fa6938ca230a8b9a3cb8d863a0861a0f283b21bc9a42677a02f2a68add807c3ca6904b8f0bf89da66099fa06a8b5e132841638f8d7a39d8f222ba9a3217e89e601b87e22e486163088c2e19b8a7a68f49db0c280922769a42282832d276c09267e830a8098436128849612b9a1267c9a4a32a83062d789da0cb898627f9a3e30b8b8e3c88d7a3858e3e80799ba104a02b1308359807c3060de84ca8076027024a0230c28325807c6ce0028415806c35e00983a11d4c84a13f47471d488de1d14e7f3708f3639f5feb0229956005830a2628a0a69083a20ee99dd2bac30a0268a160cb4ae32b8898a2ba5eeb3338ad968dc30202b83d60d15a2f242874165dd9761a29eea30c9f9967ac0aa2868345675c136244597765d9a0a3099a0565dcc3230b9a6565cc83e20e812604b891165ad97265a99760f799e965ac3f20f8996965cd9d665c83e668b4a7f29f93aa2959441676d9da0f69a4619f9a35676d9de19f99d929fca5a29493bd29eca7e2618a791abc9627fa469f1ab869e21c60172a98b0d2aacaaa0e86013160a00f3258c92270600b0a480491b3ca1a0d246c31b388421b0600717f880a283864d800caa22a789117ffc8b209f5ffb22c82817fdced67fccf623ab4ea73ac8f463794d9b3668ea57fbc96219686da1ed87797fac65a1e05fe73238d2d2c5cc8233f4b132c5899a2c4457722d82810a1caae24442730a1884a09c457315d890e15c5fe30cb80160e85fdf2b38ad22705fdb0a582d522ecb2e2c99f49208c7ca20888ba1fa4123660825a67e411b04681222445fd706d8431) (ReplayFast.packedGroup 6 0x860c946860605b259a0597f9c8b6873461b01b8619660c3126604d830c38d81077c49a0774aab0c48aa9668c9667f943330c2833118fc5fe18f464b17f86492dcc7d62dc41c31f681c10cac30a0ca432f0c2832d0d9c30e0d9435f0c3835d0d6c30e0d643570c38355207c7ce20748131f38811206c7ce20646ef18186ed190c5fe190464717f86451dec9621de43a30c483a11dfc9621df477725887751e0c9621e04787258878534dc96634d4d272598d2534bc96634b400b00299a110cc31610c5fd70c59fd515dc23615d42df25a82dd0b4c96a0b442d725a82d534ac96634a4d332598d3184ac5d684a59db0c399d9890c22a09d42e325a82e188fc65a1ef86c988ec6da1d242db25a82d988de13630f6233334874588bc7c21af622b2678a6d889c92231a8bee87a61831f38bc6860605b304a059888c86e09e621f11d8486742621b09e828207aa13d826c96a82662172ad874581dcb8a81d621303f822e7fe60771f2893e165a075883ceb63db620b27f8a7181dccb6075a075881c89e2dea14a880e14231061ff05b8176012614b227893e85261fb1b086be27d8a2a29b61f721a86c987ac88e356a1e987cc5122fc8c3d87bcbee34f8c6a24f85962dfa1eb3d78cb5879cf3e30d61e307ea159841c30a8414c7f31f8c7a27061df1ee873d3a3c8e62438cfd39ccf463a34def39c8ded3ddcf7a2568f7634361db8138c45875cc06874cbb631661cf3018c61872cbb631561c71448bf2311481722a8815203c15201247e71f287e518ac80e833862a2b74697195869582fe0be33c61c30c284b586fcc6228a887186ecbfe31661af0248205362c4b686b84b9003c00e3b38d89812c5e281248172f38815806c96680661b70e399b186cc7ca07187e986bc0920cb61ab21a82753adcee63ad59af69599ae0dc99c53a6cf7a3a661a7320a1a316a8bb633d619f32085aa82a61972568bee86544d70c484d5866c5ba85d61972bd8b52345882f8238f0d138c82e20a84e1864c7ca22081d62e089321fa60cf1f3a0cd80dc7ce80d618f18887453c5cf1a3c5618b212886e31661872528ced812c41a812618318a880d810c96a8105fdb25a9fd9205c7ce251881585ec22e25a82d20a0827a05ba17985fc94a33e617b079a13d85dc33e13861733e18e3b3c68e3985bc3921604f5f30f84f313c8f5d85ae14230f614b1f281ce85241ef07f81ee01261672518cfd858c6da2444eaf24b8ead13ccf623cf44ef13b886e13c615f37a8ee63db4eaf31a8bee1f288822de8ead84acc1684a615b08da15722a827984ac96635aa129854c8e22398579853c7ca852cb7a1fa601b178a019851c0fe7fe4eaf1fa8eae3ad8f623b98f3e3df8f6e30d8d0a2c78cad850dff23cf613f03d80ea012606f25aa06d84ecc6a81f4e4f3de8e4d390ce4239361378238f393afcf7a3af883584ccc0a30489c184bcf863a8cf1a3a8612b31d8d29849cbce2518cf5848c22e83f611f25a85e67f6481707e8815846c8962948c45828c95a170a0a1845c88a1ec8975844ca2e29c610f0468049842cc0631660e7169a0e53bbce5e2608f0a3bb610727f832983fc96a83f6103217886e83fc5ca7f660fb03f8a7183dc90e33d60f311f9d05394cf4639460ef2af9fcd83acc022fe89c1839cc8233d4c8b25985da34a890e0b54c873228c8627060e30218202837c03605560db2598c8e1798d35835c7ce2508815834c7ce20560cf187880d832c7ba1b68741831c9f22b660c31f3880d3b8cee63b860bf252a0bb2a39a3182dca2282cc9f229c4ba72e98bbe27060af106857182ac41a15e60a722d8279828caf6344609f25a85d209182d5815c8b6815609b0a4816e0b44e5739c8e55819e0663ab609781fa0933b4a08f3de8f75822cc06091a08710684f5820c29625a9fda15e823a091843181fc95a2fd85be343607b3d88f5d81dcf6681c87e93acceb232d8f463d94e8b1a68eae3d88e89817c8b681760733d18eb181bc5de0919fd981acf5e819cf623df60633238bfe2598d6e1738d29817c22e09e605b2888d25815c23609e60532e78bae2704dfb3b98df9813cee23b98f49812c23630584f5811cc6a32d604308b9fd980fcbc280ec8a63166037250861e20460330368e173858f52368602b2908a3e21c601f2a98b09806cc8e3058d290d8c30e2908361801c9b226680b60d75feb0218155693c86a1af5a4b27c8a6d690c9f629b5a3327c8add689c8ae21c59fb22d827d67cc1b60804b5b27c8b59139c3161398a2e0d659df2838bd9676ca2e36059bb2888b09660c12a0e8595702582111c5c9120468716055569f35f8e015a5c1563ccc71a1ce89113cbc37266e4f2b49f91360bb93053c9c1b63c8c0860804f0719880493bec5fa1f88615200c8020844ef722888713bac9f629c4e6b025880a08443630308361319c0968014c5731588463194e672a38ad9398c29e0a6804936fcf5636f4e5b2528cf5390cf7a3ce4e3f1758b0938ac9aa2c24e1f)) (q (ReplayFast.packedGroup 6 0x924c47211b9c457a7de7a70e848673c5e9b7a69e7e7aa8c2e7a75e9b9249e9a30a9e6d924cc323099e79923ca0a0ca648b0218211921c01e008a131920c93a05182bd8e6ca263074823341a39a208629b0a5857a15ca29a0b6647f025804991ecd2e34c8c123216477247897591cc5da87f646f24787ae25d646b024881d8e1c8e68e18819919d40a2fc93f1918c0920268811917c9a226b8b0d916c98a2c364570d98c1228e8d35562cac22b19589914c8ca1d7644f2808bd9911e0c2911a0d1912e0d283081b6911c096080644323888e615f4c3f30fa1361da643f1ba804980dc8a280d643b22886c990dc086023881187fe41287f62c315fa2c215c61ff87fa00b90482de0b682428026433022a3b590bc2ea44d642b241873d909c2960b66423212886a1b1641f19a817a1de641b0bb927d905c9aa2f864130a3823a0b5640f2c685ba2bf9c79137c452137640b2b2a3f98cfe33e18464074e28d3e4e3640317282d98ffc23a83f63fb30f84f232f63f70b9925d8fccc8e8408d298fbc6d60c863eb10c85798f9cd4a49963e332085798f7c29a10c63db2db8431898c24289863d723382bd6e1c1d66e182c671f63d32fc8bee4cb4ec73b18c45881cbf28816203220a2021fa63cf26a8add8f2c15e8d9e3660b263c72b28cb98f0cb7e2de95917e0c0923d3ca120cc4ebf2bd9f81310ca523b3467b223a3c119cc7ca19c8eaa3ae9ff23af8d9e3cf826619e8c41377c09636548232fd92011fbe13631146731f288221fba3c60998dde3678ebe3d386718f1c6761a28ebe3ce8c41824cd1682489758f0c882227924d8efca2a28988718eec91a1fa492b1ea89298ddd2522249629850e1421fa60f327da3753e3cf8e8eea0f27a463bb114845a7504f8f7618f8e7da421708589758edca0a0cc63b33588d4a56863af246a1698ead92e32a99398e9e20e81162372df8c6a88d895d8e8cc3e8e7e04e25d639b2fb8bf2482639715e8aaa15c639300583a13e3c44a7aa4e573958f8d8e3c8822de892e85a638b2e08b7e495638721282d53ddc5c6168841a85442173dd8ed1082c21600682098e0cb7a30f637f10b841a2f949832dd89818decaf6345637727c8cf18dcca4a2d5636f31aa0758daca9a378636737d87658d8c11e0e8635f18189118b2cb7e8b2467319c8c418d6cc8634963572128846171a0858d4c29686761af106a19e12e84b606ca1ad8d3c08a0cc634b2a389c18d1cd6e86e63431068c8e15e633f3a18e118ceca0619163370759c758cce14230d632f2e281d61659c713b1cec63d2632b2678bd98c9c6e21d363231428c3d8c7cc8e34d631b19687758c5c2360a063138268f0133bdfde31f8ced8c3c8ca1c1630b03f82718c1c90a1d2630328386498bfc65686562fb05e80498bdc64a28187498bcca5e87162ef32085aa33f62eb3598c768b9cbfe3494b7310b8b7186ac84286a62e32fda259285ca1636562df21b82818b6cea23b762d718287e58b4e08e3a68c6a2bc876a20c87658b3c60a2dda0c18b2c52230f4e8b3a88f86345492b183892a3a287e585ae16a1fa62c702386458b0cb6e7f562bf24b81d22e287e98aec9061d362b703286c58a8cbee8a862b3179a2a98abc02a08062ab3238d2937dcea237d62a731f891186ccb7686c62a32bc87698a7c8ca1da6297227a2958a6cc966606297148a1ed8a4cc6a2fb87698a3c036080628b2a983a1366cd9a3db477380087721bb628719687798a0c6e21d0627f020864189eca022b662771b7891189cc86a1de4f0b0928f0988ce0ce187a23189bcc6a32b4ccf333891189ac2de0b6886e2438d35899c256680624b2468b82892626308e8049897cbee896cc6a25762570a582d1894c15a0694beb1b687752f7cbea2638bdd893c91a3568b7a892c9767fd87e9260cab633c400f0038981887cc1634a621b27e864587ac11e055619b31d8d25865c6d61d75eeb10684ed67ac8ca32e4f7b1b687793d8caf616e8d153d5cc6a8284f533018c5d3d1c65a1ae4f4301e80822044f3718ca0c13c6c0922064f0b08f80493c0c8aa886462b1f386293bcca8e2b74ee7248a1e93b3cd4a8654b972798b953b2cbf68664eaf3528ead344c4828874d0f2a49ee914cc37e67a44170c48531104c306105439b0c184110d1c2fe0d1434f0bf834d0d0c2fe0d043030c08399184c5fa184461717e86151fbc7ca1fb476325587611fac7ca1fa47f31f287f125dc95225d495f2568d0d0b2c95e0b24d0b2568d111dac95a342476725587691d7c9561d7432325587650bec2fa0c84ec73b98ec537acee637a4dab3cd8da939ecf5639e4e073d58e0538ccf1a38c48373d188353b0cf463d04e4b3d18e493a5cf623a548d33de88d138dcf7a38d4e6f39b8f013a1ce6e3a14dcf3b38dcd36ccece36c4e5f3c28e5d375cf0a3754dc73d48dc5260cef226048d33b288d120dcec220d4ec73b18835891ca1a0d2c2fe0d26117254a115833c8a2250a0cd873c22e0b54d172568d15) (ReplayFast.packedGroup 6 0x15e899a5998496066835a993566704783a226694fa82a97ae0d6a57a59b9665597c25a098965d5ebc11e0e8899a262835a95e84d25dc56cf0f298cd53ed6ce53e8a9a0e8802617183555b3d4fa1a1968a04785c698d54fb258896a99294fa04aa562660818226280120cb968953ee64a17b88d623c88ee218883e53e968a2a6855a0e884b212d80169918a020a0a14607e8ade068864a1d0568b5eb96ea5b383c25c254fb23588f2217886220fa65233e968a09e828212584ae98684fa31698be97d97e25d297f262399160de94f95f8e49e8ea833e5fa8b365f863ab259a5c2547568b23588f233ea5f295ca3aa97198be0dd8a129849689994c3122828a9a7f8664b06285ee217883e9928c6259b819a993c86220f8282599a571992c8d604784d623c8cfa0e889ae26a898a0c4855a216886220f8d8a2f5a4360cb84b206680c607b66472808a9a0e88ada00da126081664326a83a198fc11e135663b0c583121604ab32ac89c114cc2fe14c66370d6a63326683a15f3c01e0555683632983e0ed992d599d66606697ce5e2836e5a0577398c97725e9836a5f857730de83865dc66335f3987a0dc978998bc9fe0cb662b022a4b1989c98a0cb566f27f84d1599c19a59983820da966d988d83e0ea971d987ca2e0d6661b27fa61301f832d5ebd7ae0f183be62b56a75a9a6125e266173838db203466135a0838a61e660f2668add5ebd7920f297ad981c2ae0aa96c597ce5f225aa606522a60b0bc9185981c2e60ba9261980d48a97fc2e649865fb28b836597dc96a574942e0ba93295fbc96a5fb913197cc96a97bd1564a782ee4e2566759983765dc55472bc954597aca3a0d6649f259956a5568d4e55855675598d6255757cb0fca49d5c9d7260fb83da5cb57275c983e65f265e702e8355978cafa4dc65df2bc93d9976c3e62c498d1927c96a92765d70b193ed965d1320bb927982ac8f623ca0a95a9d6a60e383825e956a75a9838659958836228caa62057ef96592795abd7ea32a97ed5a2d6ae5a265d302d835d8eae3aa61a65cf02d83555abd6ae32996b9972c0b6649ca2e0d758bf64998be6328c9e62b63ab6208ca662359278ea8ca63289925971d7d65fc8ca65fa54fb258896a52c94fa05793c196fc96225994a696f94b5970e5c23518d3e54265c35458d4e54365bf25889665298afa53f54a72bd8af252965bb0ab98b596dc0a603454d796d93c616d94d596dc5c216e93a596ce5b25cb83f260c65b30f883de5d1569f5a7a59995ec86220fa57996bc35e00c89c196ac0aa0d165a702da5a328e835d967c0aa0d2659b02b83ee0d165970bb92e5964c9622598b11963c26203443472878345962c9622598aa628e8b19961d50e0ba93c195ec27a95ce58695ea5724b0658725aa58649d657b0b9a579961c96a960d3ba0bc915d95fd12e95ec2ea46965774b0927695cc2ee44b656f28e8d8195ac8b63185a2b119846e74f599f66783860e09a29667dd460e3999d39fc0661848e7e052656703080ba1de65632a69981957ca8e28e876e2c3655b1aa8b0170ee55a70e847a73c655b113844a6fd61d335ca1d1955cafe3424763195879a1d865532bea54f1e88321952cbee352876973ecb6610c44eb13a846e1109cf913add1a1159e7106ec1ba13a8431577c7ae57765471e5879e57855df1e887b2577654322989462eca0c194fc60e1ea9f89897cd3e89762a7252a2a594ec6b227e80821924c5327c8a023146537222879a25d412706c81260126533222a52f248897594ac0ba915652709185d20b765231e88af2947876a20a883225da2da1d7651f3e18f8a3a88ee21d7882625d651b22a80f607d8275945c88a1ec8215944cb5e37f464702089fa1ac8645943ca9a2828add942ca5629494e1941c08a05565032948fe5766c33e16e9d9993fc2f245a64fb4a8a4970bc91898fde496521a3f64e16497925929a93dc2f246064f314195cd30fcbee30f64ef44290ba41d908e93aca56144833e76759ff66f9d1672f837666959bf67f836a0e099bd67fd9fe0db9d9d939cf163b764e3251894a36564df2818a0e33c64db29592b152fca5252f64d72a9a36177fc94a2b48cf9733c07a0405adf1de8b0d6a9daa67339dfe0ef9add733c3a60ea9b056a9dcce73d83b26a9649f0b19ce74f891620bc92796bddaf674b83aa6cc5af70ec83a66ad5aef7899aee0ef9cdd6b9c2c629f5aaf6bd9ce66b983ae6ab5ce70eea49d6bddb3a74d83aa78b5abf6af83b20ef9ce56afdaf60e99abd934ddba72f83a676464cf062819e1de64cb005803608164c7004802a08164c379583a675c64bf00f802205564bb92ea4be78e83b26d364bf0ed83ca6ba64bb7c89e220ee9b2992dd10a29490d1921ca0a921832d92cca0a0cb5577434879e43c54bb55d8a5652e5dcf0cf8a5677364af284832992ae0f229b64a735aa4a316985f5927c3c6735649b0ba93f18e7e39e31164970ba82ee454649300d82117a7de9e9249d0211d9bf1))) (q (q (ReplayFast.packedGroup 6 0x3fc8ff60124fdf3f88fde01240e7294a4d9038c0e200080e530ecc3a20a8c4984bcbee2bc8d1684ba3ed976d02a40b8049975d0524158049971c23203c8275970c7be8a165af2958a52465658b0c3a5ad948cd52948492b21f89298b4cd428b4624b223a2497f8c3127f865471e8a545944c4469444f632fd8f6108ec23a0b45a2b11d9a298fcc5e68fc637719ea3758d0c5e28d04f573508f5579dc5ae79d56ef24696ed32fca0e32f657b2889a49941c11e941657301fa0218d4c5de8d462bf221a2bd2dbcb6a26a899e2c38b6e34d4eaf2568ead7e0c4ae7e06183228a181934cc8292dc5aa84964b32bca452342649f2fb895d90fc7821df866a90f63ab84587b23bdcede3c58b551dcc7ce3bd475f1e686561d7412f244812e1dc4f5f2fb8f5e811634712f84b22d98bd5893c29625a8c822528911826c22e0a0a09a84f5eb31b587617a2debe6c387027ac5e7735c8bb633c51034409e7611a847e7465e777af9f5e11c9d3577adebe1119f5d73fcac22b190e5440df0e75e84627d750ab2959fb9426d1024268b7a42a5af7268899229b51032e08b7e4404eb32e28eb16bbc87a24b8b7a3568eb33ac87e9695cf7e81e8cad66bcf7e81ea0455f5d9ae5f5838e0e29d1d66fc99226b95762b658d32ff8d6e95a572f1f0972d633c5fe26d899222a881283081fa2f658bf22da345626de9e716843e7035883218828160ccb0a1e1582b2438cf9608c5a6606c5c617d57ff2be8af242457d76959dea0db9d6d55dd7365f5802226b803e268899200c8a6e0cb83a20d7957616997f25ff8846212981a0ba8fd2400a50266fa4d26698376745581b26880320d7899229b89ae26d89be41da4ee322a4b666f84fe17b9d715ffd73626489a229b97f200c835e0a0823693b82ea3f88fd2400a50214499be74557f317f86025fbc8b21b157eb9089ff955dc9ae00f83a226480220cb9736181860206680fe068818e1de85a65fa95765f857eb0ba8fee1e897e36bd9aed5f5c5fe00880469508d725cd88b65f5886e8748c620848272268899283e57d75cd8d7222d85fe950802201189a2264827a0a0821283ea1c95cdd7365f2c2ee0ba8f91436c31a6ab83c26af45631588911431cc8233e47a743687921e990c5436d0da1e690c15cbc5fe180912303f88b21af4c8b34e89c25c9972e3578d524488c8a27097ca40397d60ba90655f5c5ae17285f55f2e06292985da41397970ba9001448d72e2709726448577b22988115d1c8b61f48602301823621c51233548d5e34e9122322d11e449900a2ff82ea0bc90563ef822e32251235be8d5217f80220119122403a54208482ea0bc90668178fc15cbc9c25cb90a216897264428d3a818911a35091122ed8cf22b7894a869572f2709726442802210d83325cb573f5cf9746747844a7b0574710f843a74e572f34ea0624468d4244485a617d911a10d804600c85c64238b0a0d990ba10c8af65cb973f73f9e761189e895cdcfb60b98ffd5cbd11a4238b0a2bd972e10e844a747572f7b084ca77057273588d4a4468d5644496fb173a4a51bac1721ba87795bbc87a25d4cbf202864932cccb22308cbd5bacac22d356db223a24d5afc12a8a2464f0238a06193568360f83a663254fb0ea96e9314c8f623c94fa314967716c857d599c0120058181314d4fa218883e3149666601972e603818e062819617b96760a096da606983e5ff82620ab89724535667314966617b9682062974a0628962259819e5cf8b122cc97455a0d6820ec97366328196964989a2cc98b55a0c96225996be5c781965be8b122cc9711599d8925ce818a0ec96ed314c15a53e885a217883e5a0966696497960f9972660f98065f2982a5f5977a0ef96da5f88c628748c5228b8ada2b88a7280187361cb86bd5f8cb5a2ca98215f5d83e5ff885e218896a20f8a0a5c8832e31898220248c3209ea3f55f2d4fa5e583e62c8983d599d4fa17b966660356835a094fa23d88f25ecc5ee15f568353e97b2632983e5a083b20e9971e98a97c15ecc8f225988d65ec8cf62ed95675598d5235295555ecd7b2259955a35495695ecc9663508d5e557579760c98b60ec83a60ed97125eca62a647572328b89fe5abc32e004835d599c962259a5d9597c3e663454fb53e965e2a683a2005811e92c96665e598920ef96ed599d65e2a683a2005a4b2047a56259996ae5c883be5af56af597a5922a683a2047801692c96665b383f25ab56cf5c483be5ec56af259896a97582c6258896a9775667964a562258896a5cd98b659996ae0b1a5dd5abc96625aa5d5599c3f20fa98b696297d5597d65e53e85f5597d4fa59996ce53e88f223d857a5f8a57a599883e218827a5fa8312258885e259896a235968a1a1849a33fa5f25fc8b1235d8c5e27fa61a7f8832e597839e00481825ab97365f298b55abe6065ab97ee0cf91395fcd88261a56cf5bb96ce62457eb53ea0a95f8d66653e968a23d88f25ebc49615e566753e88f623c811e0e8a0aa) (ReplayFast.packedGroup 6 0x2f6687f6fd845e7484f471ed8f45728dca27c6846e761687b06c8201a1dc7ce1f58be5a1cc22e895686f2fc851285d686b3058d35a19c7660c888328a7686308b82dd775c5ba0cf9dd5a17c68a184685b7139c5a11f9bf5a15c5a622d8c5a3158c0283ca85321ba14629c617b2518bb2839609b85e828e8264aaf2ab83a198dc4f6306a5c79748281897c9222238bee355a25e0859a563e08b3a9d263bb08d8c0698d4f372ee88a63cd4b7321ea3b9070c29a0704ad73038b711c4c7122b564ef22ca5c508ec28e08e489b6bda4ed19cc89a19c6517354a5158ebc8828eb60839dfa081a13e75a1d06843229a841a12c49aa11cb662f9684335c8bb2842683f28ea01da0ee81215e6837299865e1ae6833296a3a9a0bc5929ff682b2e2a73d5b3d6ce62d68277e0a6be33f68232808be5a07c60617f874da06ccae11a8cb9a05cc6a32e68131f687d610c618f1f0a18d92ccd1620ca4b156bcd5235795ada03cd523579271a02c50e3b26807354926d593cd5e354964da00cd7286967ff2b08cb99fec8a683567ef21ea7ed9fdc7be90567f31b8813954ccb8254c635f1f4a35d9fbcb768ee67eb2948b459f9dcee75f83ba6b167e3248a0459f7c7d62f841c310a81c19f6c6da1df4e833758e81858c96285867d718d88119f4c6da1eda3199f3cc161758d31532c52614594c9777c31e75c5a3f68f9d5e0db9ddd9f2ca528ea67c77fca2d58cce3321fa5a4f693a145843c85608ca10d9f0c66621c67bf163a4819eeca5e1478c453a2caf23a2a1959edc0961af6693247a6919ecc31e7496143223891a2e0a1429bc67af8b689759eac22a07982759e9ca7a7ae67a307387e99e7c01e01082019e6c11a05567972818d9532fc09632f679318393198b7c8468b7678f2bd92e59e2dfde33f6657079a655871ca56871409f22c81f602767879398b519e0d18e057919d9dfc3160c48571859cbce859677b2b0a3f99dde41e3986773147a1ed9dbc50a8fe676b08da145876c9762958bf2144a1d985dc22616da1759d9ca06280a0c18c8cb7e8c8676302182059d7e28a15c675b2818ad93dec7ba3de6757142851e53367532668ad99d3c2260b2674b3b08c35819e25e819a14d9d1cac27d766eb2b0a6ea845674326c8ad99cfc5929c44eb324b8eb19cec31e74267371f0861e1d067333db8ee2845672f35d85f59cac0b20126383220a3819c9c0f609c62f3225a2f19c8c0560be671f4df93461839359995c29a99562f78bd874107cc1f209c6627022811e98983a118ccbd218c881d9c6c6da1ee87499bae6ea3b5671721a82819c4cac232c409f18b8f4290da46202762ff0e885851e3c78e8bf614f24ba14d03bc61e2288f0603b86bd9c3cf663b0a6f1536ca5629494d99c2c9228e8c88e8e859df20499de83467073c58f691a4ca522258ec21a4883284666f3147a6f1537ca52537466308c86619bbe6ee24467039bda3c256745e330585e28c7463f281863d9bfc33e55666fb19687be97766f710da3c22e0962d9bcca5630e66ef32399d615f86ef2ab86ed7cbdf2e1c09b31549cb7e2de95253c1c6023c166eb81e8cb1565cb7e56562cf1708ecd312cdbe36946933b08e72312a2ce1a44eb30748eb180cc53202aa0318d1c4be280a3459b9cb7a32d66e33048d359b7dfd61605f8b1e5815e7e24df71e5815e0b28df67e2632b261a3299b6dec611e9d2170edc3a7429e6a1159c4d9b5c99226d8bd99b4c9922688a69565cb7a5655833268860226b860660c66cf26589a629b66cb144957185ac88285a4a170268a15816e05a92a66c7262899a29b66c302483312d5cac62d546b71ad8a799afc0928ed47ef2fb87ee92766bb26589b22b747ef29587ed6f9c3560d680be80a47730629f7e0b19be5198c6621dc63cf263a3cd899c5c216f9535661d98689954df29594dd52fca5652f621b1a9a2199adc1b615e614f220a14d2b5ca062a58ad59acc98a26a8bd9722d986986825a7225a5731a9a55887c5d688766af26289aa2f566ab7bf9d1a0e29a01661c25a09899859a2e68a478851e46966a7283808e36544eb13a9c56701843e7105a57695a25d9a8c83e244669f2808a06207669b26389aa2b562678999c559a5dc5e0959a099a4c6d61e48afe9a3e51e34564771e4a4758bec1728be62372fba2359a2c52214994c1902cb7e902668717399a19a0cf5a823a1396bbc25a6bb667f0c79d411d4c8461d4667b17385f599dc5ce8aa6673176817e0b6666f31a8215377ca06377641719686e98c8cbf28c859d72598c8e675857d7eac98a905462b33f88a218a5f8b2bea3ed720dfaa72087e27e2630f230a30d99acb7e2af8cb113cc4f232b666704780496eedbd66e783a66ee666318087d221c624322a81ea890665f692a65b27ca60d995c422070664f20e885609d41c308a81c1992c83a2158279888c846888664708c80c598dc3160c384f997ddf1a71787e27bb65f319880c55fcc0fe6bd97f1977c6ca1af89fa36564db)) (q (ReplayFast.packedGroup 6 0x4b94b6b146a739114deca750836a77242b74b98c260ad8a5652a42b7a5a84262dd85ea17b845254d8bf24b98b6a0aa82b6166858e880955a54aa4d25524b6b7b28ca67ae4453175955e08da96a30885ee8518a7a3529f09109cb6a109845217a85ca42293e12dac5ee74f8c56555842617a8a0a8168b6a139605b33c955a8169eca7c68caa7c4605b33c955a34fa859422d08a362832e125807e81666dba5b92e5816d2e609ca96d74fc42627f845217a908a9868d8a12592e609c8c2747285ca0b993e1109cc262da8c2617a85ee1098c5655584e71398c3230a9f51139df6a30b9f55109cc2611485ea12d85ee13984267509dca0da94a9109c45217a84b61398c2610985ee52a9d3e0daa05a7715d3f11485ea12d84e6309842617b9d3e816cc2a555a06255794aaa15908a350955a9b68cf283ca059a15c3820dd9cad9b6e8560da99b69b69dc1a15d99a74ea6db0688b32328605b2888a8e3224ca376d836a74b4c9f3509559309cca217a85ee7b19eca3099eba11484b61399d96742842612f81b63278ca65554c9f3279ec63099eba27ca05a423908a9b69fde300a03aa2194aa081836e01e99f59b6d2e654f8ade0518a8e6c39ec20678b327ad605b5568ada3558d422a48a8e555a2e65574c9f3279ec5329cc223528d568164ca311485ea12d85ee329a6da328955aa159556352a85b173955da15c5eea154c272928c2631595559b6dd260e9855a7874ca711485ea12d8ca6748605b556955e7a6cc768164ca70e9855a786445317a952a114a97a3299e9a344e85a344a6d97a6e95a555a98654a4ca7a56955654aa98617a952aa56955617ba48e3294453a56955654a85ea17b8452a5d91ca1488ca6841a6bea599e9a7b1845e713697754aa976329a98714794a9a5de6be95c8271329ccf25568ca62df9f0d114d52a17a9e7aa5d845211aa98311f9cf1a5fc45279e697754a85ea79aa97da56c5ee315952a17aa966841a976a5fa95aa5e9e6b79a844611c9cf579add0a1169e69a56c5eaa569c4da5fc5ea54aa97671c9e7aa5ec426a57697768a8d127b14b6b17ba96a5558b6a556a8574b985caa15a9734f8a96f0b991c9a5ac5c654d851252a4b6b16692e5109cb6a109952aa59c58e4b94b6b2da95562d9899ea5985c610995361429529a59d55617a85ee7b29ec63099eba6928c9f33c9ebe32795592dacb662da85ee31688ae315899e2638a71a58c8ae29c4ca72df9ec63299f19a57c5c67f5695ba5691ca815953614094a9a56c51a52a58bf95a89f662f69573a6a08e86588321da69533548bee813694f30184f5a52c23613d67ff24f859a9ff6947164851e7b169431a184b5a4fc5c6a4ec5a217d693735ca1c9a4ce05615d807a08463cb2618a2e2f98c5d85dc50285d5ddb195a3c9049c1260b758d76359be6776692f17a85f27b765572bf86d6947a555a18e27627040b302ca861821cc06821692b030835da49e8663b44c7f33d8c563168a2631f692335ca91f7a49d4210f9ec903cc23203c9ff9a46df62750a9170eb9e35a44cbbe7a3c9f23155d0331a8d421da5c479a7881e8348736228a2c52acc7d21f588fa23f8ab12e6c9e62e65abf27e86495a7c6f61a08611361c73680b4b9b1f88efa3618b99120c3620d980be21c447b5a782f9113c44e11e9abe11f844a711444f7a3844e74f845e73d444f11384827405e8f6fc9bfa1149c0d6afc47a70f845a71c447b121847a1159e8d6abdaae6af83ca0ed9aa1a43c9ea121806a0be4e2f05a8dce38b690b27582f9104c4ca10469070da82f9a40c8b23c1804a03c86bda30d50aa3091aa0bc92c52dcc1c62dc68c3a30a1224ef68ff176a4a592ce08e3a68af2a1982c692c628303f88b2250861e80d87c202786be07a8f06053a2812e5cb5e2e55c4b712846e1159e7d712dc5e10f9c49076c1aa07668fba3ea8fe704844e74168ff11e844a71268fb7509c761159e91a3dda221a29f35a3cc49e7f568ef39e8ac618468eb1b9878593bc01200a821293b4e8b1e58e8984bc79684b68e735595d1a38caf2a1968df246891e2499351a35cd62a3568db4f08abe4eb68d73579515a34cd5a3539399a33c2ea4e968cb97682ea3f7670b356a70930ed056409902e413850a30e639f24e893e5844c47223a39d30ec88e2488d5a25d8eda3b08c4630e8b7e91968c3a3092c5a31caf6775670b2dfa709a30c2ea542441335f8dd2967897e10468bf220888e56440b302c82d5813c88e294a1168138c35049c8b602cc28209e80b201e8125a2ec9fe0cc68b70cf94c133ac7da1f38211333ccea33368b32538911a2bcd3635d68ab12ba6c1a29c0a6a28c052036689f2748532a26c61239e8e1994ac5e60a58c8e259a6ed915c296323a0da5af857d5ebc4a25eb42e3915a52a09082e179ee89a7409e8e1189e79a26e89a74f843e7b1689b10e844a74868673a6a08ea19689717485f5a24c33e0ff688f2a68a9215f688b28ea28a009835da21c8b631668832f9977a) (ReplayFast.packedGroup 6 0x7408f8a3b882f28458f965cb9031a91d0663f28faa17f802226b80462689056748a54235c894aa008b0640982122bc81d672750f317f802201188a6250a0c243ca9fb25097793efc9b626f899226b89a23224fa33ea860626b87d2268a24e4008b1a3e8a122a7e82f23ef8d463f069fb4028d464034fa381b86061f4a24ea7e8fa284882f23e74fa318187d2893a06ea7e8fa2848aa453e8cfa28489f6f0bc8f993e8cbf664385ba2bf875e0bca1223e885ca1e887c27db69fb6438022011803e00c900a1e8900e3f78fd68488bf631a85baa7e8f915e5cfe6224972e3e450032ffa45e8364fbb5e5904e400910a0bca1223ee57975e59109900c2969006a4b351a865a91c2f23f06a432de90f9a8ac8a225185fe0088046204a8ca830506f2948a5641b655744490e69559125a85cd4aa8a478f91ba2da1e369831d3819e1cf68cb2f38201879dd7e6de83aa797583f0eb983d633c9426334cb732da07a8795aaf0d99aada1fd5764115e9f0bb8fc9115c4567a78446116a87d6f2d5764445bbf5cd90456eac2f23f25aaf6ef9bca1329ba9436d0da6ab635f79ea35ea609e698d7de7a11a9e69748c5fe008804600f8032410a542975590f7488ffe24f89328d750d7008804600f8032a3250cb17f90ca95090d55d1c9a226482365d1a14641d8a724348a5a6435d232489d21a7dc5fe00889ae26889929508d722b79e76a85a22209ca0fa95a5d23249891a748635f17f911295090f9748c5fe008804600f8032936a54240250f32f082013fbcc823fb503b2f098993fbc96a0a5a35d3eacfee43c82ea0bc903a8488fa9626c8aaa7d44577a7989a11084567486a3f26880320d76a3b17585f5998cc0625a82469986a3723f88f221c6a3336084fda8bdaaa6b883ae6c7582b2399829a8acd625446a27251a0c1a88c5a62b86a1f28089c1a86c48e83150ff02484a280849cf11c90fd104c9ce1a2841187ddffa22ca1f5a12ca12a1267ef024832d88dc1c69fb61c334fa235855c1fa8554d8b8708d89a85c0460846a130bf8a1e27667b3140a7b165fea12713826265f6a13096825667d6a0f0959a21a82e3960e8aa0726a8431a7fca56a7f6a031448c45a7fc7a23115a8f0ab82aa6a364a3172a4a1a7ec892085654b1e88af222f645316ea691303c6561e78af2914a54910bcc0e10b84f5a7dc1fa206675fa4c842aa5363af2e08bf2142a3ad8d0c5a217385e28d0841a0a7a75da67c1faa6760df021a0de08169f30738ead883c5a288369d3a74a27e09c69ef2118d25918e4623d35bc77679bc60f59e110a1c28616169df24ba9dda3ccb66a3c44a7129a4ada02c222a024e5b31e8e5a8f369eb16ba895a79cd3a608647f03fa14603c827208aa47da78c5ea929685f016a85d776c79e77669df21f87e9a76e85666d69d71f08749a74c0961904d330d6a5ea28f8d31a73c35a97a8c1286669cb0d6a5e60d589a2004a009a71e48e92b8cf191ae4ae91aa021a70ca8e89e69bf36a80d1886c726886471702387158b1c9fa8b169bb04483e61d68e2f38b8301a6dc8aa8304efb1a2805a2b1a89d104c06e3be41ab06a8411a6cc0aa286837e0d241e31f881e1a3bc0dea3b8da5a6bc0828ce4e8326a8be5078ce8207869ab1298f4da69caea206646b026a469a49cc0622d9fe63ba8c598f1cc1613f48bfa4996ed1d8cd4e223879a22f87623a68ea23b48f8625d88c292748bf2238bee23288be08544e339484e18a7c93e166a3c51d7e5362bf8ed23a6a08e8a7875d86ec8ae86e69a32ffa2a9a0ec94aa008c8289385a6172a8399e8c9329e8699f2f0a7f907bc1ee834699b2518911a65c57215f829a73e6993a238add955c91e1e4a555a63c5ee78d40efa62890a23987c280da7368a081b2a1e814e03b81eda62c90a23987c218981521d041871b69fee196874206186bda61c8ae1b268ab1db8b11a20ca12a2a8572910849a2d98d7aa2046a321c86a20a0697b0c5830e13b69774b392a617085ba49da06e4ab696f3548d42543685f274a85da5ac29632385e615f6967216884221a884e8ef86a229c695ba569cba0df9a3da56c31a0e29a3d9b8c35a97aa6e1a50c942187873da16df6678d83da772616b2e0a169a11cc0622d9fe631689f6a11675308a81e682967232e0852285a620f10685c67baa94215c55e788395e59abc3160c48585934e20e50255e7579940d429d09a429620f88394922e29479883cb7e2e0947d880c68a39f55e72de9401536d4daa308a5a579610f1c08e7d822c9869d4511f9aba27943fc9ea9c850a743f90a62e2911d54ccb7a2df9401549d52654c9551816c22a8435d3f2bd8afa51c45df177a089289ca268ef869e19288a629e5a2729c8a6e3019a2522edd3e22e9f3a2c79f3d74fdf427d38b3a7d6508b06282d1309c8a62518c7d109e20e85342b717a84260ad9556171908a5569536173955e16c8c25422d4aa54d8bb62eb952a0ca92e6329c5020c7858e7424c2731a8d428b88f7e81ea7fe)))) (q (q (q (ReplayFast.packedGroup 6 0xd4462b251862916ac5aa86b5093220a331421c8969ee5083358a7c941dc89e8b2506f0a799d5411cd3e6955033352a12d403cd5699a5003351a7e13fbc9429cd44a312880920804b532d4a4e65bb4fe73008a2e95a4ad73248ad53f0c4a6a694fb77ef9d7e0e29a5d3eac08e193873690ea3393e9c31e6659d160df9ca93e7d2ee55682f24744f9b250a7d53e5de721369ed13b7cd6e29b4e9f1369cf13a0c96a24488560b54d9f2628e81345c312005803e04aa009322cbf69454b1b6a19a961119a8126fc81a25349573018d7522fdb627eb83c6759489b53092aa0bc919120cd30e4c18d464c4479b09685291d7d2aa0cf92f51a5c98e88a4673172817e909439b084804a08c8f01064c6960e688be064879a3ea89ae2688b1a3088d7626889925ff97f229b875d064c8be19c81921a58c2226880320ba8832428a04a226483319c81920ba82c23ea89ae00f89a200c84360608b0e42385e20578afa20c479b0e6869634e879a917a68522fd736064479b1e68d5a35391251e6d11234f91191e4ea42444475f41b9fc119ccffe0e6900a19c8fea3ea81921a585fe2238d5a1e4a4763b78f165cd875e85180fe9089cfe8dc475f3568fea223a4763b48e9a1d789bd19cc1925cd839a4028ffe1a581923088faa00889b6011803e26480326338bd69368b7a5cb8fe61e686721d7c15e3f54673308a5029b49fa60659be10e6d57606442673918399064c1923458fb63ff875e09988be43e81ce00880460818faa26b89a2172a8fe446a06e42ea40e42342670648ffe3458fb61d786963ea89564448c8a43e81ce2dea14a3ae8d9e22785fe180a06e83f90ba212821a2fc851688186720998a4a8ad90d1322c696345875e3088c89226c36622647a77f487a67e54d17848875d303ce9e3e08c0d064c75e84881911dae0c212b8811195c496126881d064c5ca909815a84081921da86963088c8a34586563e6909a3e58faa26b89a28ac8b1a5ff9fd13e6c5ca16885f606485ca1a58c22909815a32286568408f971a58c2226b89a235d8b0e8c746571da8faa18187d2893a8fea3797fe1954d1726d89922f58fee335a4a1322c29683f884a17285fe26b803e22f8c3a1688c89064c696172a42683f884a0648c226bd419317f86021ae81921b14c8b3458f9632288113e5c5a2127a395345c5a217f89ae00fa0c2322c3a29104c3b17f802201182029b5881926fcfe67ac8fe922fc9463fb47a71f89c9d195c69622386561e9a7ad20aced225d476720aa0d9195cfaa1e9a3ee1d98656430482b21ba11d1dac6963538d5a34e876a92891251dacd3a8fc475f1d78f966ea90451d7c75e3ea90461e886965c9876a20a90662bc888e3f289269e1897520ac76a2238022011803e00ca01a9768bf23f2892625d8eda3b096fa20a475f1d78fc920ad0562238c2217f8c3a30d8b762de989a410475f1a58c221d78d763ea90461e889ae5c9888e24989763b68ec22688b0e008804600f8032178a5da87190151d7cfaa41187a226b86965c9888e24989763b4a08e3a689a20bc8f965be90662c18af230390325cb875d1daca56405475f40d8fca26b89922b7a4be2b181466dc46971a58fba1d7a062446475f1a5875e41197361a5875e4118ffe0a2876a31a8d063ea89ae268882a34e8b062bc88be42e822616f8fa23e28dfa0b2815e42348bf1a597463ee482b1da86961d7882a411483326d8046268803242e84326ab482b3418faa26b89b626f89a22648b0666f8c8a2bc8ac27f2476b1a5875e6f290451d7c6963ee8faa26b89a200c8296172a062827911a42e908e2c683662bf9dd641d46973ee8696403875e34582963ea86d626b89b626f89a22649002322a12217282da3f090920568892954a2da91b475f3ee86964038d163ea8fbe1e4891e1b5876a1d78bf62bca68d1d7c75e81b90811dac5b21d78792247a4268108f9a056889225da8e23b4475f1e4891e2bf876a31a882a9a4875e16c85ba909815aa1988be3b490ca91d88ae224a6628108f9d20ac792247882a20c89768b6a195345cfaa748a06e42c900242190ea2bf85ba2fd90e66438d163e18f8a3a88ee225d882622487663e9815aa1c50e734e8d4692890e5748c7a23ea590f24588c22488fee955500f1a58fba643900e0ba8fe9403cfba1a5a0626439d220ba900d748cfaa3f795760ba9009643cfaa17f802226b89b601189be268899240d8c8a8188b064198fde2bc9056748a542a7d8d723e58fca08181ce72757cb03f86c55e5cd7217d476b24786d6947a9561da8ed220a89753f7c91e1b58c6a94846971a58fb93e8caf22fd87691a5cfde1a5823630185c6a8f84fd1a5d7ca3e88fbe6438fde3ea8fca5e5972e15d90320329016222879a94d8eda39c8a5a1a557970bc8f953f7e0623ef8faa008804600f8032643aa46a9387a24038fde16f8bf6a948c6a085888a5e56a5355d9009a93c2eaa91d90e8188fbe3e88faa008804600f80323f290669768bf6a918af2) (ReplayFast.packedGroup 6 0x384c9f63184e0f0cf9d95375cdd676e4e0b074914d380c3d60f99dc137fe84e2b84dd70e29cad374c20a8cd44ab12a9a2a63d4d1f214885613d4cdb52d85be4e749eb339a27925fe34633484bd1f4c7d2641497b5db99221f898e51f4d92230b987d1e6ccaa644463f2a38a023348ad9017c062017974d020c7ce213883a9e5863e02086c912ac6fa643427f0a08529083c85620e828102dc282083400302d96720009776215883a12a9f825d684a614b98025b582ba5fe827e097879a44b44ab02d98361f480025dd809260d9672213885220e8aea0cb98125fe89fe6078c5e1b18c2e0e384a91f4d7fa02d975a215883a09f80b659c825e00097761f38aea60487e2468879b0dd838e5f1972260740b75fe80025dd88fe21488da20e80b67e09836984a61a43f8986282981e317980233f982630b8caa545837a97497c502dd75a5fe80025dd807e1f3885220ea6129868aea284981e604983631787e230b95060de80b65f1452b1f387da081404f288804d000c0025fe433b27e86bd02dc7d21f6830e02d804a24088fa066818e04e42fb1a297f1013c7d61f489f28d2400301380025f1830e1f587d214a982e28ea5a659c80560e0833a2a389c227189f228082fa60798363828c2e397826214d433b0ce9baa60046ab2a38b0d14ac52a0ce890223f97b114ac52a2bb80025f188fa213885620e86aa676a5ca5ca878659c82820e082629e046ab1e6983914ac84e23e8aee14a8786065877514ac52a27a96720e086aa14a897a2bb88fe214897d27ac52a25e8aee00097c623f88529748a2e60783861aa897f17b8d3525ecaee00097c623f885220e983a349897a9748a2e6078c620e18c32546497b2bb88fe2148d2659c83821aad4fe2be94b514acaee00097c623e884e14a980a17b983a1aa8786676879b2ca981d1aac52a60285ca14a980a3419d3e17b983a190cd520ad452b0ce890223f96750cec5a20ce44ab1a294e50cec33a5d6825a0cea64a00097c612a967202d804e4648386649981d12ac33a5d6804e215883a0328382097827e464433b1f3820a215883a1f68212076c07a0a0404f10d846211b8472600975a60d811601396d5045c08633a404f013806b33999d5013c3c66094003000804e118843e600853a5fd404f0da87ce0138e0e36c806a27b89e227a89d6604982660d981e193a53a5b5967201880aa03680d219b825e32f975901ac04e3838db201a981201c81da5b584aa13297f60c5852a045833914ac1da5b5819a013806a60480725ca80ae3838db259c836a96344ab07696d60138e0a397836a1f387da1e6852a5d6824e9d841db000804e3808dd201a981201c86423828dd60ef98021aa983614e97f612a975a09682a607644ab01e84aa33a46ab600853a94497f5190c04e01a981201c8e0e36c833b0da897a59c406b01a96d60ce83be600434323e87ce23686410cece0e36c806a5b5834200087ce0ce897e59ca53a1aaa27e607864a1c8898626298262cd983a2c78d1e60b497f018836a25ec0aa963433b01a96d6018836a0ce8343020809659c975a02a9aad0ced8163848e6e3838db223e87ce236833a6078a1a0d0866e190e2f619043432988b422ce8b2e30b983a609982e60d8cdaa70433b1f3a53a6af967219b80aa036406b3848e6e3838db20da87ce023833a605806a607a53a6af967219b805602a8262037433b02387ce8868726607a6a61908a1a60d866e30b8a6101ac7ce1938b3a609404f013a906015806259c819a5b5404f1f3804d000c7ce000804f27b89e227a89d6604982660d981e19396d60ef98023398ae2434911e1c8982e31398162cc9839000c0023888e5e3868e0621488560ce84fe25f980a133836a1f387daa41804e01a975a14a824e081400321488560ce84fe25f980a133836a1f383423748e02000a2460d2981e25ea90601c8056604a53a59c40030da87ce00080aaa41a90a59c89ee607a53a604497f10d843ea0497f50d0d80a133836a25f834296783ea59c818e5ca497f6f2980225f9be237f97f56f8c852215833a13f87d61f685a210c5bcb24088fe162857d045c0761f487da045a7296eac3c20e998256d8d76209796856bdc83a9a85aaf0db805611b825e985a9056a0c9421d25a571ea8c4168ac70263759d7280a87566fc9862628b09643c6fe6394d232198d221dd501f4079b567e386fe7e4501f4079fae1be9b79407c6f61c09b61344cd124079a2a6fe847271c583360c9e6a79e58bf70d99ee0979e1d60ce97e8d7508f27d8be1407cd1268a846211a9c0d158c5661584fd706d82052e6cb9a407908e0ba8fd52e6d08e064817e17282de3f5822e7db406f01b8b995ffc5e691557f3016a89d5d1cc6a8975737358a04d5cbcd628505727014a5b55a7cd4a8a8512708da3c543ac9de5a750e72ff98bd273c38227350d32a3a0c5432c8869e850c334fa29142ec9268e750b335ca179426d83206446ef04d86ed2abc1362ab4f372508f350d4e97a)) (q (ReplayFast.packedGroup 6 0x3ca5e031f3a99977ed14a4a482ee4dd5deb74f94760b9924d74fc2f245ec2ea45e5d2393e82ea7125cffa5c92e53a9c1d68648ea69ef5cf33549305728d3a20ba94c1727c02a0048211714c2e64995c4b0bb9159708c19287f5bf7024a7256f8c8aa6ba5bcb80890fe9c95bab354a46d6e1d4020ba95914fed3fa0ba958565ed97a095825a673597b65e82627095aeb2518d7a918aa256afc9462075ab36ac9c26786845e77e5ab36ac9c321109e016acc4761119c216abe46283059bb2a399b95a5c01a06f96955b5dc4a5b59c1168acc0613f59d71469d2563ec1ca63e59af005a4915dfc4465df4487728848611c847670444877178486749592b35492e5644deda7148486743590f27f833563ec51a6fd58f7284a34d63ce18aa5358ef2fc973563ae0621738a6e3638c128c758e335ba9a15f7ca2e97497dd449c5d644958dfa7b9be561ce35608d9eea106a6355f7c23615d9ffa29e57db07e82715f2c29615f579f0a99b515e6ea16a30570f4b28d424b34e2b2678e295bdcc6a66ba49d5b2c5728f6857d5add4aa4ee85c2544551b142a8c1464d3a246482e64aa4bff2ff8d29535cd5e547549f527950a354a8d69299519527ea16929a8d6355950d336d4d6336949d5acc942229a0c1049c22e049a1cd5aac50a87b56a307587e95a3c6ea4ae55eba3392ad465c9428c94edf22ca23d0ceca7a22c80fe851a2de21a8d362888ede262833a1ef8b0d451c5c681285a29cb50df1b6a1dd30fcbee223a3a22308c3d2d1dd0220b8b4541bcc8e1614fd710f84467614e1721988465f24d970828fd612d46270e88aae0a7891114ac86e21181a20a04493124852a73683ba6ac452b0f183ae6ba44936d39d4a0ea9e3909fea2e0ee83c673441730469fe904ad06e0e84083172a939017c9de0198611013c8720628172017804e2ba96c9013c12a09f818a0639652065801e02596c20958492013970602096f62ce96fd020c9e267696d202a9aae5b8404f0138081124c18a063965202596c209588da00781965bd88fa1d2862601396fe1a3838a465404f958800201599da01396d25c380aa0db83da0348e1696a427f062818e594805606588fa236834257a866e1b2874a676a5625b4800202a836e0368da23698e0614a96c2a43971609f83a65b9427f01a96e210d849206a96dd04ac18e0a0405f05c8872063812a017809609f405f0638aeaa8d8276236818a06588fa1d2a562000818e01799da1b28d965ac90de0ea979e5a3825645150df63c82560a9914e1ec913d017c8da062819623e874a9588002063805e365c3aa598405f236818a06588fa1d2a5620008a0606390de2a3805e0d086ca2888b0a2888ede3658d29017c05e958800204386f2007862601396a202a96aa5acc3aa5d356ab09582a6453913e05287b2370a95aa6f56a35d597da5f782560a991471a3913d437cbea43783aa5a8974e095914e1e891455a8c3aa5a3569b1eb914d5a4d1322be914504ac87204a81715a3c2a65d355eb1f3a5de0d050df0ea979d04ac7ce285819624088fa04aa5629e58a0600080120058ef21dd81820b58d9717a84ab0ea83b25e3412b065818a1f38a16a8d84aa1f38a1604a8d962cf97aa0ea80022cc96be6464d9764a83c65ef412b1f38a1624088fa23685ee17c8e8243696be04a99821dd898a060801236544ab5e783c663d4173062818e065887223e88da1af87426438172637969a43798f21a2968e12a98f65368ac22cd95ea35c98fd5a3e562000966a36097da4c698fa0ea8ef2282979d59ac986983531b0df83da29a50df065818e06288fa23687421af931a43784a94c6c19667697da063969a0a09872098837646650df95880020ea979e996a20905cc872643818a06588fa236874206386be05c969243798ee17c98960a0986e0ab826244f87aa45050df25c90de12aa5622b880020ea83b25e6989616ba48d437d4ea43795e22968b3e2cc98e2639804e63a417306386fa644817219f96a2676931a5ad89724378b3e2cc96aa01396b14c6d66a17b85f25a3968613f967e0ab84ce4c64173063819623e95e2577897205c87765ada28a17c80020ec9685644c68257895de05f94360ba9331643c18a06588fa236874206386be5bd96525bc868264397061bd8b3a2cf8ac25bf971a57a8d7229e590f5bd88fa2b8990e57789721dd971a3bc8d6a66f590f2b8a54657b87765be983b66f8ef160dc94a1d24a6b014a0311a7c9fa1a7887229a88a6192582f250a239609c9fe29b581f2528741605c8ae1af58132828335602e37619e887a221925d5ecd7b245e58030b994255fee92e755843e7a557f777a9e855ddcb7e8fd433b0ce8a795d6d7765d657f3004a2ad5f1cb8a6e157b30ba924d5ddc2e60ba91e15d6d1660bc94055cac2ea40856d774984427414dd737599b559dc0168a34e43390a86d59cc2ee4a055171878f45541c2ee4a454ff0bb929d384c84a384a189539c2e6522511f0ba918539bd30e0ba959d) (ReplayFast.packedGroup 6 0x84894768b4894a5bea80258c962a2fb954a61c9e7a8de95ca8b6cf82394a86e54062d3848947658b954a61c95ca840962a818a2d1840c5b658ba1028b4d6328abcc6a8a8dc7a84e610316885ce166a2d961cc5c661c5c731bc83fa49393768b4a06e17295ca840820a56481ca8c99c72818a2a258c962e1659c6216e954971ce06e1bc83fa71c894a8ab6327493a06e5729592141858a169962e24f8ac219e962a818963231aa82e3d6a08e3d8954919ec67a2fca7028fe61031bc83fa8b4a0fe212a06e572a1024dda32658aa062874963258b8bf631a954a16e9c7a8de63271bc83fa8b4a0fe215a06e57285ca0a5924e3088516020a32258c8d762528c82858961e2bc954a2c485ba7b5632316897ff17282960b6a1025ff62d31bc83fa8b45c7358b9376564859671c62db7ab85125405c7358a9376493820a2f7a70256481ca71c62d34939f8e4dd554f8be9fed549d526553628f3579255868cd525205dcf2528c76868503f354a28d0ffcd5249643fb40f92260ff83f9477c2369d743ff0ff9dce451d37a477a1224a492e29da933a1eca2d24df914694c93023b68b7e3b0a6f24af62d384a93821708c41773d17a0ffd31e0ff937a4b8a1224a485b68b493825be85ce323a2da16885f64afa6e20ce9dcd8b6d37e4de93022f7850a2df9ed98b4c3fe4de8d6222392e28ad8f82894cec287192bd3fdca4a3fcc7c287d43ff4b8a1224a485b63fc8ff681893823548af68ad8f823e18f8a3948e3a3b8a2d24df8922845933a03f87c2851886a60592be91f833e053a2520ff62d381893822fd894aa00930285d92bd8b2c5d663862b73548f615a7caf64f7550727f8a1231752531e1819140fd2260fe925240f82ea5419146848947e5a7947a848953250089269da943a8458ed68ace07a9cf5507848947a171a12a54194828ac987250062b32fb8926897e76a50e8a521ec93b61478c456e1c5c21ec8c41494d03e45ec5c6410c236821a75d40fe12245e903e0ba948284893de32385ce51e942241085a217d93b69b8833a93a504384896fa51f942251e8bf22239252249940254c850a165a77940fd25284882ea508a1224f7a12240fa1da51f503f848894a51e89264f7888e2fd904240f85ba2bda0921e287b21e8943a51888b2061a7f691f517b848a06245e9b86494a1220ba942251f93de876cc6a3d89c7b3dfa07a9ff5b87494894a84885a635ca1a65e7db860ba942216393b61409ec9494e12249495060ba969f51f8d5a51e550735496fa3589639494e1228188d5245ec2ea520482b140a7390fec3fa20a9179477cd3a353a01a4e0517b81b9df93ebcd726084e372bf90c1230c7a2a19482b0fea06e74f43fb20a83fa230480f053880d0fecfae89785a222482ee0bc92924df931e172a426248867205692e24d892be0cf8afa1e889763b48e36a9283fa4e08392a5a4faf897914a24991fa3eb9d3e1728672a7291a248e87a23a8a062602a1da4944ea3471923a2be925a2c49dd5230c82a89788c23a893024df89224c7889277e829617282da19c815a4d887a225d8ed23b6a2d23b093828c88fb381893793a8c2f2230c20a20a922645291de3ec925647e8fae230925a8188bde4948b7e1429c5a74f82a66c8815291c48c33418fb23eb9d3e172a1fe19c81524718b1216e8af65e79c7920ad2268aca25e5be917a5418c82489894aa00980a20a85ca0a582da3a0815a1b486da0bc937a4d88af21e8a2b6a198ea23b48f8625d88c25a762b72bca54d20ac5ca3208296252a802602914a24982da3a0815a1b6923a2bc87a2a1988298acc94a45ea2af1698c82172829615f857a8ff82da73ea56233f62a316985ca320894a35ca2a283955078ad935145ed17a74f950545ed17a452625f897a2ae8ac8d3a8fc925a8adc2f24e062b3351937e0bc92558abe25e34ea4a18a8cb9e820625f354a25d8a4cd5e35896358a3cd5e58f625f748a062582cd628fd544f5be9d214d4d6fa49652274d4960a0ba944e8489225891cef28ba4edf03f8edd489c2f2489623f88fa24674c83ca6ae62470f083c66cd623f6d99d6a0ef9f4981fc5d287f562707da72532be74a30344df31a8bf608985be81f8f7e3e0a07a3948cae32ea81a137554755196262be9569551caf6551623b07d839988ac372765621b6a29c6a0ee9c29881da22750838a7d561ef6d19f62877c3ba78d61cf021807a0695dab0ee9a01681da060df9da986be41e1b6a04d09fc27e785aa2e0ea9d19865de1a922617b320a0e6852c8e616061432fc8c4579fc7ce90da7993f5cfd679f9d0611c9ea984bc2ea4f14fd73f59d261169f193d3e3b63d38cf1836c2e64b0604f0048026055603339885817fecc821605fc323788e604e5fa718086061dd8191108c42238750c716990c57e5c2f20bb92757e3c2e651d4c7b2518c7a2ea8cf57dbca8aa6e5c478389c457acc5c24b45e97170926579ed54a17096315f3c03a5f35e6b6bda0c1786c03600681553cad75a))) (q (q (ReplayFast.packedGroup 6 0x12d523b57595120cf955d21fc87e8db46d31b4877d489cc06a5251fb45284f933bc94a33b51df08c80ea0a051c7252a0c945ee1b212c514b21c914780aa9293bacc5a3ba8c6140fe3a61fa503327ca1113f7cc0608da84613d4f132e296411a6ca5a1a64f0f05f9c213a8c18e9094e53288a45a36345e717982961614e3760aa639137c99e1374c87321a2e52d1ddba2cd9dbd24dc8e60b4491fa2d95711fbc1a21d144df26a8b0d0fec17e3de412f253812d0cec7ae2d343232d38f0e3c48e9a81e99ea0c84223a628e6105dc176088833a84892910cec3fa08881760ce937616996fa4e08d521378d7240c931e4689302a71a7b24af44df088833a4dd96fa4e08d520fe92261eb891e4de888e25d8ed282384de38d931d137c2224dd817608891450cec2224df833a818938231a8d4205d88b60fe92262af89364dd8fde4d8917a4c785be1378bf64c0a51607c8b464ce433b088937e4de8d564b887ee4c7833a4e0a13a3e08e52a1b92bd0cec2221fb931e05d937a4df83fa4898abe1738c8e40f92be0ce8ae229585127bf47ef05d82224de937e0fe92262afa76a61c933a4c08bde2948b7e29e8ae27ee42231fb817684882225be8ea286894820fe914a16992264719422477947a35c979d477e1222239baa3b4a08e8ad93dd471c1761fba12208896fa3a8a1a252083fa4529402489893a17191de51e8bee897514b848922624e82ea61c94225bea1225208bf648987ae86891a24f7969e51e85ba223a0913ecc8b22d1c0fe9be42231fb822205da1220fe922624e8b463ec8ea251f94025088abe165914a818948231a8bf632e8f5a823969e740514b500947e51e95e62238bf29db4fb30fe922605d87ee2d18222848893a171a76a4778fb2323a86a3a88aee51f943a51e8abe1eba116939a7e93a8c2ea1fb4b47088a12224e98720ba947e50893de2af87ae3a894823f78c6a5a78bf616e94629458b4650e8ecf2928edd3a8e06251e8bf24ed8ca7295aa011fbcea205d87ee572914a56496fa58c85a65528ece58a8d72a718ca65404ecf8488ece51d514b05d96fa58c83fa45291a322d8d7279da1d2872966aa44a851452c1768489476552962a3b3e11a8b68f611fbcea216985c65e581768488ea251d96fa0fe922658a96329da94de1fb954a79e8ecd43ecabe1374ea358b822205d8ea281890fa848947658ca2ae57250fb3a8903345e81753a8c1763a883fa40c8bde489962e58a95ca564a3c22af85961429f0ea889ec540fcc8e173922634a85f621ba2de068aa22851819aa7482224075033848822251d962a572a1025524ea33a88fb335d817661c9c7a171a1220fe922617daa223eca76a40c903e51f963657d85c2695503f2f78abe7df9fce170953293450332f79552549a0ed3eccbde71e963e58e959683b4ea305da04a088a33658a41f303d81f11fbc7ae1ea95f119ec5c222785261fb43ff26989b22c3417705d937619e96fa4e08d520ff467b05d93764df83fe3518d5a3ec93810ffc176452937622483fa489a46e3b4a08e0ff931e19e937a818938238dcf624b8467b4c783fa489889291ba2523b643ff81b9dfa05dc17619e924e8a396fa0ff467b05d8d3a088a4a20bc9f8d088c2228a4a06240f42238ce962d05dc176088935249383fa489867a81b8e3647e467b5ec82230bc817608883fa48996fa58c85ca9288d72909a06e19c954a58a815a572961e16e9031088dd3e7e341770fe894e77a81764939256172829625a922690982d619c885648e8fde4968c8e04b876505dc1760bc962d05dc17608290fa77a83fa48982f2172893a56495ca55281ca16585062af867a58aa3268189c6216e963105dd0fa77a83fa253822205d4e372fd91c6914867248e417747e85a217282960fea4260b5817605f88560d5a52a3a891a1088c2f243e924e58b95ca5528222818963216e8bf68968f82394a80a5404223552924e43e95ca088962e1689dea17282960fe894e58a851690982d6215817e540961e94a96323b28e5638d50fb81b9de943dc8de31fc90633d43fb1bc83fa71c8d3a8d190f643e9376846962a22da33a58b894a32085a6431a0e68699dfe2b3959283aa05216395020ca831e74297925e3850286f823657245af16b894a2ed9e762b48c7d8d1dc7234e86f20fe9376493a34658b82e692894758d1c6f20fe9c728cee11a58aa06235096318b4cc562fe8be571edc7a58d8d4a58f611b355962e5be8d4a58c5c7b3558d4258e5c7371c86f20fe937643e90f68b4959271e894a5be8c8216996325528af6846962a22d8d72431a0e677f858e2b3a05283a9f662888c61846d6fa848947679e954a58c828a2fba37a3e08f8a3b08dfa8ce95ca089850a0b2a11a056815e57c9fee587633b5bea12251d9e7a16985c61639eae147950171ec6f20fe937671ca12251d962e552a33a58aa06258c8c6a71e8f558cec6f20fe937671ca2d28cde70258b95929cf8f663b0a6f254063331f080fe87d62d3) (ReplayFast.packedGroup 6 0x3d6a08e77f42b31b582b21698822171a06e21da76a29e887e05d8de652195fa555950a1708a5a7c74de707589322fb8b82942909121fc5a617182369dfa06e32088aa6f8a51a8c580ea063909a398857e2ab9e0262497920c796b521dc6d64978bee21d81769a2953121dc2b232085a6251887e0ac925e16991a69a2a739208c82284888766f881763a9948637995cd3a9e1222fba19257c8eaa509a08e54da2668de487721d95ce8489486379d556695950921de12216988769d5a2666f0487750993ba142a739208cc82169925e47f882257c8176251887621fcd7aa09a4ae6af487749791fe14285a6742831e46942b30ac8876171a72d21dc2b281b86d6441910e0a2887e6f2887521fe76a42e8de605d81d621f903e3a99611379e76a85681c637996425838c6a3dce482857a29d379cbee50fa4823798dee3b08f727e2908550fd61257897b253a48771b582b244181c217c887521fd64221f95f921dc17607589322f7a76a1218fd610a821203d80968c588768db964257f8bee9bd997642441c3171a97a08d88aa07098ce1c18f02250a3160a786e206381a204e99ea0e78dfd443e76a522948650f88969dc93b9441c2b281b86d6497926245f961e411c5c247242b31b59a4e8489f8e41181760ac910e441a72e22a979679e88e22399c2235d9b45708cd7a8d398f6941898e9b788195e5c5ee7b29d426d1847210f9e1a7da9cfa7a4510744386d6693a1227e3910641181760ac98ce9cb870617b9b45443c6d6693a1227e3904605d88aa3f086d6693a1227e390467088175441d0b64419796443504724c81d64118bf657c85be590963256fe06a8b85047574903e57342b31b59a4e8489f8e05195be250a0ca79ea72e16c9bc217b9d420ac831e0f18472543904654255bf58495be5e5960d832c6d6693a1227e3894279e9c2322a85ea17ca2665209d567b79c220da95097e3c6d67e39489693d25e49891fe693961d820c5f2749605b9228271812db0e17c9b25811e1225015f8f521942658785ba4f85f8b2df962d79ec8aa35ea462a6d5ddf2519ddd77fd1ca77ec5ba8b85ddf1698c82172a3fe83fa0822128baa9115a4f16e91c960bc7ba1b6a776858495f3aa8eba8238dee8f5895d5fdc48e7d856178659c99580cac22b19231446cb8a8e292693a4d1668db918537acade2a5a31924ec1b6922477374e9b3e0ea9e311b5ddfa49995a21b5877235c85a6544a9c699f47f33cd8c251dcc6d622d95a20a2964a24f877205d81d62e2a82a3db8dea3ada7be1fca9de585860a58080fe1f09a4d1dcd64a24f86d624e96160518aca2b88e9217c9b7a17a87713a4d6162b2814622d95a26ce8e9235ea34e63d898e541881a5fd8c067f54e935858aca74d831e544493b44691161c1964a2b091168a096024d88f36446955e24e96221e7815e2be832124ec9421f389621ee86da907982e398848d1c1c14e3c0822a08c880d1b5d5a259186d605d8b828649ff23cf9dfd1b5de7a22a89466ba9dde585893a05185a65858ac659195a27e3a76a02795d61429b0e055a7f658887961b587063a48e9a7e2955d777c8aa6ba95a2445a2827e385f25919602294951229e9ddd7e3d6465808a525448a7a0c79d317b1ca7a88f5e7b56896465928b7e9cf8f663b09dff9bc951177ed48e848926577adf827505dcf17c9b3974fe44a911823ea535c7b3d69c738238f55421d5fe421950d708d61e7b7851e5435bc37ab986b17b9ec9383d86a55695d25439be63835a572fd8f62395a17567ac74a06986e284f58d707d8e615ecc8969dc579f51f86bd5e5c5be58756f7148a4f15a7c6daa50563f073817558ec51a14194cd548caf62bc952158dc7b62c456332e2962f24fa04558acb127d9561f2df95f5374cdd205d55f724f96f557cc50a54c55e72fba37a84da1c5572c19205f9099565c94a1d3553f005953d554cc6a9ff48c32bc88c1552c7027d851ef47b860e47c503f2208b7a40f553f1b8a2f554cc932075a169508d42293455277e9a43d38dcc8238d550335c9dcd3f0d0fe3f041ab11081a9179cc8e179405f1c0805d384c86e38450eb01690e9439cd6e439536322a93611a8c8b21a854df267a3c9289c986289548363698d5309cbb2309547f17fa47d51ec296a0e5477218a0591e3c88a1e341ab0dd81a9518c30ea724e5b3968cf150ec0caa5641871ef8185508cc225794eb32218eb1500c1d29c853df71982a66cd53b71988e6107fc1fe3e641c307a81c14e0c962306a7c11e0e2fa1e0537f08ba311494c60218192514dedec278183e66f053778b78c5d333ccce2b8503b3989339191c8b62f081faa67903a09ca222191536307d8f994d4c5728f7857d07bc8a62f081ed191c646317533b1f38f36250a00ea18531f300a0ea803a2754c0e162325a00e83aa7c14b8c62e20652bf54f95be0cf94e94a4c77a0644f973e59da13c6cd7a3c6433b2af8339496cc0680f52571f0a835493e0ce29c448f1238ad945ed17a)) (q (ReplayFast.packedGroup 6 0x7cd4b6b0689f45050da224cf9b464d587aa7d187c61d58b6a0508ac67d88cc22b78ef22a09f660659bde029a02e78d83e638b4cc393789f233042570959c7542ec3867b24f4f6889d42881836e27ca1127724ec7323a6ed383e5626f7476f1dba015330e8f67d54cbb7cd954a6d14caf2ee8af22bd92dd30de54657b87aa5814c0f2c49f66297cc0e2bd8a5d303d6222be955d2eee5e24bc4b970ea9b452dacae24219f61257d1322bd915919ddeca75084520e0a5a6688428f4e28abe4d5425326389aa2b641c324ca14e3aea07237b8f660af88ce9b94077070824e0ac8896326807663298c60a3867608296765fca79e1f78946428825283880861bc880e3d3a87a06d9d427a490c61cd8f327cd8cca01c8b967da467701d82b20709c7619d819aa83467771d82a66d1428f01d88960ac81c209381ca71d967609480860a38201094db46094a6be75083aa32e428f3d381b6a4742537d88cf20f19de901dc8960ac81c20938b6a5688d725668076094959208281ce9a29c4d094ccd23318cde0a390ba35c959a0949586051a68a81242533348d72566a0ce094428f3348cde35c959a83488a2094d57e294a68a9e9407735c959a2fb824e01d959208281ce71a8ac6561894a094813e054828e2dd8b150a3c1ce24c909e42890ca0b9895e50185b287f42533a9a21a35e8aae1d3407735c959a093894601d82522c5824e8388d721ff880a0a3957e067819a87e4253809a68a2eea04901dc94635c959a2fb889e2568cae30395862b19c6a01d9abe83488a255fa2c62949f4901dd8ae62989461f3889e3309e7e9e688a21fd807655f9f326868a5219d825e0948ec5303cd72566889e32b894680d957e2c5828f35c959a29489461f38bee227909e4288b763308c363b08c0e56387ba86ba162203828e0b9940532bccae383958532bc9465668bee80d957e2949ec635e9abe4378b7632b958d383c1462b19b392dac8960ac81c22da8e0d42edc4602187361c6a87a6bdaa25411c202a1ea6b53f0c6de0e84b6b093820a809824e0b99dde2da4e0f07082b2072904617b9c4e718851a5ad4cb76c38bbb74283c67af48970ac8cb6225959e568952a2bd8ac27d99f6266f8e65225c2b232d81c209381ca71d889659d820a63198ca3838202a1ea02206d9d423e3831e2ee88065438ac25fd4897070824e0ac8cb60729c7659d8e0e3f08895383c0860249b4675083c60ea9f6232ec4d678d4cb70708cba0708e0e05d88860b98cb60ac81c20728e0e093820a411d0ba7134e0f07082b209387ce35d88a641182e643c8ae28388e0e5229452441cac23dc4e0f2b8a06e58e8e0e2b09ebd43cc1c20b9904635d88a60ac8f369b090f22dacb6a4ee50f3250824e17ba06e904a446a3ca29942ee06e58e504735d81c207282b20b990462b89c6a421cac22b19611411c8a609390f2a7e8f9a35e9bfa713831e10f9c3e4ee831640fc5ca87f4fc3093a3fe0804f730519b393c6c7461d0890a1234ea76fe9c6a0f19a890acc5a607082b232ec24e568959e31aa7fe3d6a08e3a98cba55c4ea73d8952932ee06e5d6487f250a4450acc5a60ac81c221f817622182e681b8cb7523a36e522487f07082b217c82e681b948e21f88a63f093ba0c799d521de76612344a331a8eb10acc5a607082b2128850660044a30ac84a207085f20729c5e32d82e621d4cb76439f8231542b3070963a0ac81c1297caf255044a307084a2225c6d621fc24e0b9a3f68a594891b5c2e652344a307096f60acc1ca09385f283f886a21285ca909a3fe71784a20808ea20659d260259a0a1af9efa0c79eee1a094e1070c2b247886d68489406070887e17182369da957e54a85c25308a5a7c78a7a5f79a2921fc1c20ac91e284894061b5957221f94c2225959a22d8d7263298c6a719be6114489716f85126f041c30ac91e284885a621f85c608da76a0708c063a941c30ac91e284885a621fa76a55f959a22586d62fb959e31a893e501828a5308a5e32da70285681c20718f72561487f1b582b25678c6a501a2a255c482b95ca0220248271208e4ae3c6a0210acc6d60ac882284888b632e882a30185c608d857641084fe95c819a1f390b2971914a80189862b6968920ac8b620aa4ae95ca1064dd482b20aa26621f8d72a489eca750847211b9f6aa3c9c7521fd03e17b9eae21f9d2940fdeca750887f0c7887d20ad42620a93b932ec2b220886d632e8c0617182369da8ea713f85f2379cfe6a494cbb16988b68489bca21d85f217aa2665209d567b7836a21fc4725338502543a68258b487750993ba0c7850282048230ac86d621f882247f85c681b917e21d817608281d64119c6121dc82247fa06e45f85c630188a6469831e21d95060ca48774119d29208c87605d8dd224c8d72208926121dd0b221d487f0ac86d6169926231a887e47fa06e45f8cba05d96323d6a08e82891c932ec8a681b917e17191a63f0831e17c9046755487f1698877498893e208cac231a8cba) (ReplayFast.packedGroup 6 0xd196221c9da229698b010d1ccc20d19d421bc8daa77295329359e361bc87267cd82fa0f5818a6f74dab0328a3a0d78aea0289f36a3da85e01689d73a18db6036447b0c0847a6d19f622759d4227fa1de2dacaa67f849d70c0962e11edf6259b9d420d1e4d6a4543030c09f5611e83464b780061bca62a2ba87876d19f36a3d810e2da430311e83464b79a227d9966e6d1810e1e19e362a289d6772a85a0488e1a1b9a5a9048c1220c049d70d1847a282832e0249c764b79a2259b9b46014810e00186f2676a1126f7866e0299eca052825e36a8dc11e1c34611e8a0a0cb802259b9b4684192de68880061bca562278a36a6f79dca252a1a629e866e7b28376050434711e9f660019d420d19f561e19bde9588f4d1e1dd420d19f561e19dca0dc847a7d980061bca59a3868dbe39e89d66d1810e0188149275c9d61bc872e1cd9f467cd807237a47877d983467d59d4211e80061e18f4f78d83aa6d1872e0a347870d19f56750847a7d9a5626f7a63e2ab9b46381a5d229087860689f461d690ba4ae4e077d580061bc9a2288181421a3a8f61c89f450d1dd4211e9f6600186f23819dca3d39e36a1683aa6d1872e1cd9f467cd8cc227b80720db80aa1a0a89a0d14f4f001847a7508e067729f661bc8a9a958a0c66f78f4e6d1810e018814a3708b92114a5993d3c006252847a9589bde7d998c6632872e1c69f469f6a24e158875a7ca82c64a34e0727c9f661bc99da8449bde19ba7d206489e278d83aa0f981126d1872e1cd9f467cd875a01c89ee1848e763718ad6330c19a6884ad70298169278cb5a28b830e27c8a9a831a58a987a0522b5447b7d989e211e4b032739dc9278df62278a61a55249e37d89d420f1819a6d1447b7d99f6211e89e278d83ba6d1966e55249e36889f62552868677280061bc966e6d18aea01487460659bde042814a3708b921b9a59911eda227d99f627508b02772954a7d9836e7d883ae78d83c66d1805627880060629bde0fb847a10d811e63198ca7b2847210f846e7da9e9271d89f62d99fd615a856e0c48aae0e88b9a244899a8a989428df4b037d89d427d9954a7d883ae78d83c66d1811e0e889ae266898a0c498c6632a61e105835e3c280c268949cf0de9ec91abc5627ca41672c99f45050c052042a8a63128149001c00605092de00181420669b460439d420599f461ab9f560ea9e363039f36281a02d1abdd420018142066910d059c1a2050c00668881421ab9b462739f4605990ca09549cf00181421ab9b462828ef27d99a222b8a50e59a9e3601b9f56273866e4c696ae7724a17285a12635e49cf05080062828ae259a806e7d58ade2a5a50e78d86ae6d18ef27d99a2263198ca2c087c6a3d81964c687867728842219848292380e6875934101bcc9a882a106609832e2ba866e10d8c222ed80927cd9f6a01b9c751abca0a3bc9f6659b819e7d5828f2cb9f45050c00675081426d1828e43a9f550a3c9ce7d181426d180060438c0e5149f35050c9ce7d18006062828e0509f561b08a063bc9541050dbde7d18006050a0ba7d986ae1d687ae4d3428f2739f4668881420a387ae4cc49cf6889d42001819e6d18cc219b83aa50f9e3628089f29589f6a8819bdea298da638189ce7b24cc3001819e6d19d423d383aa2b89e3680b8cc24ac510f6d190eb27c937538bc3aa78d41672c09f361be86824cc40077d895ee6d181667d18006587910e09540077d881667d194826889632587866e0599f4657b9b467d88006095caea7cd400727f80522778e2e43a80063a1832e36d809209580d558cdf6257b9b460599f461bf81421ec9331059d5ee6d19f620599632750a55a7cd87029848a1233c8ac24d6563357b962f6d183c67d84167688962e05986a75889f55059d5ee6d181966f7810a7d8816619b86a67cd89de84341670659bde58795ee6d19f622c087c67cd87561c0816558bd5ee6d181966f7810a5879a220149f6258b9f561c59f362c0866ea298da636f8ac6052562f57b9b467d892b61c09f361a98b01588c38e7b2561f57b8e0f6d18e0e7d855ef7d8819e7d195ee581d66e52055ef75083ae78d811e8a295e32c99f65552cb1e7d555432cb9f6536acdaa03555332ce9f45520cb3a7d55453281943f75093770eaa02e78d52df282a611443c3ba984a61a78d898a7d599826f790f30428c0d432c10e182866e7d186c238ba1062798ae29978bb67da4e2f1be8e7d383c3c67504deb19f861136eca228824c0f19f86fa2dac9d239f4717272870288046e70dd9ec9043c10e0428e0e78d41670429a220298052050814a3708dba36a8dc605982ee5c99eca0e083767509722772428f1a386827d5a2c67cd4143050819e7d1819a062935663198ca1ea87964cf936697088de241890a1b9828e68c87161b0428f7d88cfa0a341430508b6a1ef81966f793664b98c0e057a3f24a54b6b4d59b467d186fe7d886fa7cd8a0605087964d98ef237a41436d193560508b6a1bf86fa7d8a9ae))))) (q (q (ReplayFast.packedGroup 6 0x2c8cb220688ca298693752c8c47a2c8a0622cdc5ce5274b232d181662eb8ea62cd8b2227f961a2da83ba4cc4b4711e816643694525be943e3d38da91bde612986948111ec47a1bd94d648d81a25148ea62c8961a2cd963636e4b373a98b3658c963a2d1523711e81a21bd94d648d8ea5586ddc27b0837668755ef09c96f548dd0862b18ac235496193a9ddbe68683767af4d8f64a92f11bdc6f633ca9c61268bb6284982a7fe8b6a7f898a65884baf6b39b0e0dd99511bdc166436847a06581a24268daa0c48cf251485f6a85a8c22ed8bb22eb855a5c986f63638b122a9a01e8a2867283a8a2266b963295a8ea611091911bdd5ee0ad447b48d964605998922ba87461bd847a4dd8dea27fa61a8418d920cb8b6a6058092886886686aa03e58f964d629c99a609523733c81666298aea2849f821d186f6984827265f92363549229629c166624d0da37a95432ab8b1280796be55058030caa022262a3915fdc38e0df9d95340c8e234057f3238a2b95ecc8e68c156070639451520ca1231553337639e060dd99d1303ccf22eda9c5059cc0e93593327d89f6606781654cccc0e935819e37a4e2f25290c5303c19e3039f6278d9f460eb96067504c0f066819e0628c0e59b9375303cc0e38b8c4a25c933252094a9349cd2617d579702f9a25535e96e53595113d3e6865af8f4d5d8e01a97a57277a19b060f19cf53d3c5ce3d390315bdd97e5935677935a685593e80e4988d42499564759d964e5918d4259056773528d623559649588d62259d56af6d8986559ddf4a2c89f4d58ec37668556337af8b367ae56232ca8b367d6561f9f398dd2a7caa2175ca3a95ba5ea0d785d630580c234a89062a79add328cca22cf9d3676f836a7af4ca33289eb557bcd5252d543f52a8d5e52c53334cc8b3e50f4aa32888b122c299be2a8a28636455637819ebe0eb9d094ccd332684555757b9556357956157bcd623559559550ca361de553376d9e260f69f41520cb3e0f59e2d514d452a769d95514d4520dba8567425453666836a67d543f74d9dbe0db9a194ddd3767cf8b367ce53772cf8b427d24deb37a9f422c89f3d37acb322cf9f59370cdc237a9eba0da9d314d3dd0a0db9d954ccdd2e0db9db54c6c012261835d3d3c3ea3d34f0b3c29f49496df3a74b838a684446f10f846e70f4deb37a8dc1312cc4a7cf50eb43a910f74c999a0e39d0943ad0ea0e0838668550eb7ae838a67d50d37d39e2a0f99bd1432c51e9ce50bb7889d2a0eb9f2137ac37a0dc9d091bec35a0d58986004832d1bdc6f67cf86fa6ce4dd737a8dd540cdbd669b83c66e54f4f74a9f220f19b2936fc3560d6802698c4d8f3638dbe0f19f5a0fb9bd536acdaa76f4c0f3039dbd3c2dd320eb9e2937acdea0dc837e6664e2f6f58e076e583ae6ed4e036749a1e0f9996d37add32685836e76e4dc376e9cae0e19d951bec6fa7cc4dbf74e83ee6e54dab6b383c672b4d8f6cf83ee69b46ff7cf9d2e0f19b311bddf2e1bf86f66cb4d2725c82b5330ccc27709d8e0f99ba5330ccc238083da6f64cc378c83ee6ed4c4b78983ae74b4c0f72b83ae7634bbf4b292ee0cf93291c5c10a1c54b93288a01d040c02600581012c0cba280e4a332888a323184a7759ba0220cb8bbe3154a4727f8d8d1e1c0260e8473328889fe29d47273c284f91c7c85223f8d251c2c8422118a468d64677074817511ed35a4d58d464d743030c093864e58d464e44303a34a405052ddc676c87e27064143814a0ea3188842291406f62e98961f89761001c3020508a8e11e92de2829a222b6806e7d580060df832e772801296840070c0814211e8a0a2a38ada01b9f564b79a2200186f298a9b46043805236a9dca02a86761c89f461a3814a31280d919dc0061bc8302050847a4b78a0a2a38ada01b9f5698a878501bca2201b447b0c08676750847a688870a7d1871e78d819a2e5471f050830200198c6632a63e13586126d1810625287324349f363039f551c2c1420c0800663198ca1cb872a6d18e2e184ca8e1898c8232399be2b6447b750814200180ca11e9dca1c29f461c79e362e580aa01586f21cd9f3627b868227586111c7c1420c0800663198ca0c4a56298f84d62ab9bde6d1803e04c8e0627c8a228a990d11c2c0ca7508142001872e6d18e2e05080061cb9b461ca83022a398c6632a56213586266f78132320aa1a381447b03283020508a8e0018a3a1aa8b0a1b6847a95986af806836511ec1420c08a3a1aa80061cba55e1ed9b466f7903238141430c0847a7d581421c9814211e86a5050df6211e9f560509a220689531050df6211e9f5654c847a7d581427728a1a00183027d883466d180521bc98c66328b026f7810a1c5814a7cd8dc21c2871e2e4853268d83ea1ab9e352c0c3020019f6211e9f560d19b465afa1dd050c0060c09f6211e9f560d19b462c086f295ba5ea1a19bde78d81121c581427cd866e35e86ce4968a52a304b0375080060c09f6211e9f560d183c66d14347) (ReplayFast.packedGroup 6 0x6d18e7a0ea8146a17825675040d302e9a220df8a1a02a81666f780d27d1868e0158da235f9a3678da63e06940d302e98ca63181660679b4604380d20fa83d67ca9e3618485ce1ca9839034c0ba688837e02a816614c8a6a389866ea3d8dce1c8816a1d587c5030c0ba001816627c80c29589e360629b460ea9d420cb80922c840c305989f202e9dca6889bde0309f660349f461b9875a0fb80aa02e816696a8e2636c8dce015816a1a081120439f3678d8d866d140d302e86e6014c0ba05980060679b46014810e0fb80aa96a8e2636c8dce36a80d1030c16627ca0b60309fee3bc40c328886a9015c0ba059a8a20369b46015a62a75040bb030818e12a877205080c202e816628b964682286ad28be5626768c56a708a2d12ac7720308142676a56e2a884aa05080c23608a3e290a56e979816667680ba3188c563328ce265c819681b81822fa966928bc18a3d3477305080c205985d7360899a2828ada92386fa3608a0a0cb801698a8aea02e966a471a9ea06044ab43a9799030c16605084aa175819e06686b2030a63e98a877231f8dc5030c30e28b89f26498a722d680c2605864e1cd8c262b84773383925912ad1e2050816612a871f1c789669f3961e2a8835a238890e261848d12ad1e2050816612a8b5a591979a55987726088dbd1dcd0d24de838e0e18e022cd87726e583e673544ab4789252050816637a8c3648d84aa32794d62b6937a266a0060d78e0200480c202f83820e3832e5e397926899d3130dc30e2a689e21358aae04c8c3512ac1424a491e20598dea48d84aa1dc93322eb8ea54ccd79253e98054a4d722872a9c548dd1e2050a61e1be8f4d2a8caa286651e30508f7b05985d728e8a8e2c2a5ea1aaa12a17587ba2b84e3f28e8e3e97a4c7f4348e0e31f4c3737a8c5683a8ada3388c363184f4f1dc8ea72ca8d25375cdea3214dc37f0a13d050e67a0504d8f9a78ad930dccca6bd4a9f8ec95aa3549599299d5de30d414329981660508a8e2a78dc2958a8aa0628d8e5f88b423494dc305981422a38b122c286663de9669363ca0a3a98ad9348de2a0ea9d312a7c16666e8141299c166050979a591a57a2a38b122c2866659a87ba1b6877a933818e4718aea37546b318086064a441439a181410adca9a2a741431ac82b605981428da8dc253541430ad816695892521ac8a9a0c4a6520508dc25e6470f37a8ad9050cdea0508c551acc2b605986b227c8a9a7f8470b35095a11acc70a05989f20ad8a9a68c8ada252819a0688aae839874294e86b22ec8a791c2c70a05989f20ad8a9a0c4a56268c8ada494894a2e789c22998d221c3945217d8dc636385625f497320fb98b1363e5be62d4d2305982b62a68ada8d88aae13590b260780161924a9f32086251c2c1660ad8a9a9589a321c281a61f08a791c2c16698f82b72a781664b7870a0598a9e34882b60598a9e282832e02495ed330da160dd9eb931fcb2a7d042b71c28a9e0598ea60598a9e98a870a282a1060cb8aea2ed809286299fa31f819617d8cc236382b531fe1062ed8c7e59aa20a22b9816219a1d13a9e1ca9234c7f2528c7e6074d2328289661c7a2ea8b988e2243848d1ddda8a6cb87e26d0470b0598a9e282830a4b7870a0659fa60cba48e004801602481f2348a47a17681821dd8a961b68add348d56654c997e25c8b478f9925d1c2c1662a792de282830a4948cc298a8aea5558b46559a19a1c2886692186c60698acea3a87c51ddc77634886668d64c9f3a98d523274ea75578d5e55a4e0f2d08b327d344ab00084aa5b94b9f2e78e5937aca027a34a9f2a78dc6330818a06587722cc97e1371d4aa50f8d6235494ae8ba94b5349dd326cd83aa78a4a9f2a78d25363cd5236382f24754d27514819a0688d265f84b4727c9a4a559899a7a68ad92a7d6063304347358a805059c1660d18b462a79f627d9954a05983462a798ca6318dbb98787862eb4dab0b981610d1cdaa2a79e367d898ca631816636e9f6628e8ca20d783467d54dbb63298c62c78ca27d54dab2a7a9190d1c3ba6d183468134ca327f8c0f9878baf28b992603097952d1ca3a5d8a01d2a7c1662a7981a36f4787261898a1e1835d2acc38e7af4a9f0598a9e4368ab228e835e004a5ea0cbaa3a66f4ab32ac96212cde612261a5d12acca9e43681660c38a2e27f8ab2649a61e00480c202fa8ba3149a252a7c19e37a81660678a9e4dd4aa3305a9cd2a7d9da0678a9d273d59a14591e11dbca221db44e73718da10bec2fa7cd447b81894d5059c16611e80067d89b4627384e60f19d422ba8c0e051a0622b094b253c951e1d18af61ee9629139c9ce11e81662a89b46001a8c20a99c760249f820cb9eca27f84e52c9c0aaa284aa311e816638349cf059847a6d19dca7d8800627386e66888b360689f460a98b2671d9f667e081a20638c5636ea1ba2a849cf11e9dca7d886e66888b3627386b629195e27d14b3711e8451273c9ce7d54b230a99c7511ec47a8188b222cd8479)) (q (ReplayFast.packedGroup 3 0x78d800602e9a221a9805202e98ca631816627c8c0d030ca9a1e1a02e2b6805725282b5001c0ba68880526f780c27d992520159f560f9828e02e80520309f6600181660679b46051871e52d94a21ee94a5015c0a602e816627ca11219b89e278d81120f980d27d1875a01584e62b540d3044866e02e819e6d1a8a636983e62a28121030cf7a014c0ba7729a2205980c27d580d27d980526f7a56278da85a036818a6d140db02e80060ea9d420518aea0be40530df80aa02ea59a0148e267d18db21a38055034c0ba688837e02a800605980d29589e360659f461a380560628da6) (ReplayFast.packedGroup 1 0xd37969afa0f19ce9014dd760ee9ac1001c05202e98ca63181660309e3600185d6750818a2e5400702e816663198ca01480c2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,34409091132),(2,14311925762056),(3,276136600307031751799606276),(19,8670640300698767),(20,4295741645883201060),(21,8917962505951915),(23,22279759104525),(26,16868136811188),(27,4402950633113561660),(29,8949217221441565),(32,67201695),(39,15146926027397),(44,3897948924718953110),(45,1996073755959576039556),(46,34409087548),(48,16316367460007),(52,4295742061429185578),(56,18151616032777),(57,26875318812),(59,7508385776354459),(60,52769415),(64,26883462793),(69,28367202957),(70,8811378329066123),(73,8774265772523161),(74,4601919909507201195),(75,1192346509959135426065551),(82,2254040225189696141350),(92,4511425704498375309),(93,108628),(97,7755433103430340),(100,105667),(106,13690644608068105),(110,16655796233879),(112,1182847683689335498764),(118,14863981685381),(119,32931145381),(120,2999706027902262848004),(123,2300590312476094567558),(124,47526533),(127,14872049183365),(130,28501422229),(131,55390856),(133,605636479971047367548990),(136,7226634973820550),(142,41756302),(148,66184941),(153,27915422558259),(156,40183944),(159,16240656586808),(161,2310084218940546442394),(172,4582319454444091421),(173,8917962508575915),(178,10066995192540174),(180,21381065870),(181,25543128214),(182,25543128206),(183,25543126158),(184,4602480794112179866),(192,17488635036188),(200,605617816702002612959246),(201,47270541),(202,59861157),(203,59853444),(204,30648912516),(205,30651271829),(206,12956661827813965),(208,7438223057164420),(209,8953893375754776),(210,10351222039006726),(211,10351222040579590),(212,1144975072032787807147140),(213,47795846),(214,60386471),(215,60378758),(216,52260007),(217,30917873286),(230,1792582477283928380548),(232,61429386),(254,27836910751),(255,62758051),(259,34154076902),(260,11407790846519817),(261,44912261),(264,17205419928211),(265,26198929615380),(267,32664809110),(268,16654588274322),(275,8597929985124405),(276,4618312109858519081),(277,16791486146613),(283,3392979916565015077),(286,33888207400),(288,4439649723683007655),(289,9023988857634869),(291,4547982818469323930),(292,8316591373621310),(296,2310320025827830297),(297,64322213),(308,59853453),(309,62215818),(311,63823566),(312,14818745019035174),(314,8315765930383413),(315,25549431974),(316,6795940444041697372),(330,64856729),(331,64309901),(344,7826077127376555),(348,25550742698),(349,33468265096),(359,204577),(362,4566242403767118488),(363,2365749660037344225954),(375,33468279455),(376,66968759),(377,34272269471),(388,8425381299332267),(389,11406619797654020),(390,22280833894933),(393,8812203233879211),(394,4566455714936361660),(396,8072368135432852),(399,34558303981),(400,25669467694),(401,33476143769),(402,15696547383940),(403,31865277069),(405,7755225462302373),(408,8670639898833543),(412,106143),(413,28468064789),(414,1182883750142886034969),(417,44912293),(420,1990149329749390343049784),(421,65136361),(422,5911824443227787784),(423,1163855351607565386853508),(424,4439755275991593622),(426,32140283086),(428,54625934),(429,33347183241),(432,15970888681608),(435,28506688165),(436,16383207087179),(437,8947705124502041),(442,27971652747),(443,27702433451),(445,34425096841),(446,47795877),(447,4258729338942300220),(449,7508384828437133),(450,8949217363279924),(451,17626074307306),(452,33885099717),(453,1967268542008793609),(457,2272450765371596149892),(460,17074569449637),(465,16245767637132),(468,29175148198),(471,6415932217642524),(472,2292092596138572814),(473,66968735),(474,7755433906367141),(475,16455282546319),(477,2254040223951671818252),(478,14321487285390),(479,16383207117966),(480,2198916836458968458372),(481,60118695),(483,4511171809679945),(484,8881056499690080),(486,4403690527253647421),(489,2365587142040608627797),(500,8601235780072044),(505,11969020535539732),(506,11970670340647444),(507,16245362595977),(508,2365749659831185799330),(512,7789308166874244),(515,7226149638314630),(516,15147331848340),(517,34013014681),(518,16796599290004),(519,16797136160916),(520,29046958245),(522,47270553),(523,196465),(524,8954172011735068),(525,7588219999861902358),(541,2328566991812086310042),(543,4403127725495234706),(549,4584536069885687837),(550,24199063592),(558,8390129546786876),(559,4620003845939986512),(560,14539958836829710),(564,7444245549811274778),(583,6415938124537383),(586,3665026206672904),(589,29703875726),(590,14592735259277),(597,17695063010999),(599,17475177297944),(605,12393708111573072),(606,4403831274281687125),(607,2374882537592023500948),(608,17626192472685),(623,4548228627228100756),(627,4473914475587857972),(629,11439874102266884),(630,7335878509758284834),(634,32945591485),(645,4620604871867201701),(649,4205497726623100036),(652,17625669029592),(657,33348768421),(663,34145361504),(665,27702431825),(669,17625649584772),(670,65131208),(671,17069315248670),(679,17488080339508),(682,65885834),(683,104107),(684,4258020146002547209),(696,66181836),(698,101029),(704,17625670870741),(708,66707150),(709,17418838718652),(710,4401786243832358924),(713,9293627412716041),(721,8953893375754264),(724,4511172753926736),(725,25305974612045),(726,33348244135),(730,32137893541),(731,17556135574707),(732,23384650990165),(739,204595),(740,34154074795),(741,4618310318302451237),(742,99886),(743,17626208528060),(745,4494221511301360290),(747,8213656588873383),(750,17482429029916),(751,17341768289820),(759,17350658468020),(767,17626477228734),(777,2365749660863051692194),(782,4548369020714051736),(783,1182883714623386984504),(784,4476741068553263),(785,1182775521852833964088),(786,4258729339753898044),(788,58554549),(789,34425137384),(793,32936921749),(798,17626206939836),(801,2365785690349556040866),(802,2292127782255492151),(807,34157429294),(808,16041489551013),(809,1182775521371123379753),(811,34145361436),(812,13378874294458428),(813,8316453123029048),(814,2365441548558075468348),(815,32935873173),(816,4185964475975750183),(819,4277237835874531994),(822,17479216168488),(826,28367202948),(827,1211263736783643927217314),(828,17626207213756),(832,17280318675596),(834,13449243308645438),(835,33750894781),(836,16792828323893),(837,25546276491),(839,28369841842),(840,4185966820502566925),(841,4185966820512026684),(842,17626477227198),(843,17626477223102),(844,17626461465767),(845,17557085609150),(862,51734693),(863,199463),(864,60378767),(866,16798203341490),(867,8882779747101332),(868,32139233480),(869,4402985264509692548),(870,195407),(871,17350253193396),(876,207625),(878,16041489553063),(879,47797927),(880,1045435395047490022086793),(884,1210884567537011701869085),(885,2365785690350496089250),(886,4511953607518947994),(887,16315023723157),(888,33885115557),(889,9024337296051865),(890,34425133797),(891,221981),(893,1425850945823847446),(894,219935),(895,4547983230514599052),(897,3392699552119420942),(898,5354633049683989),(900,34425129623),(901,17004902058137),(903,17205419926675),(906,66709231),(907,34426181837),(908,217901),(909,17626205092003),(910,217903),(911,32139476647),(912,13272830728491551),(914,215861),(915,211767),(916,33348768462),(917,196407),(918,17626207217340),(919,204601),(920,13353362459780),(921,33885641444),(922,16862759955090),(923,17341499861023),(924,215881),(926,201541),(927,1804118820297644554),(928,8811238468959898),(929,208709),(930,2310319543990651966),(931,17418838702235),(932,312396850733144256266542529048),(933,213837),(934,211791),(935,3212337508568026660),(936,49888905),(939,8744182524436),(940,2310249450925222425),(941,219989),(943,4620072972898303023),(944,215929),(945,1206255012294515156940954),(946,5588935808879710742),(947,27835839081),(951,31192879769),(952,220001),(953,1155123526658519496760),(954,9024343482413256),(955,5642525049866978338),(956,32140282060),(957,24275183521872),(958,3842321375841801),(960,7507624616864906),(961,7085755747341444),(962,4259573764684042300),(963,13078485606020),(964,4548362410733382197),(965,217969),(966,1192143289459043508521100),(968,12389946041485),(969,12393570708109),(970,24200687668),(971,1921456566119264700936),(972,4511953607518925965),(973,33480354509),(976,15147331818117),(977,8177645568496324),(980,17143959761079),(981,26267918556703),(983,605636534121101682309176),(984,26268053302831),(988,4258022345432922141),(989,58027701),(995,4620283948412502069),(997,4258095333309968439),(998,14872049166469),(999,33862776878),(1000,13449243308629559),(1001,4185192348229069353),(1002,4277589541349825160),(1003,66450103),(1004,7473339247702660),(1005,2365442813545666369577),(1006,65111672),(1007,99969),(1008,27567937162),(1013,9023990740877365),(1015,2365731645361940687001),(1017,17625666899609),(1019,14664816235148),(1020,15970486006408),(1021,14114510671977),(1024,13378805574976060),(1027,13378667588909109),(1031,4620003850234953805),(1036,4258023999280281614),(1038,603189996239213113677253764),(1039,26080788100),(1040,17139653766809),(1041,4510297601528113796),(1051,17549014684826),(1053,6777926045398493721),(1056,8329577674825),(1057,33876400736),(1058,21381065869),(1059,8742593091709108),(1060,1182775522678407211540),(1062,66684558),(1065,8883532701984885),(1066,4403832707315980329),(1068,66450133),(1070,4258096021056289852),(1072,26267918594670),(1073,34426181852),(1074,6625948202986025),(1077,13424767058486),(1078,16243074091148),(1079,16247378778820),(1081,34290911897),(1082,8175715633625129),(1084,3699934615313933),(1085,17626207196860),(1086,1182883853707167689247),(1087,49629845),(1088,8601229862164533),(1089,4258022347714623517),(1091,4185966404416066084),(1094,2328764793665724115480),(1095,4545198017208400408),(1096,14320680929433),(1097,34273578137),(1105,7825802248670870),(1106,8670640303853206),(1118,3139339580075857195093),(1124,12390752086056),(1125,8318176627595403),(1128,17419501398681),(1137,17413864523916),(1143,56701575),(1147,1885177189232777915416),(1150,4439367835577050262),(1161,17136699139225),(1166,17479207796775),(1171,8601029357710029),(1173,8776811894117060),(1199,14043226085415),(1207,62212745),(1208,8599858837792901),(1216,158105287861352200996618284643478),(1222,60116613),(1223,603213589625130023880574106),(1230,1178105461404713112650906),(1235,3392558803611308553),(1236,4512127327397308586),(1240,28642194053),(1247,14663329332889),(1248,8142461599575702),(1261,1163753587530409154785924),(1271,4185965305452853277),(1278,7190002638284829),(1280,2310108439505037849),(1288,4548368741397228062),(1294,4186670233060135433),(1299,17407273925729),(1300,6626091433228329),(1304,25549164191),(1309,2309813013807095421572),(1310,8918784855862431),(1311,13839098262154),(1319,33335869992),(1326,8738255409540148),(1327,13768086311476),(1330,7190135111184921),(1333,34157429288),(1334,17069863129676),(1335,2328784009775044192423),(1337,8877336111888921),(1343,8877336112150553),(1344,17557489031861),(1345,17144227410085),(1349,8177646374329033),(1350,17050095086120),(1352,14180404747828),(1353,4294759441364491396),(1359,3970641080187164811),(1360,34154061995),(1361,17488624023663),(1363,3736207126436586628),(1364,26130614385181),(1368,8316453934626872),(1373,66422303),(1378,17344735795764),(1381,8917891502672012),(1387,8954172011758132),(1391,13414058937318455),(1394,66684575),(1399,14183645102673),(1401,1182883712692788157993),(1402,12528176622632),(1404,2310108438557649437),(1405,1182883855705268844573),(1408,17344728455704),(1410,17063676543585),(1413,1211106361657811282221076),(1417,55915141),(1419,4620002468326045733),(1425,34157490305),(1427,17488609870360),(1431,4295286025266943503),(1433,27690344069),(1434,62246604),(1435,61164173),(1436,6414426430781465),(1437,34426672781),(1440,9022548975616037),(1442,16247776430220),(1443,7331974527602716),(1444,14176642414616),(1445,2310120247046198598282),(1446,10456252299288),(1447,8318177033165513),(1448,6128983214411508253),(1449,15972892217385),(1450,2292234984097606173),(1451,7436841672275993),(1452,17143954774724),(1453,17475978690088),(1455,62740111),(1458,3429362909902877842),(1459,8389230276450414),(1461,9019453372170293),(1462,4406374609231892),(1466,25305980132432),(1467,24206461151824),(1470,130813),(1475,17488603795484),(1482,6344409482553373),(1483,4263986234413588),(1485,4265433515735113),(1487,8386823752571957),(1489,4477021460677182),(1494,12390752086045),(1500,15972892756009),(1501,8736602389277237),(1502,17140733544596),(1503,3807312189445138980),(1510,34156380712),(1511,1996002440537633526920),(1515,8809174059529365),(1516,16245767616140),(1521,1154012533642957436501533),(1522,17205419922591),(1523,53560973),(1525,4295601049061874729),(1526,28635902600),(1527,31320788633),(1528,7331291516180560),(1530,15969947824776),(1531,8176613566001800),(1532,17280317884556),(1533,6626083494449673),(1534,2364612639252061125685),(1535,66943135),(1536,47273637),(1538,33341648985),(1540,31859231381),(1541,8775229331048584),(1543,8915967357323404),(1544,67238583),(1545,33347194021),(1546,17626205091995),(1547,2309813579856415900804),(1548,16792832002101),(1549,8917891906114700),(1550,34154076876),(1551,9022546548677157),(1562,13150686574648),(1564,48065177),(1568,29987254920),(1574,16796192172697),(1583,4617677550452233241),(1587,8883532838831769),(1588,34290913433),(1589,3843903804104059526),(1592,66974398),(1594,66966244),(1595,4265293525324343),(1596,9024343203475122),(1597,32930613901),(1598,2959572290268838425),(1603,31322360469),(1604,4402209556885172277),(1609,61165190),(1621,14595017222802),(1626,4294123577359228424),(1630,11702210941977),(1631,12939161532441),(1632,61429391),(1633,16237696440345),(1639,4186036773160776233),(1640,34426707134),(1643,28501420683),(1646,34154076905),(1647,66707173),(1654,61165199),(1655,2328765853883132373140),(1658,571653829645508573959625868),(1660,12393570708100),(1662,17131724417160),(1663,8174203805159465),(1665,4401363203525996585),(1675,7754883076798092),(1679,2143575159334322085929),(1680,33350341350),(1682,33348244198),(1685,2310315211166077471),(1696,8318177032639628),(1699,8172963624942109),(1705,6626916879636530),(1707,7755433906366629),(1708,8597241712372266),(1711,17418832677012),(1721,8739489407335951),(1722,17415074572453),(1723,1155123525211240034841),(1725,17209454072986),(1761,4476743350246943),(1770,24206326935629),(1774,4258024414550480910),(1775,26213953632),(1777,4185333223974268975),(1778,25414421145),(1784,17414663260825),(1789,43332229),(1806,6626916070092853),(1810,8947292807904796),(1812,8947292807642653),(1820,28398222335519),(1822,26199199079967),(1824,2254761506879107541584),(1826,4257213654637769241),(1831,28501420679),(1832,12390725865501),(1843,13764335571590),(1849,21246270494),(1852,12386853218332),(1854,16860746704530),(1855,21246296110),(1856,26267918593134),(1864,17475993402465),(1871,1178123727793693478709400),(1894,3428585057472503337),(1898,8312865189272072),(1907,9058620242163724),(1909,2198591129836156902953),(1910,1015996634262360830998),(1918,13449243309403695),(1920,8918855859934362),(1926,53552781),(1946,4512199761086482586),(1949,34022480053),(1950,15146920528537),(1954,4258307123239483448),(1957,4581011851503746584),(1958,9024756743525052),(1959,13421529806873),(1964,6341922818899484),(1978,25549433510),(2011,7638744833542),(2016,64309909),(2021,21231849497),(2025,62496963),(2026,17075375286452),(2032,15209858668683),(2037,16654588274325),(2038,49888918),(2039,4566173758384342178),(2040,31466804901),(2041,17625667169945),(2042,27419548298),(2043,27836912270),(2044,213845),(2045,181077),(2046,17411307295898),(2047,13833189533832),(2048,8425243860378778),(2049,61689481),(2050,6838846670838916),(2051,17279518606498),(2052,2125489690048142591130),(2053,32138435755),(2054,67239607),(2055,34154073259),(2056,47270532),(2057,47270549),(2058,8142874722520726),(2059,31869474987),(2060,2309344429441412566148),(2061,28642218644),(2062,17625670871253),(2064,49888921),(2065,12390066317342),(2067,53549703),(2068,4566420599288202402),(2069,33468265108),(2070,7471476962302600),(2071,33461973652),(2072,130809),(2073,4477021452532756),(2074,196477),(2075,93855),(2076,215893),(2077,2310249451334429213),(2078,213885),(2079,13356182879876),(2081,17136699140758),(2082,66181863),(2083,211839),(2084,605636407631978352910398),(2085,12428896518041119),(2086,7613180285632153),(2087,48053914),(2088,13449243308613151),(2089,33460399252),(2090,15349994057397),(2091,13081981577898),(2092,31870799048),(2095,4620604464257415868),(2096,16797136956100),(2097,33885115625),(2099,32805067465),(2101,16796599294612),(2102,12895403545),(2103,14595949406861),(2104,14042972367501),(2105,34426185948),(2108,17626204326588),(2109,9024618089248923),(2110,16042568004233),(2111,81558),(2113,61171877),(2114,17625670332599),(2116,31332602023),(2117,24206461155401),(2119,66928278),(2120,81561),(2122,66976439),(2123,8947705124769821),(2124,8989020060222626),(2126,13449243309403679),(2127,6836921314120841),(2128,1182775028789914136631),(2129,52769430),(2130,17209580676266),(2132,29712021682),(2133,28635902614),(2134,28636426900),(2136,8811239547181722),(2137,8918857738975413),(2139,17205148857387),(2140,196399),(2142,9024618080855210),(2143,9024618898758332),(2144,34017225417),(2145,9024618900871373),(2146,34425137303),(2147,16248586211980),(2148,23380884744733),(2149,14595956746893),(2151,17411577047706),(2153,17626208516277),(2154,26749511816),(2155,27971623559),(2157,2364142396675182580260),(2160,2292234984099442741),(2161,13238136261865001),(2163,27956419717),(2164,17419512426677),(2166,4512343792573981),(2168,28636441241),(2169,4620001234599870572),(2170,27425315460),(2171,4620002472355758140),(2172,6777925769841634857),(2173,15970888659592),(2175,13357122403972),(2179,64057013),(2180,52772505),(2181,14321217247341),(2183,34426713271),(2184,64828052),(2185,2292234987866716216),(2186,3392554749162181157),(2187,7613938893686920),(2188,4638616728295019148),(2189,23397544542805),(2190,1968079381501012419722),(2191,8319480007563368),(2192,28628559496),(2193,8989434392725708),(2194,2310106995455191572),(2197,41757838),(2200,6836922120737924),(2202,17555460275854),(2203,6849983777411749980),(2204,14321487261326),(2206,33887214314),(2207,14595962014345),(2208,14664815953049),(2210,62740106),(2214,25550742687),(2215,13378874296015389),(2218,34426711230),(2220,28673234495541),(2221,26267911220783),(2223,23381421615641),(2224,3429362909902877845),(2226,66974391),(2227,4476744291606047),(2228,2365731647772771330228),(2229,11976236618263060),(2231,64828040),(2232,13449243309407287),(2233,17626477228782),(2234,34291970798),(2235,17418838718645),(2236,13238136257932841),(2237,2032968233056112547972),(2238,7296518382493316),(2239,8812198927873162),(2240,16864778488452),(2242,52769428),(2243,11689678545656332),(2245,29039080072),(2247,34290130110),(2248,66939551),(2250,17350658477748),(2251,4402138085548386845),(2252,31192355481),(2255,10315903189158404),(2256,66940597),(2259,30648912525),(2260,34005150367),(2261,56979125),(2264,61429389),(2265,520199608483262426000398),(2266,33885083301),(2267,2310320026237037085),(2272,6777926045398510136),(2273,4403303646150344340),(2275,2310249386641485844),(2276,61429381),(2277,13081980253322),(2278,8953906156130998),(2282,4511035314976841),(2283,2310106995448637972),(2285,31856872068),(2286,33468270233),(2287,8213862748890262),(2291,63822540),(2292,17479206497820),(2296,17411578356890),(2298,2310209191627421987986),(2299,11759150178277902),(2300,67239583),(2301,33327493240),(2303,81555),(2304,81550),(2306,310076423788662277819887669),(2308,49888915),(2309,27971654283),(2310,6344057686079513),(2311,27971654791),(2312,15969947823752),(2313,49888910),(2314,8847524773337796),(2315,6343645369220632),(2316,31856872077),(2317,15147331820165),(2320,29712021674),(2321,4403268670215762066),(2322,4403268670215775896),(2323,8883537143519924),(2326,32138447566),(2329,4473986776815134750),(2330,29583829157),(2331,24206461153357),(2332,17549547355780),(2338,14592727393421),(2339,62220453),(2341,4581226814495800349),(2342,3284964586412337181),(2344,67238559),(2345,66976446),(2346,9024618629549244),(2347,64317605),(2348,14539958832373279),(2349,17626208774837),(2350,8316593791113278),(2351,53577357),(2352,4619860497108357181),(2353,28494080647),(2354,28494080651),(2355,27836124301),(2357,62740109),(2359,17626203261628),(2360,17416687291012),(2361,189281),(2363,14595554095751),(2365,4473140422633602077),(2367,3284190117909511197),(2370,26875318880),(2371,31863166629),(2372,21043878323751),(2373,2292129226040578622),(2374,28628561029),(2377,48053902),(2379,12393711870980176),(2382,31328406153),(2383,4258729881167501897),(2384,34022468292),(2386,4512340042358286),(2388,11758256689536526),(2392,62215823),(2394,17625670865049),(2396,47270537),(2397,21246267420),(2398,33348770537),(2399,20411596312),(2400,10878088920093),(2401,17338547064861),(2404,122591),(2405,10878103870492),(2408,62738054),(2409,62738057),(2411,13764328215064),(2412,8389227854724655),(2414,8389230262237709),(2415,58514984),(2416,27836125838),(2419,47795849),(2420,60378761),(2421,2327141174671534258206),(2422,1681505132091699915806),(2423,1996074744839839223940),(2425,47795855),(2426,62745767),(2427,17338554447900),(2428,7083486392946823),(2429,4620284494132324920),(2430,31320526470),(2431,8876923795029533),(2432,8877339877359645),(2433,15344344267293),(2434,4545198017208400925),(2436,59853449),(2438,61164169),(2439,61172903),(2440,9022546551832613),(2441,44911245),(2442,62212749),(2443,61164164),(2447,62215821),(2448,63788682),(2449,6977933679333511),(2450,55390868),(2451,28360124552),(2452,62215845),(2453,47526547),(2455,33348244172),(2457,3500820990654745732),(2459,605636534014242895994942),(2460,34279866010),(2461,67239670),(2465,67239662),(2469,9017388024492057),(2470,33886689996),(2471,16317309627028),(2474,4259572110838493225),(2475,33604322970),(2476,17350658479796),(2478,62232739),(2481,65132265),(2482,3284962043658266665),(2483,65131171),(2486,20426284063),(2488,17557070900391),(2490,2310249040227373628),(2492,13238136269204009),(2493,8881046566518837),(2495,8874995880841767),(2496,8881054486424160),(2497,195441),(2498,2256065244646371381),(2499,13414058129648169),(2500,26130613856316),(2501,29043274376),(2502,16247378778764),(2503,4547101556921633308),(2505,40183941),(2507,17488635067580),(2508,26199325980745),(2511,26130613856309),(2512,33885112483),(2513,8601229851945020),(2515,10066998415078414),(2516,33467740819),(2518,33885115589),(2520,14588969297037),(2521,16317309628629),(2522,52784793),(2527,49903779),(2529,24275184046160),(2530,612899311216088756995586210),(2531,17074798620),(2532,3681346702626024476),(2534,4511425704498371204),(2537,8739493433604152),(2538,14867740567176),(2541,3898442266671648901),(2545,14685433269103124),(2548,31998188233),(2550,16383207119502),(2551,8742591207155380),(2553,4620001234599870500),(2555,59853461),(2556,7224499296082059),(2557,54366859),(2558,17143954774676),(2559,26130613859357),(2560,34022471861),(2562,10915890115400217),(2563,8954168253661720),(2564,28367743155),(2565,6849983777409644604),(2567,16247378249356),(2568,8883330581113012),(2570,26130613840437),(2571,13378874296023093),(2572,4511034374132265),(2575,34154043047),(2576,34022468279),(2578,17350247147173),(2580,17005043894425),(2581,3392558803611570697),(2583,22279223282185),(2586,17557083487415),(2590,12390349482628),(2591,34008284256),(2592,8883323588924581),(2593,17625670871193),(2594,62740135),(2595,16318107056282),(2596,5444222898795205134),(2597,34409115295),(2603,4638584091923045566),(2604,2328801178442146092186),(2607,14592720024116),(2608,65073192),(2609,4294123300446821929),(2610,4566277651749479556),(2614,8880501774635038),(2615,28507685469),(2617,8878986057007158),(2619,515661583303643165363204),(2620,32931145365),(2622,4618312934497517621),(2623,66976415),(2624,984109663875323186975876),(2626,10281059184822788),(2630,4620002472362049596),(2632,2338005337469184145461),(2636,8775501788295826),(2637,34022478005),(2639,67202741),(2641,4402136504471677481),(2642,16930540709017),(2643,17136699139222),(2644,4476745906698313),(2647,16655796233877),(2648,17142482847961),(2649,31332601481),(2653,34107838492),(2654,49901219),(2656,16247378252996),(2657,8776879538801800),(2658,27567404677),(2659,6733157181192234),(2660,8354391656069274),(2661,4512232880513575082),(2664,34426712766),(2665,16796599274132),(2666,32932973188),(2668,20217633197577),(2669,16797136160921),(2672,33887215341),(2673,17626192504997),(2675,17626477980839),(2677,8318657665536652),(2680,66976445),(2681,66416257),(2684,4477021452515865),(2686,17139791923348),(2687,1182775521371123118121),(2689,16173551937170),(2690,1755833809870407672970),(2692,7335878853892539431),(2694,4547983162066707610),(2695,4422058570851910818),(2696,62232765),(2697,17418833472196),(2698,17414668781208),(2700,8671186562919567),(2703,100007)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32155,get4 s32155 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32155 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b0a7fe61a8cb231b8c722e18e16512a8328ea85362938eed385c0fe17b80052e9e11625d944a1e8a7f651c462307c878e818906622d91de4178e6216893ee32689264f183560cf859a2b09dbea0ca08a0948ae2a23944a2e989c283186223858c5d3e8d1de07ca1da3e851db3dfa07a389501b0c5830a3324fa31e3901a2e6804a31a878e249939e3898ac23d6a83282393d23e8a7f64f6518707c878e24994324f3a5da2bd95ea232877250587a29fd941d20bc82e2c8817621e878e24982f2818918a461916a4588bf6a008af616e894a82487ae45c482f2c8817621ea0621e382f2748916a31a91622fd82f21e389262bd85ba3d8a0929458f861e887ae45b8e3a3c391727fb882e4574b23171a08608f8b22168841a15c9eea475c686105820612c51d381982aa10951cf503853250b51c31e3a4f546ec78e93f51b735894912dcceb62dc827146cd16614c916946bc2f2459519f1e3a609463ca561449f0945ec0067d580fe29f51477b28512457511b16b91a1434e76a51250234fd85325054c7f1e2902294587a24fd93fe03f865a9fd979d1c9c8b6477a3baa4c8c068158036006804606d872631f835d403e76a4f44f0f1e382f20ba9175260d7362609081268c9a226b8b0a7e94b532d48f613a5c6ce32f84b5374c3160c284b5232e1161ec8a5a9e148c33578d62576487708b82de07c8f0d1e3e12203e476f0aa9d951a8ca7a1a5a39a1a8462f004802a0e644e70aa82ae6a642e36589b260e39b6d0a3cd5e35895a505bc58e374416b21d84fd03ec2f205b85da638a8fe03e8d5e358926903ee06e232816a05b85da638a412a3f8c8e25a89260a382961d9a11e19ca4269ab8aee212885621a81923a6815a91c812e0b884e618b80fa90886be288876e2c3aa0617944e7139878e1428bf29c28632487478f486878e48b44e749192424848b7e63b42e3481920247d91f216584e50a3e06e232816a05b85da638a412a3f8c8e25a86820a5876684782e221288560a381760828bde23081d63a59c5a4039c7e1339c1d0a3c942800828e911500f1e891f5230c1762309ff65bb4e9b1eb87a248848cb05a816e17698e2479888ea3f91ea2498d5e19ca42647691b605687a225d8ed23b58e9a81ea552232a7fd3f0c58e02e48c324981766028e965a8416f81b816e05a829616985ca8ff96ca3458f7918cc7b22948c4505bc16a2498fc20a585ca81b86728ff82da056816e3de858a0bc8b12593900e2308ebe18c92713afc5ba3af48c359388c118ccac20f5863249248c33e791d64708ac2a0588c23d6500f481920a46e91f62b08af60c84fc305aa06e0a585ca8ffa42605b85f23deea0a5b24d67239a0f50f5c3d68ad4cf731d8d668ba8cf682f8c553d7cbce6af8aea12f4f4f08184bd195caea1954f1b16680b905ae32205a4ea71b88fc129dc08a29d4e971f79119362c5a2362446f118846d0acc5a20ac4e2735095512f1c8ae495463b2f186392fec8166f84b032fe8b01383c5a28594e03168a0ad373c5a282a44bb16884b912fc5a212f44b716884b512cc5a212c406b1688069045c5a20454dc7168a57136ac5a20c94c531688c51258c9624c0439b0e68201366c8524c745af35c85ad361d0e68914d4700d9695332c5a245e4c971689bc90a1cc960a14ca75f7a61d25fc5a225f4c7f30094dd30fc5a685e4b373538c3d05acb3692881692cdc2f205aa3522cd920a35c926e2fc8d3a249867249287a232991b12cdc16a8d48b3530dc5ba5794b3730d8d3a2bd896a16886721728296320a4262c4857e056a5e62ab9e0205d8b369529dd64674c3735c91ce34e91d62fb89264638a568d491ba1448c461e886724704c0f2f081752fac5a2a25433b35783392d4e172a2441ff22395e505ae06e168816a19c85ca2c4a426518819607f859a55182f247491ae775927107fc2f207f91d646c924a0cf87a276d41ff2d491c2a31919d02ecd3a02e416b57285a283f808219c85ca2128d3a2c4a77e909a1fe056819607f818a2b88bea05187ae05a4beb57095ba571859a2d4caf21e89f4107fc1fe05d82f22cdd20a95291f518ec63a6af40b308b80b12c8c2368214aff16e95bd2b5c17e0fe886a8954aa36bf83c673b4a8b50982e647f4a6b2b08b49290c2f249c40db31a8d466bb80d928fcd928b94a2f5a69141278c22a8ef4883357877121dc7ce229914920bc15aa2447735bba4e65ba47571e88afa2d447232f088a63d4471f1b9911e45546e70bc94fd1abc2f20bb89761ec92851a9caca051893e25d8ed63a5a07a8c3a29d175c1fa175468f22892e11a0c17e0fe886a0b746332be83231e88321175c94218c45332fc95f1139d00e366a3ed12ac48e7c4442734f95f5107c64a3c640d3071842632c405301480d10f5e06aa0542fb1f388750a3e32a2c3425720b96e905acac66d7416716f850a870414310791f9048d94e76a99cd044d2ea4e58afe4da410f21a9145036c92e2de88823d7405301483ae0ea9b71) (ReplayFast.packedGroup 6 0xa0285ba395a2e13d2c5c216f92d53bbceee4a7459753085962254eef0bb91553b3d50a03492c53aec7b24b6453353094ce14c92c13a4ce9296092753a4e57e7e5a0d938ece428714e1f230a8e5352cd4a4e58d524e14d4b3588d4a4e34e1738593923579385385cd623559389059c16622382ee38541674e39322453938a2278165385d15a44e81664554def5218d4a5234d1f5dd871d332e44a387a445328d4be5318a5a560416b301816931fc59a9c44c6f12f8c6e12e4c7353294ed31bc496a694c471cfa63e1d04c1717185a217da34235d4723171841a13b8dce1f38bc21c88ca212d4baf1479f091a4c7b21a44ba725982364498c164524b9b2299d3d2dcc5a2171a19e3dd8e0237389020ad982928ecd523589495233cd62460476f1718fdd04fc94a9e240d3034813e1db87e71698fc11dbc13e1e3876e341a0622c8476f04f87271e3865b0ba816f3578d5252640d304f80d21e382ea05b42bf56ba0620a3416f05b8d52818876d05bcd52504413f0ba813e03481761e3892605b82be1c981d61f996fa1968b8214ca24a50c87a21ec8bee50790223b39091196c78e249942a21e96fa5258bf641293e62bd85ba824878a1e887b251a94429fd865a03f88b25e747e705d872607580d204f816e21e878e24994221faa0723d9a73e47394911c9c176034813e05b878e50287265be94124e8878e4fc887a8718f3a8238f624f247271e3a46650281760af892650891ce5cd902203f859a2b08cb22dc8f6d0afc78e0bc91b28fd416f04f80d205d878e249816e9da82be5be85a6608882a29e8a7e0fd81d61639d327199eba10f99ae11c9e827d4842a7ea8cd2922860b0e890d90fdd3f650493ca4e88af623242bf05ba76a04f80d205d887a1e389262f794220af81d61fa9ff281c8ed63d983f68db8bae80685e24498a3a17ca32e727835d0fde11651142bf1e3892650393f6166a6e905bc0d204f816e05d81d61e382f28fd972e457416f1e3975904fe06203481761e3813e1698d720af816e22d85f64778b9e16c835620a83f6075858e35c9c767f5a9210fdd4124fc93ca4e88af63d8833e1148f867328e3a0e983f505bc0d218280d204f8d72169816d182c78e46b42bf3eb813f81880d205d887a1e389261c98b9a182905e504949a07585962e2a0761fa88ce3ae9ff281c8dee3b58f660af897691ba1162e98cb204f878a517944a51fa215182c8b61e38926311940e50b81d64fa8bf621e8af616e8f628248f7e1e287a21ec9ff251b94461f980fe196860a6054c4721e878e249a36e31a93f24f28bf62bd85ba31fa0911c9e06203481761c98b992ebd412a0a94992e6c87a1e382f23a49d212e1cb7a47446a310685c67ba8e021a18cc9034c5ae1a880d21e38b230ba876d1e0c78e582476f3588d5e46d96fa52540d31a885ae0ba876e99581f21688b2205d887a1e389262e687822fc80d22e196fa41790664f1a1c61448a563d28c4618c8ee21e2944a2e9947ea404b872fc90524fa949a4f090560cf85ce3238512295a6e231186321d59d9e1e2944651b98ea27ea416a4040d32fc878e2498b7a5cd8b862de93aa8c2859a2b080d12e1cbf21688512295a38e07182aa8c2a7a51e0d43240a902e4f393a62e185ce2bb8afa8c7941e219852a1e04b9b1e38926525942a4f993be1738c8e5be833e9b894921668ac276fa8328228ae2692a332510476f2c88176168878e46e91c21db944e467476f2fc878e0bc918a458915e1738c8e144833e9b8876e8e34b2361c878e8d0a4951a8cd520ba86a1108c5a2108482f01f807a12f46a316b86a220b81761e389262c8a6562e6887a07c8bae2fd8c6e40481f221e8d06336939e4058af682487a21eb87b24ec93ae55393a931bcbf6341887a87185122958f3a3cf8632311a08e7fc878a1e887ae3d8901a26893da4f5954e4f44baf2fd904e41293e62bd85ba82487a21eb87b251a945655394412e6c1f250a93ce2bd93a62e1d02e40a8a561d588ca50794168be9fee3ec4b2305d85ae1a8882e21e878e8fd878e0bc916a45885ba579915d293c7da60b482f61c82ea1e3871e1719eea3418e02a0f841a3478dce05d878e16a8b760bc8bca4608bee4588af61e385a2249915e2eb8a567d382aa42446a334185ae05d8c9a35da93e0ba8d063268d76168878e20ba6569cb8c5216c8a4e3e8883a21286a21669179293d42a2de974520bc78e20b8d063268d76168878e0bca3f6166914520bd42aa7c916916bc2ea16b462322d911916be0621e385ae35786222e188b63548b99188e0621e38d5274845af818817621e878e2498b2220b88b61888a4e2e185ae2e6d06644694992e1d0522ed8dd116bcbf622d91de9d481f22e18af616ea0921e287a21eb87b2268804a16b80fe9fda2de874946d16bd44616b94352e1c8b64fa8b9a4464a4f22d942e40a902e446462322d91de9d481f2168824e8188c2210d887a1e389264618fa2418905e416906601286222e98ed681e859a)) (q (ReplayFast.packedGroup 6 0x128858a2b08cb23db8f663ad8ec239c8b468fd82ee42b47b7323919ea1a44a30509126100a34246785e1050c6ae100817632680d21ed81423058c9a35d8bde10b9f6a1648b45050cc0610086ae17184a2106a3563809eea373814247544a305d80d22d19d2216484a240491291edc5a21ed8b8a2d147b7168858a74890023db8eb64048e711dae08a27ca0f91abe76a100817632680d217198724108bde10b89223268d7620a8b9910bcb7a2e29309100e06e10b84023268c1518fcaea1da442f1ed842e2488e922b0a83218f88a24a182ee44f463f10b84028fd888e3a48a562488ac2a0c85c6a5e87b632688222c38bda35d85e22bb8b4a3c78ee291ba52e1ab863e41791411abc6ae44f4bdb75f9f1230d831e44d4ba72a38d8d2d5cd7a6ab4b0f2b8894230e8252822a44e9d9a44a91189c2803829a2a685851edc40210b8c9a5d6a3f63478e929c3a73d18fe0ce8caa6b218f87b62c3448b250a76510bc40232687ce22aa1e22e98d7608d827a07aa76a29e882a946a3161228922171842ea5e818e068819a2688f022d58b9a2f680e62df9f764c49eb249f4bdb24892c64d08ac2a0c4b9b29e8b4e7619f1a0e19fc52d5cd768caa6b29138bda2838b0a22f919654995dd2d3d2ce4b1a9524ac448b326a1e222a8402248861e35da76a20a8a7a0ba8a7e0fd9d727c2843e11c8489234dd867f383c66e0461f22a87ce2e9440381ba2ca18782ea10087228b2861e8b288a62488ac22348b7631f8f6e3da8ee23c582f28459162462916e2bd8b4e29a833a1e88a4a45c951645d44038b2861e0ba87228b2861e22985c648984028b28c062488ac21228b763178a4a8ea900e4348e262bd92f1122c59a2488c7e3db8f663b88e4a845848a9da93f5122c23609e81c6122831e9da93a9234c5c68b288a63018c5e2e68a4a2509d223898f6a3c582f245c87ae2d546d38238c6a74088d22bb86d1187c722248861e3d1927e4a88ac2164a8163db8ee2845a76a4a14f4718787222488ac23d18b7649785929cf8f563db8ee28459249497d3124b49c7a4a74f471878ac21c888a630189223178a4a3d185923d5a3aa492e76a4d24f57248a8163d68f6e8238ee23d5a1169da92d93d1d3124b48f562bd8f863c58a69187c72222989224ba8b76404927e4a8912a49ea73e2248af63db8f6a3b88f1649786ae29a905e1e88a4a1878f464a350132b0924a164901271252eb1c888a630189223178a4a4ba927e4a8927a2b085922bda8164bce70629a52eb1c88ac249285927489013248a8163d6a08e3d59011493cf3649348cb4aa88ca4be529f4c48ac289b4e434b2929e4e4932a4bb8e424d152e398093894a4c51a1409139144c5124bd851e4c9451314085124c25187461834549ccd724c251870b98ded07fc1fe0bb918549be3ae322a24949ac942a6d525f224a52d496c7ae4ad52571ec92b148fc61e2f14e7349fa2be44a4d0b0a2a74d322c7b24c541431f6823e050469b31aa2e23428af654d4217032817616ba8de21e923e49596ee3b68e7208592ca4d1a71e1a6421705d96ee3b4a08e21e8c8a31a82162fd8f564b552571e295de26886ea84f523f40a9251395d4264f88e564ee515348f815e4724c8b05d892e4548c6a3224b534b2939a4ca8b524bb52534d2a8324b34c8b0349282322928548bc2ee48b511f4479261492c2ee44d50af9bc912d11bd0ae354909d119dc3a11b846610e9bf1491d2ce35492c1490dcf24c452374a88d524a548cf233917d37bca3a37b52234c4878e568521f44e878e47f5213499878e456520b24694013f9cfe60d647b71ed969d227c89e148a1c1481ddae672838273251476819f050a3c28e4515203480851e1409429480d3f2144940946bd1ae566850257351fb4c380d256751f78b48c6147ac4be06d84b5387d34e67d48c32308e1d473d1ce45351e747983760e09dee6099cc9479d9ca696836a60999b1478c5b6140952d474c36a66c51b775c9f0a0e09a59423d08e46d8d524e64c37149851a4c244e3144833e3d885ba30d84e23e04b5316e8af62d450774239075473cd5e45551c3172a72d46ecd4257551b7357908d46cc58a0ac51af147a6c9467e5a69689c9e09c518749e928230d92a1460cc8e398857d45edbce6eb836a6e8515f210a715454d48e03492a1416d1a64978346416514b1eba141451d59e446cd5656650fb0ba9169390ce428bc507741d92c1424d2f20cf932d423d38a350938d387ce1e57350774e3938a4c892e6395914d2cdd0768fd905e74882ee2cd8af67395077454915a28b895e2cd50671a5908d418d14e3549159417c2ee1eb9289416d26630d91fd415c77a1df866680750537a5917d2d1e41a44d43470d18b45413d2ce49d92ca4aa92ae5c390fa4ad504b6999a3a1f8998940be1328aa502b4d78abe4e6502326384311fac8861fa41ff44e913245485ba07f501b2fb907513ccbee31a8d3e13c501702e807513ccb7a13ca381404c2ee44c4fa34a08e57) (ReplayFast.packedGroup 6 0x2b78a9a17b93510f9c9f228197e9027c33255f80fe1698c8233f809e27d8a0e5fa409f42785a60cc957e4c196fa5618ac6051a76a2a783c60278c8233f9faa93b8be218095862b1a39200887d626795a24278fb2398958e1bb8b062bc991e244409f32080fe22ca76a6ba809e860a24217f8cfe2ea860218183e6218a1450f9c7ce0f94607008899a307839e055804a5c28661180c5eea6545ff008966a8f38ade30784322a6a01223d93b50f1cc8255c85a65668cfa530a65e463433300883c6252866e42796fa320833256387ba1b6a41e17f880e0548a4d17fd1c617f80969c943331e7833117fc022320894a60b87ba0d091c5105c3be73843c756187aa5be83335668a52568a122501a2ce54a41c34c38e6e503878e5674193008802618b4047749986a0e99e1d00fc0222ed8dd218880222ed804612f8d7279da93627ca1a625285a2359966a33d99ba43d86b200f8dd230980d2365a4c620b83669659d222bd8d523a49a6277d83767c540470088bb635c9e76a4d89f2869894a2b78a9a30f85a23598cf666e90f61ac803e3208dd23098176034a18a9868a1612599fa9659d222bd8d521e9403f51e85caa64402300896fa26840331638075008c1c230680226338031008c0223ef89ae2648ae692f91123ff90e21668aca0519dce6de4033008819218083fa6ef4023008804600f80320cc900a1e382ea975433310583c62238fbe0cc8fe217f86063faa46e3b68ec28718fd1181c1c226b899218145ff0708c1a064860292f98ce0fe9e9e3e44333070819217f89ae264833292f89422b690dd0ccc1c226b89920cc86072508bcd0ccc78e166841600889ae2648ae6181833216882ea4419035181c78e16689220f1888e3ef860a16882ea43590364098bf2142a4090f1cc1a3ee41c30708ac226b899231f8ada3ef80220f1860617c8c35181c192181860293343c70648606180a4ce26d8c1a2648c7e2f589ae00f9b7a7f390a61689f620ec83a279741c30708c7e40241c331f8c1a034910a4448d5631f80d2444859a306910a1e4817626d89922f580220118c9a1688212428833286481d681c9c0e0708f660f18cb1326cc7e03491121668c1a442879226d89922f589ae2b6a74531fccca31f8c99332cc7e55d8fc931fc03e26b85a63208c7d326c0d2a1f4c7f0e88c3b17297c930dc32e1824c1b81889a326881964264bcf2b6a81d182c9ae00f86092f2deae74383a678245231488b7e3b94baf3e3a236a3e4b9b1728f79255c236449895613f447f743847e7b64b8b0da9db92e1c5be2e14b37248a66d28ee91a28e9d7e0ed9ced28ec3a60f09e5d25dc23622a87ce4e08c1a26788162519e7a169a12a1aca316856819a25d84faa5784fd25dcb1280a8a5e5b343e79e6862643643db0f69ca60f99b890f6c3ee0f69b8d232c14e1b89835226d7c2645838a5ae400b50e9a3e3cb8009208c78e01d47836589ac60e29b6d1c9e6225f046b3092841684a8fae352878e0ba8a3916ac3b66e3451f1479a6a0f29b9d147c3c20ef9a75128c41684a824a147a84281b80d2128451f1e08d49128d2360bb9061108daa26b883866bc44170928d3a0e6a01a1c9439b0928d3a806908d092c4a204496fa818a342092a76a18780d247e93924b2831e147882a1ac424b04484a25bea06e1c741131718b8a044824a61ca3563809eea3dd863e16a8bca105832d092c1121718b8a169a4ae9238b16600a441044cb8a32085c604498721068e027ba842212c84b62f3841608141132e28112608423f2268a7a32891b5044cb9a2e285a681b811208f80d20828e922d1a3f6295831e344851e4199d1508fc1122e68b8a169a06e171839a2d189461f3a77e3208e928fd831e14786b2295978aa8a88a27458cca6908b768ef8b36092823e1f0880e88c46b329e80e6745439b2e285a60448b9a81b975a1638e92432a3f5044e76a04480d205d891a0e6842b4b493122bd88c90e6c11205d80d22e285a6171a76a08d8b9a9dfa06e25d86b28b7827213d84fe66b842aa8f84160e646b308da77e32080ea03d818e06886b2398857a10a821209e8d12335882125dcc8215ca44215f842a2428976066a05925dc91a21e82364368ab6334925234481c6727821203d80968b784fe0d7966a1d091c61e289768928ed24a6a4b24da41132e285a61718b9a9da82369df8c8281b87ce22a894694691de8c5818e068819a1ac8e6215f8aae55090562448bae5b38a7a2ee811296f9522039851e61e4bdb62882ae5c04baf2498a7a5b3a5be0ba83f629f831e5e94b9b3eb8b8b128a06e1c798729da84a281b88d635d8b8a0ba939a4e493466e192ed2e2ca7a50393c25248a7e2eb48d761c882a9da82361718c0615d904205a84fe068819a23588ee8018de637f85f25a24b0f0828d11208caae15a9af5128cd5e050e06e050440365e99860ed997d050c1422088c9a100a0628d08bde034817610b84a22d1a3f6a518e91208c402050a0628d080d205d842e))) (q (q (ReplayFast.packedGroup 6 0xf1dd620ef9b5d0cccac20fd412f2b086e5019c3c6168980216883c604b85a6019882a5804067169812e42186b211e854e17c85a20f1a1063158dc6019aa2209382f21418e169a5a0e20cc454f12983c504bc3c6129812d0cdc02200785cea68a6b240b412f1968066a88812e14e853504bc5a6196833634e806616883c635eaa2214d8dc6841854e15282726618c5659391ce259a01a8aaa6868fca81221188ce2068176034812e5f19261196d0fe0f1461766ba28914dc5361859e721179f0d185c53611d84427a8433701983c6a8885f27c4833672684761299fcd0cdc5a6168858a7e083366439fce2639fbe315844630b9ea67f5a01a1ac88964e1416f0b9816d14ddc967108446715428f9bd8f11019c2be01940e3168828d019c65a16885a656283c6a8885a61688d7a17c8dc68419f127e49fbe6de9a5e01989d20e382621a280e23698dae39e8e5e18585361f78c2230b8bde7f3465b36a83c5182d2f61e3a499180c5a2138dca24aa43c7182846e168aa2217c865a19884e20f1a6768fc819a8b786010f1ea2211b85a2182865a19884e2169958a17c85ea81386b2062819e06683569099fae0f187ae4fe44e316885a6562858a13888964c144e317c85ea7df85a2a688c8e8878d2a55c884621b8c0a13889ce7f58279198c46e0af465b17c846e16885a6562aa2219682be879465b17c85ea11b85a2169958aa8882be7df9b7a19685461ac84e24bd814655b465b168958605193050afc5a616882bd182c46e16885a6562aa2217c9f120afc6060af959e8189119181c5a207d46035d68b4511ecac62b095c111bc5a617a860211b847a527446f1818602169846e421860a341a0622c88e15182c65a423446f0c7860618085f2169aa227468502146846e423865a182446f169a01a11b460b169964659388d646e95d1181c60217c85ea169aa228fca04242394d61e3831e421964e1469d19180c022181aa2219885f217a85a2007819a3a881a2063860222f831e0448e92806a676302802e03f80f6219a2227f58a66398877a2ab906d181ea2219885f217a85a6181818a909860a0c79d7e7499ba242185020b186b25068abe50b466317c85ea7df97fa75583ae1519e41181c5f2168858a180831e181860a8fc8822a5d460b3a4a2de99d811333681125ad460717c85ea12485465fe460317c85a65efa7e65f08aae151855615489125b58fd6201894d11be062230444b70c83aa6a5442b05b82eea0343f72b194590d4cc5637aa96284243337879f120ee9b25010c07a9ed403b0c79d7d007c3f617c83f6169833200883f626e89b20c28042007803a265831617a835211290be2b6842a2b09ea67c4843e75f444b0fd85ea0c2831611b97fa26589b22b684e22b083f617a844a41e44e37a984c67c4446f0fd85ea112907a3579071112c30a0c383160c785027438e9e72a442b42d8d5e42f43f70c4831615c842a0cc85ee0fd8592163900510ae77e0cc83120c2831617b83f610a8046118843a741442b17b8e3617b83120c283160fd8fc210a9aa610e844a73483b26aa442b9ae830a0c3872e3f38ffa0c786b225c85ce354909272e43f70c2831602e9d427a4843e61a43e717b8a390cccfda427878e5ca41f756b870a56741bb261a45905ec8e290a40cb19a817a991409f00896fa32080ca02786b2169833207da77e15f93520a7829a38aa13e06e802e09c98d603441f7169809e1ac80ca0cca1225be85ee20a802e0f981f641a909641f846e0cf92050f9c0fe06681a25f8897225b83f60ba842907dc02220a96fa32086b216982720f180d231e81f67f5a0310f1d2aa0f19242481402f00b80ea06482710ccc0220c38356973802618b8271032c09e03280fe03a80f606681a20cc43c71d792d10ccc02232086b236f8aae0c485a65be8e6255081ba03490b27808a7a3288bd9032c02202786b20c48dbe032a28a5be81ba034a24288e827106ed2f64aa92d24c492421d78af6138927277d40cb16980ca32098022ab811e04c968a78099ae09c40cb2ab84d604c8c8209c99ae22a9882780409f02788b635c85a606e8fae54a891e3f9a9c653080ca0a0a2de5be822a95a95a242ca48a2bd827666e8a3280790d909dd9c6769838273140cb02788b635c85a606e85f62e7a95e53091de03280fe03d819a068957e296802207185a642790b256499ae3989ffa24a84d62ab983656141bb008809e35c85a654a85f616c88b6477909e817a0a609ca7268889406086886a08a8e1203f81a2012a56a364957e1baa2ea4c1958e297828a776409f811959a0cc957e5be8a9e427809e8a0a8be9da957256694c238e9529027d59a0cc957e9da957203f93065be95a216f85a64058a9e2fc95862b18146027894606e827609ca19617b9b4d09ddb7a0aa961506ec8e656180fe22c85a6337a3ce33881ba2b7a4de83c86c63b786523a2958d06eca9aa238c3e06ea95e09d409f0cc957e9da80fe5be85a63208a9e0f1809e8f383e6) (ReplayFast.packedGroup 6 0x22d8c5d075c3826784193904a06e10c85e5046e732389407305d80d249b406b7999c361f89e45018c5a29238252168811aa0885ea17c806a16280623f584860719fd61aca01a05d820a225938e3f7938a3ab9385018c252168811aa0885f201a80661bc80621ce872e1cd81927619f1a7e69fb607880727f189f2075407327b80720e1867e8cfa909075c252168811aa08806a17c9f1a64d993a17a9f862b6848e2a3854a7f49eaa2cb84c67f18b5a13b81d5078c252168811aa08806a17c81927c6993664e85ea7e180661ce8dea123854a7aa98f213181d71829571064c0661c6873a168811a094a82217a85f201a81e20508dea8628d0e06493060b3829a2d1a48a82941931128dea0d4848d018c5a20468252a08806a0188a9a83185f2315855217aa5620b685a20649d867e19f1a6fa9fc60b183864e8419317a85f2050c1e2168817610b91f9018c5a20468252a0885ea17c806a1628ab60188192078817647e9306246814210b860a37a866a4c483d64b4419376183aa6e0406301a85f21c98252168811aa0885ea6bf9cee799806206481e2075824e08241e3168858a03488969c0a9a256641d701a85f21c99afe73b80620648252168811aa089e6609485a2046a82217ca08a05d91fa44d842e37a8c56a148611064c06a09485a2046a82217c9e666bf9e1e00080661bc9c360a9825a06482720789e461c481d61c241e30788619075c90a239a72606880fe8bd41931689135046c5ea17c806a822825201985a21f3894204681929a78ba680d823e2b68d0e34b8d7a2a6872637681d6677828e21b8ee90a3c54a17aa94e82985f25b585a20a5975a2d19075075c5a235e85f21c9806618da0361f38842211884a22987f61a784863288541064c022604811a019894217c806a168801e0758a061fe80962b68a9a1c982fa06c81920a78049075c11a019894217aa08a09485a20078192075828e0d781961d088ee241890a0be85861d49fd5150db6e75c83aa79541db1f3a08a0948a0291387fe076848d075d812046806625085ea17c806a8228252168801e064a4260d781d691389ea1ff8a963fb87423ba81a214a86ee3a441d7168801e064806625085ea17ca0c25aca0ce49a87527339fd6075428f2a685521558aae89e9e69046c18a98f811908fc942a7ea44e207411b01987361c6872e25085f2822811a2a3a9c28308842211877a99d8b05046c5a290c80661cd894217c806a094811a913a0ce207926a021820206d819a075cfd608f411b00880661cba7da1cd89421f385ea17c806a8228252168801e37a88a65ac977a343a436802811a23d993263699025d285860b1875aa3c946e050946501ae08a09480661688d3a0a38dea19a8ada2a38a922a681d601aa822150875e17a818a046876e327411b0088086250801e40e811a18b476f96c980e59797391d7c06609485a2075a8222508d3a0a38dea2b68a96150880a1d0866a2298b562a68a8e181a08a00794d60c78fee06881920658c9e82c835e0f697d50b3e4263a082ce7f646173509489150cd3a0a38dea19a908e09485a2075a82222980662508b56181a08a80d8d3a5358eea0c798fa888964d076c85e3ba41d734e828e37a866a3278d3a0a38c5637a866a18185a207581da8418455076cd3a0a38dea2b68a9a2a4866a181a08a07643536bd885231641db604a18a31580661688612211875e150829a07641d70088d3a0a3844a822825201985a2007854a075933a7f5876e08241d700880660a3a7fa0d48d3a1128dea2b68a962a48a8e19a8606168801e14e854a42381760758792185873a3669af631647938418c55185c6160f89bfe644847271f46176a483aa70243530088d3a0a3844a37a8ada2a68a9219a8606822825201985a2007908e185933a05d81d61d783527f584327099c3200684728ed9bed1d7c5ea16146178628c5601985a2150854a0a69ab2604861221181db07680964938211184e03aa218209112c83e2178c590a3c6121d787925918966168825291380e234e806699da6868068c8e1738e16211886e2148a8e2b68a060769fd6152881a3cc817603481d60a38449184c0e21e4964625985a2094a44e34e806699da6861518852115861225086151d7d64682287a634ea6769a188521d747a71e49646168825291380e234ea6769a1a01a32385ce385884621b8a8e2b68a060769fd6206817603481d60a39c0d076c5a21618456239829a830821207682091e4d64634e8a0a2b68a8e9a1475f25980668a2861299da0161ca88661ba470b2818d0e3768ccd0f7c3de73483ea0fc9caaa229d1d043c19e06686c22ba819e06697865e2810e745819e744819a1b088423ea8b3a746410f04386c91bbd2061bb837647446ef682836e749466b008a08a2b689b22a38c85153c5ee17a854d198dcea0ef9af9153c54e196c65a0e98b95196dd420ec9ac50fdc3f67509ac60f29d7d0fdd62e0f083f5153c5ee17a9afe73b83bea6343f70ef9b79)) (q (ReplayFast.packedGroup 6 0x2ab8e62173856641596462448a6663f41db29e83f688f80ba2d08095049c0fe0388a7a068800a17d80f606692de049826a0d0a08a97483c689e8dfe250817607684d6173855a00d964660c84b61148ca207082127f19a8e10b41db049800a06685f603892de0d083c62b681da15343c72a681421534343008826a04992de03f80e229e81a200285f603d80ea066894a607a2f60d0881631e801e0279fde0c789760d597720ad854e02e8fc21318512745426b04992de03881a200285f603f819a23788fa23b890a2ab86da1b8854e5f88972076848e43d826a433879e43b426b008800a17d819a15380e284f822a3c0a656002809e2f88fc22d8a67635241db2b481431739645049c022002a6ba8f38ae259a81262a5aa1e43d41272b892de068800a17d818e03f819a0498a02050855a12d9832027414300281a217d818e03f819a5f88a661df85ce66f41273bca02e05040e3068818e03d80fe066800a1bd80e237a81262b78ef280b8a96050c77e29997e1049c02200280fe03d81a20388dea22d819a049876a83e894a26987f28bd953e23e88ee278a13d049c00a03f80f606880e222d818e0668c56318886e8888cbe049a542855894268b81d9049cc567f988b6318a222a3c885e2148dea03d80fe04988de2428aae7fe841d049c02231580fe22d8c628888cbe37a981e1d08ada47d89b22a6a75237040e31bd818e068819a0fd90da02e8aae81890560258a66152874a00a894217940970f183c20f29ab500ac1a2066854a1d2894294e400b00885a201985f2007882a002805206681a203f80f6063802a22d8096150854a0d0a53a27e8942a59a0fa1d299ea30088ee08a8871025c5f2168882a002805200a88b603f80663158c628888cbe1528ce601840531bb8ca646d80520e1838a682405386d9d2500ac542008818e068819a00285a220a801e17c806617a802a84f99ea2329fc22508bde15188d23f5814100ac02201981a20668d0215285a220a800a00785ea03da1fe06380fe17c803608a8f028c0864a86188d2261898a508a5d20e8917a0b18491002c022168882a00785f201985ea1508052002819a06880fe03d818e1528d025ec802a02580363c0a3021928126861898a88896460e881b641b409700880f6168801e84f99ea2329fc225080e22f78546084845500ac02221b822a049894267a400b0148542168882a17c806617aa2de09c800a00a822a08c826a00885a200789062438d025fc8196025804a155813900ac5a217a806617c882a150805200282728b7828222a802a09a99565fc426b34a85a6591402b014a14629e85a217a806617c882a150800a09ca2de00a803690481b613d835613b8d2a2a7826a3e944ef2aa8c8e09a827d049cd021d18d2a8c084ed002c02209ca2de007819e1c1a48a00b893a08a84f6851835629e800a25c91ae2cfa6a9014c022168801e01988b64778052066880e08a8281014c54216985f201985ea168805223888e625088d6049874614a80fe03da53a179e302315452b22da2de09c8282a21822a39a412722d81a21f0852a09c8eeaa21a8f266b899a8bf405315085f201980522418d025fca9d6068852a09c8cbea214053008806617c8542179a71a16988b647785ea168801e049882a2ff8c9e1818b120c7861a1d28aae1b8849201481820fc83e26e3461b47785a220a81a206582828c58856218835618983da01445e722d899a1b7a9d61d2852a3ba454b06687ed150c5a601844ef8619645131cca216384870398a5a4d04483692a65e29e865e1cd872e448407716680d201d426b5e68d4a09a8ded118c2ea00c42a721a884a88b40731188d1210d98327f58072396825108bc5123e940733448202021801610d98327f589aa34e80720e8854d01ccd1210d8202212809660c9fd601e8462094aa26082822e35a8d7234e899e071886e21888561209a4a90882a601c851203491ad01cc17610da8c201c85310a9c2a63e98111118cd12080843660c80864369fd6005a6410a9c2a67ab43d7144920209ac2ea46b403310d8031080c436344983206d826a08043670f083ca6aa43538a290d909acd1210d98327f581b60f5826a2128212a89926a9a6426b00883d611884360078d1260c9fd6324835206d82320128136250884aa898916440826a08b886e421836611fcd3aa21846b99d96450d9c02210d801e344983206d804a7f58c920d9811e0f9857d0d9c022344843660c9fd62678366440801e06d804a436855a11e83320ba846a40a85be0a9904e683a8567ab446b43683320ba855a6388b6e9fd8ac2390446300884360078d1260c81b608c99ae01243d700884360078d1260c81b608c804a7f58c920d483d620081370088862215891251d813643643d7344843660c9fd6324835221888563768d1210d98328f39fd50d4c022007855e398823241142a711f846a1189d510a3c28e5e1988611698410a3c28e5df97b50a3c43e11c985908fd88e5f0843e61841e3) (ReplayFast.packedGroup 6 0x38810a09c80c234e894a002a0e61279ffa04a8a7a9b380f2088412b2528ace030810a038800a34e85f6a7980065f68c520438ff20d099fe0f18e3e0d5a5e610880a20f5410b04380c234e80e2002810a0278fc2352a01a7a6a9ce08b410b030800a042410f6fd80c234e80e2002832e2828a128b78cf211f40c3038800a04a8c5207c97da09c81e60308a7a9b38ca622ca14603c885621a81c298b80570438056a15999a0da99b5015e6c605883820dd9a9e0f283b2730805672941639b181620ef83ca0ec99aa0159991058d9420da9945043ce1e0d98162043994d070c022067880e97741630d9810e6aa836e6b2410f9b183be0ec9d1a7348057997805683140c305885ee04a8c52038800a070845212084860df838a4439d0e5e19caa0c388760439aaa0d983b29aa80c2734410f062810e6b99b91121d99667d83a60ef83c2673994e98fa6a9120c452070816217b812a31480e2002999e0e383860de9662666998e0c3887612099aa03099920ec9942062819e659a1f66b9448300280e266683b6664987236f445307080e204a97da2ba97ea0d041c304a81f2038800a07099fe0cb898a282824e10b83767bf9eba0f283b66c6a362784442f6949a160f283b6656a362678424f76e9de60f283b66b4a36276441c305885ee038812a09ca2de314800a070824a093835a36fa5e60d5a5ea261899a08d80a22b78ada25283c610883d7067831a0e981d6784431b7389b9a75b9f6e75741d70e981d5093d87204a424b7ae824a74c423708d9d6a0e99e5108dc3c20ed9ce1070c496a5286f9058c12a07c80e200280520cb898628289fe0589f567ef9f0a0ed91e61a19e55058c12a03880522ba81f20cb89fe5fa97da0d0412b058812a038800a20a805217b81c2443831e08d9eba092c382685423720a824e328416304a8022038800a00182728b785ee0c9801e00b81621c1880e24e822a13da1460d58a7a0d0841d058c02200280e2001802e09c801e17b808687f832686588aa8c583560f58e1d04ac2360678162038a1f605884c604a4237058812a038800a092823617b84c6093c0e209c800a9da97ea87da14688487c2319807202794ba2b8958a295a6aa50291e2667424b2baa02686a97ee1314237226878219683f60ef99b25ef9cee0df80c27324163038800a8418a7a9b18162070865a0fda65e83187c202781a60c7a56273b41c329ea76a9b1869684180e200285ee09ca1467f5885621881c243699822ab83a2069a5c20a7a15215e87c23b18c8235d41c3841800a8318cd201c809d058ca7a9daa6c61a5a106038800a120a3620f982727f5857104ac0e2002812a05881c20c99d71070c31a0f0a4c298f9fbd058c0e220a81620e983c207083829aaa63e78441c3694a63e6784163008801e17b80e209c808687f882a8b7818a7459d466e682c648082368c584f622a893904ac82a5a9a23e10883b20ef9ce266997a274580c20dd9cbd042c0ba385858e3c681c1038c00a06681a203f80f606380e204a816204292de17b8d3a093827a10b824a973442f0bd842e0ef837110bc42e0de9b8a72c82c68488a7d10bdaaa0ab8485093cd72822a5d20bd824e0dc9aaa0fac37a6a743730e183726b242f70bd838688a42f772b837a742424f0ab83b20ef824e72e9b8a72990f22a6a75a72d424f008837a7449d0e7349b920c482c60faa1fe3ae93e1042d2de17b810a10b416304a80e203f8a7a35c8769042d2de0938422114841e0ab83be7519cbe6e683ea02b82c604281620bd859e3724453973a5d2822894a25d953e8bd84d623b83c634844236cd9aba6c696fe5c083a60da84220309ad110bcae259a8d723379a4a974977210783c66ae9b1a0da9ad1107deba2e29d310f1c3b20ef9ce25e882b5085dbd20b19f1d04ac0e217b8d3a03d80fe068819a002812a4368aae02582161528d025ec98361d2802a245894288f864a262898e1e183a2255857a00d84320d08d6e66f8b3a0d083c616b8c8a3ae92520cf85ba77443c7296933e22e8a5a16695fd0d0c486034827b2968a5657e4217008800a06681a204a80964368aae0c4968a03885ee06380f603f80ea29990561df877a35aa062a228d1a210886a213895629e8e62244827a88f857aa3c8b3a4408ca2855894d025c0961bf412b00880e217b8d3a06380f603f81a2066800a0c28aea984a572986a1fe1528986284989a974812a22d8d7235b95069d48f5266f88665498a660d083c6421833240a8f4a08543c77e79de20de9ef10d0c5ae050d0867cf82ae6d7412b008a6122848aea95c989a066898a15280e217b80f60c2a61a06380fe03a81a20028142398834235d894e323812a5eba6490d0caae05d8aea9298c8241597ae09aca6672081da2b194d9076df3a0f29b59050c142910a2ed050cd76049c02246040e306380f603f80ea068819a00285f603881260768aea984a5721528a12314989a33c894e09a814229e901e5369e566db83b27d5426b0088312)))) (q (q (q (ReplayFast.packedGroup 6 0x8628c562898ced014c02e5be80e6002802e4b086b24ab8816027894622a92464b390b24b1888e14292a68ad8f823e286923b892b26eaa2824ad402f008800a00b80ca01488aa039962653591de02c80728a080764ac92ca4b392c249d888a1ec8c6a1aba52e82592ad01dc02201488aa03280e602c802e00294d6961807646c8596191a72d01dc022002802e01480e658988aa47780ca02ca58601d80730198ae201c407700294d6039a28284b807603ac93e04640770ba93a9014c0ca00b8052034800a5358136543907238980763d6987221da08e3368699014c02e00292ca5c392ce4b086ae84892ae49d85be01440cb17185b200b800a53580520328136034950e4768699032c022002802e16c85c601487ce22a91de039962639880ca2b8848a25080ea96f848d032d62603988aa47780c903ac022250936222a91de1c18e6203280620bea59296e9711032c5ea01c405353592ca4b092ce4ab92a68ad8af62488c6a2fd8f869458f164ac833a29a80fe3fd92b500bc5ce01480662b88c8e9df81429b8802e07c807208c80f247780ea81380ca210884609c87c629980c68c780965af8057125857100bc052019a77e2b8882a00b805600580f69c9a2de02181b1014c5ce0148143187a3421ed9125014c5ce05085f29df8c8e9b881b607c805201c823247780ea2108846031a31e065818a5af97b215f405306d81f21738c8e9b8814217ca77e82281da049a36a01441db47780ea03288461aaa31d014c022822a0626928ab606da65607c85ce05085f29dfa1220028e62049804a203a88e9588ada89e85d63b3805203f81a254f891607680d242092b1076d2c254393ba166a50a08541b705085f232385ce20a802e06d82524d484d600d829e8fa41b7173a77e015801603d81528b781b30d4a31d050c00a81885ce527a12280685f699d85a2325806221ba2de302a222851854a7f58cbe3f5860104dd2ce0349511039c3160c2801e07e84b101cc0220158072039819a09c915e07181e60508049039c02201c805603981c6079804a04d915e050c00a05080d254394aa2b0859a00185ee21d9f224ee85b661c94cd050c17600292ca4a992c204e88825b68af63b3a0624b3413b1e287a25a3413700880e600280fe09b81a2063a09a04d86e2152802a5ec813a1b38e96025a23e61c855a05092b21ec92c1050c0d24ee950e52a94ce2ce859a16d9f2104dc1a203f8176002a27e04d80d203081a205041374b292b64ac8abe94f40e705d800a09ca2228c281a204d86ce0cba61a1528a120788ece06c80d204a80e60769c8106cc0c24219c8104dc272068a30a00284be025a302152812a03040e31669f21030d4e21ea94e901cc02201597da22a81fa85580fe068819a31b886a08a8e622f4804a98486ea12c8096436856e299894204d4057008800a20a8056066827201c88aa07aa3160128e62047a2c217394d60f94073066827220a800a084893a08a81b2422828222d8bde60c84e1015c82a00290da2ab807209ca222068809603080e2015812b0349259038c0fe152802a8c0a23e0788d1232840c320a90da2ab9a820304073008882a4368aae00280e204a88aa4df8fee250874e1d28cbe06882828c58072138412b66b821206c81b68e585ee17394d60fd40e333a882a4368aae5a280c266b82122aa81b2a2c40c3008800a4df80561ac95ea03092ca49d92a64aa85922488ac216d904e1739f21030dca20ba858ea368f724eb405742194ea54392c253085923dc40532a6820e09ca56213581a61ca99ae31484b615b8625002c00a038805622d857647782828b782720d5822a043945204a8052030831e08ba1d2027422f00894520ef83a60da880e0dc84228318a9a65283826b840c30088052038805622d91de09c85760d5828208aa2de043800a514812a08b836a20380c20ec830e2a6a27a83181e10dac9969d0430f6649ca60dd9cd108bc02201480e201588b6477827215d83560a0822a8b7810e002945204a88620838d722e7a1d22529fd6007809e0ad880e6a980c210e83b27344053038805622d91de09c85760d5828208aa2de043800a514812a21a8ae2361966a8f38d72468809e7f58e128628eea17d80520c78fc23bca02e31998165cf81961ef83da1908bb904ac16204a808604281c30f29d1a730837666a41630f08162680836a67041630e0836e768412b0088162070837674683660ed812a73441c30089cc20f283b6030812a729416300899aa0f283b6030999204ac312999410f541a7ed042c0c20f0995e0e09b1d030d9426a783766aa405703880c28b7805634e8469015c10a03897da07c810e0308d3a002800604a8cf20158e2e09c8c660584057030810a038800a34ea9e6083827207997da07c8c520438a7a9b3a61e92a88b203c805628a81c1058d7ea0d0a23e87a823504ac0c204280e2a7982725f6810e04a8dde59aa65e5fa835a058412b04280e20838c5225282b604a41630d099fd04ac022) (ReplayFast.packedGroup 6 0x3da8e323c585c63808b4a0e483860f340c31748246949a09e9cb819606297b2301a08aa8c40b3590959e52285de574407b01e948a556a06e172946276695d101ec05216691b201e8e563898f5a823869a16c86822c48a5e7b0407b7b2986a35da97a301807a04d8246949a09e05484fe360819682297b101ed3e22b08af68839ebea709ec101cc00a308809e01e80b203085a204f8d3e0768d7601c917e4a593ba16685267b2407301e813e31a8d3e002807245392e619e92c101ccc22076807a04f80c20028c161668d3e0b991fe46985be2e1807210981763ce8b768bca0ce48541db01e813e0308d3e1688bee2568c220028d762fa907624f859a00198c238981a2063819a3d69b4682382a243086d2297413f03085a230891c24e2800a9804023008813d071c02237541b7008982d06cc02207b41870089339059c0222584143008822104ec0222034137008a07d03bc02203b412b008a261046c02230940ff0088e6103dc02287f40eb008a051036c0227f740cb00889c1012c02201240c3030807a30880ca4e2959e5918031032c00a34f8052453930622785ba4b940c301e800a0308d3e014914e4c1807a0308b7e34f901a8ac8f3d030c00a4e29262574a06e53940b302c809e03285ca008800a01e878e12880c20078d4e2fb868287f80da4c391564db920a83fa42605d884a4bb815a25086363d085ba1d882a64d140db002807a1e384a203080da44d8b7e142859288940db01e8c6a904800a1e384a20308bee30885169cb858a0368ee683f81762dd884a21f40c32fb913a4ca80c24bd40cb02c8c2216891c102cc09e032811a002807a12880fe03d911e0ba859a03485a230880ea02c842503ac00a3538b7683380ea45b411b002809e01e8d4e03284a244e915644aa13a3e08ec20468b762de8176833913e8bc912d046cd4e00284a244e912a84e8f823b0888e87c912d03fc0fe059912903fc88e44796aa43e40f790b916503ce1e69f983ae2a840e71969e366bf83be73b40cb02780ca0028f2a008809e039892201e8d4e2fb8c220bb80f214582f23f18d762b0863213c928605da0ce03b87ce2508bd262384a903cc00a12882f24a040e7002871d032c07a002871e2fb80c331a80c101ec07a592939a0028a4101ec0ca4e38c2259180e600891b21669116002926635d800601e82e640f948d039c0ca4e3859a308964646c800a4998d7671d825a7b240cb00280ca4849d21032c2ee0bc800a12892a24cb8516172800a128a3d235689221a092cea7f9371030c592148409f308800a5918d760198ae202792325809f62166914102cc5b29cb409f3088d76591809e4218ac20bb83321e39359027c09e58482f24d6409f2b880667d8859a7c485264ad407796b921a29691a901ce08e8b88a89014d1b2166901500bc0324e1400b002802e01c80524b096fa008800a41c979a18887e60274053002802e01c92c2014817652a807603094e20328ece02c94ce84aa06e54496b631040b3008802e002805201c92c205d94aa01d80c20328ece41c84c214c80b207c85b216da1fe4ee40cb008800a41c8d72188809e00c8c7663490e628f40b353894aa3b38c4202c40c3002907222c80fe9daa212851827245794ce4ee81c603094f69fd87be5e740c30a285b608689320578afa37da36634294ea2098df29f182a501dc022002807200b94aa41c92c2014878a01d88b203fa76a884a14603ca1f609c820e45786be53393ba218822a27e80429778aea938947e16d8212203a7f623285a218894f60ada57a2be854e7539e3e0e99f2501dc78a00294e2030879e53d86da907807602cd6fa5444077008894a0029072341803202781f2995880e8bd4073008805205d802e00280d284886b221e891a3f392764ab807202786223b38d622fc807635a92ce16f92a62bd80b282488b249540b30088052034a12200292761ac92ae00b807635a92ce16f8fce01c809e1888ece2fc8d620898176246887a25487ca3d88af63e0a09220d812a1e887b2194894a4ae92b204e947e06140770088052034800a1ac92ae00b8fce01c809e1888ece2fc8d6207c85a605d891a21e89824a992b222c80fe8c280f2457a7aa071804a9fd813a4ae96ee1d58ed62929ff28b597e901cc02e169807210d882a014802e00285f65be80d24a985b210d86b24ab8176246887a49192ce2fd8f622bd8c823dfa0927fc812a1e88bae25292ba157a812858407301480d200286b24ab8176246802e34e8d7235a8ece8eb8b82071a30a2d34053008802e0028bfa20580e6589809e4df80525be80721ac95ea008802e002807617c881602780e64df80525be8bfa58980721ac90b25e689261638946118a8c24f18bee14286324ea8c8203fa1468a0a18209ca24251d82024eb8e6a17f9e8901dc02200b800a205809e039937e01496fa2fe962601c86b242c979a16380767b2951a57a4077169802d01cc02216387ce00c901634e846e5e68bb22c08f36950844a)) (q (ReplayFast.packedGroup 6 0x238a1490b2c0c601242bf35e832692387450acd5620ac9cd20f09e150acc3a60ed9d190a2c8fe23e828a1e6989d0a8d9fe0bd82a2058837e0e39ca90a8c16267f99960de998d0a7d856110976d0a4d65259589110a2d90a64189110a1c0728fd40cb28880c9064c88e30a8c2e3bda46d03bd23e06480ee061428310684b1090c552090426f09b847210f985d09bd7ba1119781096d88a1169789064cba2833415b7849efe0ee9b1903ec0fa168858a0af800a01993060648f2903ec5a2162825a1e3829616985ca0b6930e056817e24892fe03e87660af8aee2b0832103ec25a1e385a2848829617282da4b4817e4bf9136224a06e18285a64c3922220c80f909acd7a1d3426716884a61e4425b168824f0028f29090c286189423b984800508bca0a39940fb16e8bf61e88b35026c24e928809a08b824e0b0825200280fa8da8b120e6908e32b9fca2b08f9e4e6932a1728ebd026c22e2c4800a09382c2026823a252825203e908e32b9e62063818a0658aea6df87460ec8062001423b026823306281962ba802e052c7461d08a0a1b78ad9026c22e0c2800a09382c2949823a08c809a212824204a813a024807e3e681a61e2802e1be825203e8b1205d908e32b87722ef9df5026c22e2c4800a09382c20b482de239890a09687c20998092022809a01f874e17a800600b825282280fa82c908e32b803e0529b7d099c2d224288e62ba832e282a981096c90a239825a2baa612282873d096c90a23981a698a8aea1cf424f093822f1ee817e1b683fa907905608e823208b886a24d424f0938cae2ba802e35d830a09382c2094839a17b80f6024a9fa05d807e34ea0fe90982a605682461dc8b51094c6f201c80b1093c2c21e3802e01e424709193661e7933d091c7b21e8933508cc14e0a4a7f108bc30a012813a026874108ac8a62f08c6d089c5c6380422302e9ec901ec6f201c8079064c5a20ac85ce9098ad61d996be1378191086c18a909421731c9199080cd4a1638a9d07fce0a4c141f335c8b5907bca568fd41af46994ce1459509052c3b27879c3662f9e560e382ba44b403f68899ee0ec996100bc1ae169814a00fa10627f9e7600b81ee077a6c62c59fe2910402f172802d00fc02e00f85ca07bc02e169a29900fc02e05281ae2ba830a16981de33c8e8e35c803e0b582da03d884a21a818a065818e05f809220686be1d1826a05d403f16981de17b8cf100bc14a06b86fa169802e95ca61a984898a2848cf235a99be07b84963d79e7607e85a606681a2002a3f607a803e29588ba0939a8e0cf932107bc14a169802e9848a1233c8e8e17ba3e100bc1fa05281ae1be802e2ba85a607ba02602484967e09e760cb8cf2261898a27189fe35a8b0a07c41fb0028e9107cc5ee002a3f6295824e10b83767b39efe7b8914679b9f022ae85fa2d784daa84826507bc14a06b86fa00b8aea16982723ca8e9279d8f5e602a3f607a81ee9898aae5be803e56581f100fc03e05d41f309c905a661997e1498ac60f292be6b241ef09c802e3ca8f5e07a814a79d8e9206b86fa2ba85a607b84d259b898a2848cf2067818a35a85ee1b099be0d0996a09383766f141ef07ba4a635a81f107bc2723d781ea05d980a3a485a607b997e416803f034803d052c1ae1be8aea1698a0a923a62a994832e98480923d7827205d81fa92985f635c8cd260281fe3a481ea07b814a65f833e41680d244e41ff16981e507ec5ee07ccf5e05d8272169800617380823a481ea07bc1ee0ab82aa6a19a7e0dd993d07bc27200f9322453833e143997a0ec9ac900fc03e748960a21e81fe8fd41eb73f80d296541e73208c39078ccc205241af81b81ae076c5c638086867ba41af00b882a3ca402f0c285a610da9c6923a1060caa022809a4ae34e8d6a35c8986263801a18e817606b843232086b2008802e00c93562e092c22b190a906bc43680880160ca898a92ba0260c9a48e1698aea0e885366ac83b60ee8775059d292140851a45a82ea47f415f05480f504fc5a633c413781b82962e640cb2a980c9030c0b2030938e0029c51030c0b2002813697f9c723d680c104dc0b2170800a4e1938a4238c6a8288f7e3e2a07a37e8136453821e3fe93061648eb29cfa82e05d8b7624588c61f388a63cd96b2835a4460b2863606ba87a05781664d94137002914e4e2908e31aa0a23df9ff204d872205d888624b86a104dc00a41d40c30b98e2649840b301e80b2002a06e41d40b34a5807b01e80b2185948d02cc5ca32780c202c8d3a1a08b1217d8af6002964e181a06e57485ba1419ed5030cd4202cc00a593964a3c6860681b86725758b122978506172946248e9da501ed1b201e964a523859a17286820308b12297946248e9dc101ed1b2002807a498917e47280c23898afe487407b46c807a54393ba52a80c23898afe533407b00c91b201e850e02c859a04d8e5654d8e262b08af63da8f1617286725188b4a2c4837a7704137014859a46c80c24f88e262b08af6) (ReplayFast.packedGroup 6 0x2805617c81e206781964368ae282287ba1f086aa692836e01da26a29f407701d82ee942827a54241e335b85ee929800a01585f20788256066818a0af82ce82286aa692822e092c3ae07e824a67f81d60d79ce275b9d5e6e680a27db42cf0ac833e0c3822e3a4a3f60b18392058852698786b245f42bf062819a0b682de243884a21a886e34d8e521b283fe0578ae2299842d095cd6e17b805617c97fe436a4a68229a4a0db8233002822f07b8e91078cd6e17ba4a601585f207890da2b8a08a1b68682692a41e0db835e0bd81f9078c5ee06281e2112a671078c5f217b805635b819a86ba4a600281e22b8836a0548125078ce9207b8162649839106cd3ae45c8526515417f1b6877a9f68a36103414b78f9b520ea9d4d050c3826c340f77529b4e0ef9f21038caae3458aaa0b340cf2ce8b2e0f5409b0d9a23e0e1838e65090ea0f299a901fdebe0ee9b0d015c00a00b8aea06c85ee17c8d3a014807e05f8056455912e2b08922a0c913e1f080ce152874659b86c1015c5f217b81b201f817e1ac80520028d3a01580e24ab85164b18d6e026a575038c6b2149850e4c98d6e0269671015c6b21be817e00b8aea01592ee4b592a62b08922a0c92da1f082be033854a3e5849666140cf1f08aea98a822e4b78a0a052a7d20a981a60cb88e60b59665015c02e0158de22a58a92033a4420b381f9033d2de282832e004802e3788a922a5822e05f830a910a88e0b38232050996a03382ee4a140572ba854a1008056809407f014800a00b81b217b85f201f92c245392e64e280e22b0a72e4e1852629580f67bf89fe63a40f7378a6c60eb407f01485f201f97fe026407f014800a00b81b217b85f207e9cfe038a6022b0859a01f40e3308846101fc1ee01fa62a0f98de29b193dd01fde2e7c89f4a0f88a467d64053002802e06c85ee17c8d3a2b8807e0148d6e038960207ea3f607b80f6078922a498914e051859a6ce966e7d241e31ac888e05f913a38e912905fc0d2910832215c40f773f91be3e7913222387ae1a940e300b800a03886b207e86e60bba3f60bc81ee248928a4a0852645240e300b8ae2002908607ea3f607b85267af9e167bf83b259b9b1d014c02e2b8800a9cb80e203d908605f803201486d6077c2e65228226395417f4b992964e3a78e170a4ba7de99be13440f700b86b203da5763bb9d2296582ee3e840e300b8ae258080e21ac80f6455915a28b913a44c895e0959df903dc0d2229a4420ce40e347292624539052038407f00b85f217b81b2a2085f217b830a03d807e02481b200b8ae2100800a5808aea077817605fa0fe21a8aea0c280f602481de05d800a00b960201f8ae207886721f18a6672041e31af8196909417f21282de0b5817e065890e7208a661b0845222b8e51077e38620741b317b85f22ab81e22ba802e60081da0dc81b2077856e0e79fda0b3884a26f439f06c856a15b980207681de17c85ee0dc800a9898c5200b8aea078a50e2ab868607e812e10e881a22988a229e81ee0e79de60fe9efd10ec176253897a24443fb0de84ce7d29a8e72291390e7ded27dc837a77441b317c85ee0dc800a9899802076802e078a50e1a1a29a12ea1522849fe2984832e2da89aa0e7801206c8bd635b8c4e07e81ea04b843a66183fa0ab913a2579dd6456412f580812e42141b300b830a0ce81b2211a31e9cb4373002802e02483720cba15226283a204ca4ca15e833a32388a69cb4373024849667c41e32ab868617b85f20028aea00ba626994980215287461d397f2076878a1ee81962398942854a4265eb81760778372005832e27f81e10dcc5f22ab874e25081761d187c206587ba1e2854a00283a2262899a29c81e307e81ea10f81e25fd837110fc1fa00285ee09a843a10f8ac207b8a561c7846335b80c109ac2ae0f2998645391565a48881070caae0708269116dfda3458129114c84622ba8ad112c2de242a2710fac24616383ea1e787b256343eb55f87a255e437368599f60de99b50bdc2f60dc83be0ec83da0de9ca50dcc3820dc83e910fc3ca6c69ad26d29b6a69c84ce32a82c650b443b6d99b1e0de9ad510dd87e0de97e50b2c85621387da0b244170258366105a23e1ad8109105c37a0e19cc22c79cc50cfc33e42e430f6ee8e060f08415058c2b25148162109830e0dd83b6730442f312842e0ed83c2737442f79283a6758442766483b666a441716a9bb90fedf4a2ac9a190f9ca0a9fb43af7849eba0ec83a66c6a62a74543670d98cb50dbcd260db83b20eb43db7349ae20ef9e050f5db727d683be75d43cf75e9b760ef9f5d0f1d8aa5c183be5ea43af0e99ab90e6cae22a590f62808add0e4c2363c243670d99b1e0ef9d190e0dae20e99aa9042c10a514436f1059af10d0c51e40c401b808832a00690210cfc33e0ed83a6752433f73683c278e41c313580168ed410b042816207040534c18052567433b18f8b550ccc58a1194323195a469032c3120324317374801d0bec7da35142eb))) (q (q (ReplayFast.packedGroup 6 0xec9705013c7ce05d80421e288567ff890223a884e214883a01387be0b4812e09a9705014c0be03885a202c805200140e30388113284a611038c0e2040c84e20e966e06686c5038c10220e884e04486c627f80be02c813603880b202f883a21381121b189fe168811a01b4137168806e5c5811b03da02e0ec8001044d2de02f85a203d410b5c198aa0ae976d041d6e632a971503dc10201b897a03d83ca5c541031f3817503dc06e25e83ca038d6c21f896f1033d6c25c5845e5b740bf213883a95ca1061b140b31f0884e20e86be98686b9028c0a20ea83b26fe40a370a83be6fb409f5ef97c2244409b00280971c792e1010c0422b840571728d15010c0422a68ade0198022015a50e8f385f628085c6135803610ca0e625199ae11385ca093405700880422a68ade280a50e01985f615684b5010c0560198ae2010802200b80e5015cae200b806602e809659a8ae2010809e3bc8056028809a2cc836e5f8806634e966a9ae8ae20028a6e82c811a1ef804607a40a301980ba015a2ea2ca8a6e0db409f01080662b889f20db96fa026c04201980ba2ca983a015409701981e62b8405719883b20e99ac1011cafa32b8f0e2974043066a62a2b880423eb804259a800a813818a692835e9498055010e63e010966a2b8800a8139a4a0d78046a3f805707b81f9011c066008819e001a04e59a835e0e68042692818a002983a1df80465e6820202081ed011c5f61bb804607e81ae085878e1eb8cae7ec404359a8ae200297ce0199e1a8138d7237a811a0e68ef2193a0de071819e062877e0d780421bba4a207e404335c800601080564918cae09d9ef60dd9a45015c0d20aa8a5e721404335c8a6622b86be2198c5a8749cfa0cc9242034958e1e5958500ce6fe574402b002809e583922e51540270028285008cd3a17c85ee015800a03d80223088d72009802a01090da0cf819a067818a0c382c600c8e92025816100cd48e4a5917e00c81de5d640971aca61e0d8a5ea0e4a98602540430088d722b8a08a0da85f217b805603d8c22009802a0028572010819a067818a05381521cd817e2c4809a82ca0c66058a9221682fa3c1409b09286c2025ce9243a8a5a064953a73f859a96540438228e92010836e050a5d20bd40438228ae282ca0c6313a0cea2381b20a6a98a3d3402b0b0896a00a8ae20daa08a1a080b205786aa1e38cae052a44283f82963a8a976215aa1a050402b08690d9009c02201585ee17c8312009a412345a0fe116813613583a28a2a426212886a262899a065818a02580ce88f8c4e29c804212f40270088d72002805617c80262b884d62a68ada89e8f3693284be06c40270088d7203d805617c80260028e9200aa88a55081a2042402b3a4968a00a812e0f183d6028809a36e8109028caae06381a2415809632b8a5e0bc8e9900acaae028802a068810288f40a3026810a1e199da84487c206940270088d72002805617b85f2066811e8d8898a26689aa0098a7231380a2038815236580bd038dfea02fcd1212f8f29028d24e0559fea1a3402700281fa0a896a636f835e02f816a8218be606c402303d800a01585ee17ca72e009819a067818a02883122ab8c82935a36298f9056909898a26689aa9b180e2813894a311802207e88ba0a88dbe1ac8a5e041a4c60a08be1041ce0e202a0360fa84c67e840e39b1899a0d78105028c026062819a17b85f203d800a0158d3a03881e205c8112028966a997a04e0d781ed028c0f634e80e217b85f29cb81720448056009819a067818a06081e2331857e15c81be0c5800a05f813a2c480a207c822e43a83ae075831907bc1ee67f41f30098736062819a17b85f203d81f29cb417317b85f203da72e0158026066818a03881820788cc615f88f6240857206f8cde0c5800a2f281721cd813a08c999e07cc1f229e82a697c423303881f905ce65e05c999e34484be46441e300282cd060c0e2009818a06685ee17c80f69cb800a0158cd20b340e317b85f203d81e69cb402717b85f203da72e002805603881e6060802501dc07629f41430db90ea05083860e983d9050c1e20ec81420e39941078c3da0e39991064d96a0e2838e74383de6e441833348cc608b836e9b18a7a66ea65e9f4862a1f0819206c91ea25fa4c6081818287341b32c38f29038c5ee17c80f69cb805600280263348cde3318aae13580e200d81320649af69118c527804193932897e3448f29009d0da009a23e08b8d16909835206581030338095009d0da2ab83662e4a6c629e83a2660a5c20098d160d099263a4a3f60428416149802a3a6915245f40f7002805617b85f29298d6e0788aae5ff81029b18a7a8d89982831a5c263a83420d98e5227da18e04b80f60f583ce0b183f206c93e24f993da1e88191040d7fe9298232040819a935a63e1788dbe041c2a207e4103002a23e1358a9a2b8a08a00981062b686f20d789c62818e92108841e67f83be0ab8102756866e39f42335ff8231078cd6e17ba4a6) (ReplayFast.packedGroup 6 0x150800e168801e00880fa02b85ea057809a00e81f902bcdaa003c00a01e8022168854203c8d7a84185ea1d1800e43f84a609987c206580ae909807502fc38e7ef40af00880fa7f18476723407b15080fa01e854604280ca115828e15585a2019800a02b8942082407b155853e00885a2169807a59d8d2e2ff83368a28bde2839196019407b01985a601e85a263d81c2a6a89420058d9e0e8407b01985a6154853e168801e00880f626689aa9ac8d9e061800a25a80d659380be10a82e601e40f701985a614f854603e85a2660a3620e8a42603d809a2b084e9042c5a26004107002802203e85a231584560828612300924e01941037029c2e0e99c6d00ecac200e40f700d99ae39a919501bc9d201b40b302c9ab20ee8535038c7ce9f740d703e823e64b97c2151983d02cc0b22c640cb09b80c9033c00a08240cb096984502fd08e6388e1502dc00a3c840b302c9b0a1109b2102cc4761179b0101bc68a286806e29840af14f854609040a767ea61a12f409310983c20e999e501fdf120f29b25017dd72732837e66c400f09f815a024800e0488dc60179ae20ed9b0d017c3ba0f29e05003c09201f827e016868a00380ae0ee805e0f29d8a3a19e0636d85a203e90fe0ca9c262618d826ec80a61c581ca03540af6b29ae20ed9b0e168832a4c6a021003c09201f805a17e89ca0bf8a1a02a8efa02ba9b202c9ae20ed8a860f483966c39b1203e853a0039b0102cc09201f80aa0df868a01689d6017407f09f807e0ee83ca78380e2781407f09f9b166b880e20ed807d02bce1a39e8ac6a17409309f9e166c783b27af8dc604880921299f0d003c406102800d024c3b27af80e27b980fa1688b7643f832a8089c5614d898600484120068e761308d7ea6c835e768406f1a28efe36c8b25014c0527f38c2e7ef405330c8c2a7ee404f00885f5012c7ce05d804a01385a2923404f0128052994804d014e62a012404f014804a28287ce01386ce24088fe1f5885220e8002160806ea12849a2f88cd28418c6101bc06e0ec96f202c96c1014c04a02492de1f387da0838205012c7ce1f6804a014804a1f3804e1b380b602f849a03d80b61f3804e1b3804a02f849a01b80ae0c2808a0ed80021a1811e032a61204540cb0478686022830a262998206682c902fc0b602b87ce01386ce02f98f68d3806e26283b68d8800102fc0b61f3804e1b3a4ae03d40b702b804a1f3804e1b385a236a854600083ba5bc96c292b80b31f8971502bc04a1f3804e1b387d602b897a284a84a1268be212988fe2368d7233e40af1f387da014c0921258211012c05261f985601280fa0a784467e09921012c052615987e1f3804e1b398e623e88da012874e214885662a80b2000868613e97e613280ae042a7924c540af1a197e602d987e13283061f3804e1b398e617e9f8202f89e62d7a5123918b8e38889da02b8a82660974102dc7d62878a1a646990627f80c902bd7e602b804e214883a0d3834a0fb8436646810e1cc990502cc90223fa16d014c04a24088fe0148686000858203e90fe12983ba03340531f387da215883a040809201480b216880b502cc052040885221584fa23e88da1f3804e1b3804a1d3890223f811a04d81427e084ca33f80b20f2989662e96861c0844656c95c255b868a04b828902cc7ce01386ce5bc8106570860e56d4053040885221584fa23e88da1f3804e1b3804a1d388fe20e8dc67e08cfe9868142043805202f83ca32a80b1040c04a0518dc60448101051c8fa23687ce01386ce012874e993885221584fa1f3804e1b3814616880fa841814a61b96e259f975e61d87021a281d2483414b052850605a81565b7416b11084ca5d541571f3804e1b3984e59e98521c0868a483414b1f3804e1b3814a05581d211091ee61341571f3804e1b397665da965a1c0868a56c414b1f3804e1b396f25b081d247b4147993885221584fa24088fe23e88da046813605084ca05196ae0f296c20978291051c7ce01386ce44e91f247b81465bc41435b883ca619413761283ca5b7411b5f483ca5b4404b0c2890223f808a012813636a85821a1811e045c18a0b2404b022830a24088fe1f6884e2158116160811a1a1811e262804a984818a031413714b84ba95c411b24088fe8d88581040c7ce01386ce03d404f2ba804d038c5a235e40bf5c583ca64840b35c596de5bf96d21328c2e5764053214883a317989662e986662796e65f4870230b837a53b404f02f804e12584ae213883a04b86c64b7883a02f804e12b849604b885231785a202c805203883ca0ee989662e986662780021c08c2e1a194ee0de97d1038c0be01384ae125812e04085a262a80e20468686000412f27f8d89038c0be013987e12598565f984ca214885613e84ae20e8c5e1f4990610d94d1014c0be01384ae23f88da1688cfe040849602c885221596e65b796e25c1811a000868613e96d21328479013c84e20e80e21b1966e20e884e03886be01480b200b804d046c3b6)) (q (ReplayFast.packedGroup 6 0x1bea40202681fa2b08059011c02e000403b0088a76000403798a8001005c5ce000808a0c280ee8138c8e027890202d81b600885ce66881ba13440030088002173a0628fc8c8e5bea2aa668a01a34c80ce211886e2198c120059676066819e062809e031890a0a680fe933813a02386aa1af8a66040401700580b202780b60108a8e1aa890a1ee8dfd005c00a2aba28a5afa0161baa5c21ee8a7a01080760364003008800a00e80460108ace000894a0e8a63e839801600d806e03580ca0178056352906286990b219d9241015c03a0118042000894a008a0e62b383a200d800a00580d698f806e0328c82015405f98f805e0ad96c60ef9751017d6c20ef974d015c2ae98182aa5b08625011c03a008800a4318e2e2518056066a0de001805e01182aa02f9c11017c022015819a001803a38ba04e92881fa0188b7279d8356352805e03aa6c68d8406300e80224318946928800a07a81fa38b8056837819e05d8f2a0c7806207f81d21ac9d2244a90626959139018dc127018b3e700405700e8022431894605d891604f8b76928800a03c805648d8d4a418821e2ed924207487ea3aa8e4e07e81ea0bb8fae146938e3b29321015c02203c803a011c0ca1638022928800a3ca9e76461403b008803a01180f242380de026808201f40470158aae00e8022935819a067818a1df8006011807a0189545011c0220668006062819e0158aae935877e047803a002908e5938c9e02882aa0bc80467fa9086724405700e802203a80ba02c807e535819a089806900ec0220028042822836a01580ba02880e6066818a053815200e809a07e85923ca82260d686ed028c6f201c908e32780a21e380c1015c0421bc80222a684d6015870e00940a31bc8072024c00a423964e327816e030407f07d80e2423406f01b80aa02b406f00082b602a80a101ac10a0418092987838e08d40670c9801900fc03e658a36a0f29a5d018c59a32b4013006849a004802204fa0e62528041013c07e043403300185ca09c84e697b401300480961728099004c0960068022004849617385ca156803200780424b786f209c828500cc0de0c04013008a062006849a125841a315a18a27fa61a08a80a60018aea0cb801297e803205da5f641284e6025808295d855a0dd806a0ec9ad900cc01a125a61a10689fe0cb801297e8006535964e05d908e034859a07395d21438032705401b008a572001806200b801a1ac804d018c06291a980203e406300b802295c800601380d2923802295c80068418d7a01b8062019406f008908e01b8e15003c00e32e410f0038221039c00e039410b00382b1041c00e0584103003842d03ec00e0ba40f7003823900fc00e00f40f300383f503bc00e04940eb0038a39038c00e3f040df0038f19001c00e00140db003a23d033c00e9df40b7003a44102cc00e43640af00398c9028c00e631409f003857d021c00e160406f173a9a1013c086567859a4c1401f003806e87b400300396fa007802202880ae314809e28e80023208f320a6804e15784b200280b102bc94aa0040a3008801e0289502003a4a6176800a08b9e9a0db40a30038022039801e252a802027c00e35281e637b82e60028345025c00e013400302b8001007c00e00781e6093401f00380a200880e6007858e0668005007c00e2528c82037802202880e61c6809e1cb80968398ad200780e2244829a03380b61cd871a80d8812091884293340cf0038be20338b66a3e401f00380a20378022039872e02587361c6894a8398ace00780ea2f18246199a4cd028c00e5be80de0078d3a3f08d4a42c8b9e07980da0038fc248d817603b938e002820a07f92c29e380a2040831e2c48a3669e86da93340ef0038fc20bb800a41840df320800e008a17d027c00e23d968202740bb00380ba001819a03940d7a32820502fc00e71d83c20ef83a67269a9a98f9c3502ac00e03984d604c8aae2528c8202783be5c7971a0ad40670148686019405b6979fbe0df9df1014c07e01482e20f280be697405303580ee0f29a5e7e49fbe77c8052016868a02aa4ae7e080de1269c9a36881aa7a940ef6d59b7a6db99626b689de1a2805a02aa8ed035c0d60f2826265840d769780520979f8272640cb00380b902ccf2292da76102bc00e5ef83a663140970039d667d183a6793405f3ed83c2017408716385924e2407b76083c27f2406f018806779783ca6bf40630ec83b66de400f003a9e2019807a00880fa1688062806806d003c00e16996460198022099406f36a84a643f801a02c4067150807a169806609f85ea003802203e800a01b98e2806a3f2059949d01bc00e03e964e14694d5019c5a617a854200385a2007802201b8066002815e06680860259986355964ea68a3f5021c5ea168801e019800a0578ac2025406f17a800e01e85a2007808601b8066002819e082a87a41b858659188f205e810603b8cbd01bc5a20028f25014da5e7e49fbe6de9df2014806d00ec12a895400f1698066) (ReplayFast.packedGroup 3 0x172800200b85ce00c401f002804202585ca1738022000801600b801e00cd08e0378099009c0020058012241890a2ab8085002c002005801200289062428ea6021400b02585ce000801600b86f201c85ca0088012006800a282803600e80f64b783e60118d8a13980321e287ba32b80262208c0d011c00a00080160048aea99480fa1d0403b02585ce000802e1bc80721728091002c0961738002005802e1bc8072172800a2ba80361d1874e1e287ba25081760348cae2208eed005c002989801500dc00a09480c29b64017000801600d803a011802259b819a062806659181da))))) (ReplayFast.packedGroup 2 0x801600b809600885ce172800a010801e00c86862ba804e001802a4078ac600381a277c803e0dd81f9001c00a000801600b8042025802200c804a00780260068c52158894e2ba868600486f62f0800604b805100cc096))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z686:=zu 13 0 [15,5,45] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2450:=zu 47 0 [45,39,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3771:=zb 48 3 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3818:=zb 54 0 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  have Z3842:=zb 57 0 (by decide)
  have Z3843:=zb 57 1 (by decide)
  have Z3845:=zb 57 2 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3848:=zb 57 4 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3858:=zb 59 0 (by decide)
  have Z3859:=zb 59 1 (by decide)
  have Z3860:=zb 59 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3863:=zb 59 4 (by decide)
  have Z3864:=zb 59 5 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=zb 61 2 (by decide)
  have Z3877:=zb 61 3 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3879:=zb 61 5 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3885:=zb 62 4 (by decide)
  have Z3886:=zb 62 5 (by decide)
  have Z4052:=zp true [11,13] [32] 0 1 (by decide)
  have Z4056:=zp true [11,14] [32] 0 1 (by decide)
  have Z4068:=zp true [11,22] [32] 0 1 (by decide)
  have Z4076:=zp true [11,26] [32] 0 1 (by decide)
  have Z4088:=zp true [11,35] [32] 0 1 (by decide)
  have Z4092:=zp true [11,37] [32] 0 1 (by decide)
  have Z4096:=zp true [11,38] [32] 0 1 (by decide)
  have Z4098:=zp true [11,41] [16] 1 0 (by decide)
  have Z4100:=zp true [11,41] [32] 0 1 (by decide)
  have Z4104:=zp true [11,47] [32] 0 1 (by decide)
  have Z4112:=zp true [11,59] [32] 0 1 (by decide)
  have Z4116:=zp true [11,61] [32] 0 1 (by decide)
  have Z4120:=zp true [11,62] [32] 0 1 (by decide)
  have Z4122:=zp true [13,14] [16] 1 0 (by decide)
  have Z4124:=zp true [13,14] [32] 0 1 (by decide)
  have Z4126:=zp true [13,19] [16] 1 0 (by decide)
  have Z4128:=zp true [13,19] [32] 0 1 (by decide)
  intro h16 h22 h56 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u96 := (R (R u88 (R (R (R (zl 23 1 [22,21,19,31,55] (by decide)) u84 84) u86 86) u87 87) 88) u120 120)
  have u72 := (R (R u88 (R (R (R (zl 23 1 [22,21,19,7,55] (by decide)) u84 84) u86 86) u87 87) 88) u120 120)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32155 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1254,(zp true [14,25,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2199,(zp false [20,29] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zp true [41,61] [32] 0 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1415,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z1415,Z1415⟩,⟨bk109.1.2.1.2.2.1,(zp false [39,63] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3210,(zp false [17,24,57] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,26,59] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3488,(zp false [20,24,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1962,(zp false [5,51] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨Z2813,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2813,Z2813⟩,⟨Z3800,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1310,(zp true [14,35,59] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3076,(zp false [9,24,53] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u22 Z257 22),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u93 Z1495 93),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.2.1.2.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u56 Z3266 56),(zp false [17,29,63] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,38,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1779,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3559,(zp false [20,30,63] [] 0 0 (by decide)),Z3559,Z3559⟩⟩,⟨⟨Z958,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1991,(zp false [6,53] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R u56 Z2857 56),(zp false [5,29,57] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩,⟨Z3860,(zp false [29,39,54] [] 0 0 (by decide)),Z3860,Z3860⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1326,(zp true [14,41,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [9,39,53] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z352 u87 87),(zp true [11,14,59] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1517 93),(zp true [25,35,59] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2505 49),(zp false [3,9,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(zp false [17,54,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1850,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1850,Z1850⟩,⟨Z2681,(zp false [5,9,24] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3637,(zp false [24,29,51] [] 0 0 (by decide)),Z3637,Z3637⟩⟩,⟨⟨Z1003,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z2047,(zp false [17,24] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2962,(zp false [5,57,63] [] 0 0 (by decide)),Z2962,Z2962⟩,⟨Z3883,(zp false [30,54,63] [] 0 0 (by decide)),Z3883,Z3883⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1360,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),Z1360,Z1360⟩,⟨bk45.2.1.1.1.1,(zp false [29,63] [40] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3185,(zp false [17,18,53] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨Z455,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z455,Z455⟩,⟨Z1592,(zp true [26,37,61] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u113 Z2521 113),(zp false [3,18,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,(zp false [18,29,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),Z724,Z724⟩,⟨Z1886,(zp false [5,9] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 (R u22 Z2749 22) 56),(zp false [5,17,54] [] 0 0 (by decide)),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,⟨Z3719,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3719,Z3719⟩⟩,⟨⟨(R u22 Z1113 22),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u72 Z2088 72),(zp false [17,63] [46] 0 1 (by decide)),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2988,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩,⟨Z4120,(zp false [51,54,63] [] 0 0 (by decide)),Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z1276 u29 29),(zp true [14,25,62] [] 0 0 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2203,(zp false [20,33] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1422,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),Z1422,Z1422⟩,⟨(R u109 Z2328 109),(zp false [51,57] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3235,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3235,Z3235⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,35,38] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1754,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3496,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1975,(zp false [5,54] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,⟨Z3827,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [14,61] [16] 1 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1314,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1314,Z1314⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3099,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u72 Z286 72),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1500 93),(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,5,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u56 Z3272 56),(zp false [17,30,57] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z567,(zp true [11,41,59] [] 0 0 (by decide)),Z567,Z567⟩,⟨Z1784,(zp false [3,5] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u56 Z2645 56),(zp false [3,51,53] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3575,(zp false [20,51,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z982,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1995,(zp false [9,17] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨(R u56 (R Z2865 u24 24) 56),(zp false [5,30,54] [] 0 0 (by decide)),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩,⟨Z3866,(zp false [29,51,57] [] 0 0 (by decide)),Z3866,Z3866⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1340,(zp true [14,59,61] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk43.2.1.2.2.1.2,(zp false [29,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [9,53,54] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u22 Z1537 22),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3328,(zp false [18,20,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1858,(zp false [3,33] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,9,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3671,(zp false [24,29,63] [] 0 0 (by decide)),Z3671,Z3671⟩⟩,⟨⟨Z1042,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z2051,(zp false [17,29] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2970,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩,⟨(R Z4052 u78 78),(zp false [33,53,63] [] 0 0 (by decide)),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1368,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1368,Z1368⟩,⟨(R u45 Z2312 45),(zp false [30,54] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z475,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z475,Z475⟩,⟨(R u96 Z1604 96),(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3412,(zp false [18,30,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1890,(zp false [5,18] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2777,(zp false [5,18,51] [] 0 0 (by decide)),Z2777,Z2777⟩,⟨Z3758,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3758,Z3758⟩⟩,⟨⟨Z1159,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Z1159,Z1159⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2992,(zp false [6,29,51] [] 0 0 (by decide)),Z2992,Z2992⟩,⟨(R (R Z4128 u78 78) u84 84),(zp false [54,57,63] [] 0 0 (by decide)),(R (R Z4128 u78 78) u84 84),(R (R Z4128 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [14,25] [16] 1 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u93 Z1286 93),(zp true [14,26,41] [] 0 0 (by decide)),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk43.1.2.2.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3052,(zp false [9,20,24] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [59,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1429,(R (zp true [22,25,38] [] 0 0 (by decide)) u87 87),Z1429,Z1429⟩,⟨bk45.2.2.1.1.2.2,(zp false [53,57] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3255,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,37,38] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1769,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,29,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3503,(zp false [20,29,30] [] 0 0 (by decide)),Z3503,Z3503⟩⟩,⟨⟨Z907,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z907,Z907⟩,⟨Z1981,(zp false [6,17] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2842 56),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩,⟨Z3842,(zp false [29,30,53] [] 0 0 (by decide)),Z3842,Z3842⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [14,62] [32] 0 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1318,(zp true [14,38,41] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk107.2.1.1.1.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3103 u92 92),(zp false [9,29,30] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z321 u8 8),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1506 93),(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,5,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u56 Z3281 56),(zp false [17,39,53] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,17] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2652,(zp false [3,54,63] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3586,(zp false [20,54,63] [] 0 0 (by decide)),Z3586,Z3586⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2018,(zp false [9,29] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,39,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,⟨Z3875,(zp false [29,53,63] [] 0 0 (by decide)),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z88,Z88⟩,⟨Z1350,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),Z1350,Z1350⟩,⟨bk107.2.1.2.1.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3171,(zp false [9,57,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u96 (R u93 Z1546 93) 96),(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3351,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z673 16),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1873,(zp false [3,51] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3684,(zp false [24,53,57] [] 0 0 (by decide)),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u56 Z2057 56),(zp false [17,51] [40] 1 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2975,(zp false [6,17,63] [] 0 0 (by decide)),Z2975,Z2975⟩,⟨Z4088,(zp false [39,51,54] [] 0 0 (by decide)),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1385,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1385,Z1385⟩,⟨bk109.2.1.1.1.1,(zp false [33,51] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3201,(zp false [17,20,51] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨Z485,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z485,Z485⟩,⟨(R u93 Z1611 93),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3439,(zp false [18,39,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z776,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z776,Z776⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R Z2784 u86 86) u120 120),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,⟨Z3762,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z3762,Z3762⟩⟩,⟨⟨Z1163,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1163,Z1163⟩,⟨Z2175,(zp false [18,51] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2996,(zp false [6,51,57] [] 0 0 (by decide)),Z2996,Z2996⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1304,(zp true [14,26,62] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3070,(zp false [9,20,57] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1436 u32 32),(R (zp true [22,25,61] [] 0 0 (by decide)) u87 87),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk45.2.1.2.1.2.2,(zp false [54,63] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3262,(zp false [17,29,51] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,37,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1774,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3531,(zp false [20,29,54] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨(R Z933 u84 84),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1986,(zp false [6,29] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2848 56),(zp false [5,29,39] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩,⟨Z3848,(zp false [29,33,53] [] 0 0 (by decide)),Z3848,Z3848⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1322,(zp true [14,38,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u107 Z2241 107),(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z330 72),(zp true [11,14,37] [] 0 0 (by decide)),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u93 Z1513 93),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u16 Z2455 16),(zp false [3,6,30] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u96 Z3303 96),(zp false [17,51,63] [] 0 0 (by decide)),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [11,61,62] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1840,(zp false [3,20] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [5,6,51] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3620,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z993,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z2038,(zp false [17,18] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2942,(zp false [5,53,54] [] 0 0 (by decide)),Z2942,Z2942⟩,⟨Z3879,(zp false [30,51,53] [] 0 0 (by decide)),Z3879,Z3879⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,37] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1354 u92 92),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3180,(zp false [17,18,30] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1572,(zp true [26,35,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3357,(zp false [18,29,33] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z686 16),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1879,(zp false [3,54] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2731,(zp false [5,17,30] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨Z3710,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u22 Z1103 22),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u56 Z2066 56),(zp false [17,54] [46] 0 1 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2984,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z2984,Z2984⟩,⟨Z4100,(zp false [39,54,63] [] 0 0 (by decide)),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z176,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z176,Z176⟩,⟨(R Z1408 u92 92),(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3206,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z499,(zp true [11,26,37] [] 0 0 (by decide)),Z499,Z499⟩,⟨(R u96 (R u88 Z1666 88) 96),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨bk113.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3462,(zp false [18,53,63] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R u16 Z790 16),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1943,(zp false [5,33] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R u56 Z2795 56),(zp false [5,20,51] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3773,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3773,Z3773⟩⟩,⟨⟨Z1168,(zp true [14,25,26] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2180,(zp false [18,63] [46] 0 1 (by decide)),Z2180,Z2180⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1257,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1257,Z1257⟩,⟨Z2200,(zp false [20,29] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z194,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z194,Z194⟩,⟨Z1416,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1416,Z1416⟩,⟨bk109.1.2.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3211,(zp false [17,24,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,26,61] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3489,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1967,(zp false [5,53] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2834 u120 120),(zp false [5,24,29] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩,⟨Z3818,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3818,Z3818⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1311,(zp true [14,35,61] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk107.2.1.1.1.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3077,(zp false [9,24,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u22 Z267 22),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u93 Z1497 93),(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,5,18] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3267,(zp false [17,30,51] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,38,61] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1780,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨Z2626,(zp false [3,39,54] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3561,(zp false [20,33,63] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨Z959,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1992,(zp false [6,54] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨(R u56 Z2861 56),(zp false [5,29,63] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩,⟨Z3861,(zp false [29,39,63] [] 0 0 (by decide)),Z3861,Z3861⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1327,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1327,Z1327⟩,⟨bk43.2.1.2.1.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,39,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u72 Z380 72),(zp true [11,14,61] [] 0 0 (by decide)),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1518 93),(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk113.1.1.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3324,(zp false [17,57,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1851,(zp false [3,29] [40] 1 0 (by decide)),Z1851,Z1851⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3641,(zp false [24,29,53] [] 0 0 (by decide)),Z3641,Z3641⟩⟩,⟨⟨Z1004,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1004,Z1004⟩,⟨Z2048,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2048,Z2048⟩,⟨Z2963,(zp false [6,9,57] [] 0 0 (by decide)),Z2963,Z2963⟩,⟨Z3884,(zp false [30,57,63] [] 0 0 (by decide)),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z139,(zp true [35,38] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1361,(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),Z1361,Z1361⟩,⟨bk45.1.2.2.1.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3186,(zp false [17,18,54] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨Z459,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z459,Z459⟩,⟨(R u96 (R u93 Z1599 93) 96),(zp true [26,37,62] [] 0 0 (by decide)),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨Z2522,(zp false [3,18,54] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3382,(zp false [18,29,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1887,(zp false [5,9] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u56 (R u22 Z2750 22) 56),(zp false [5,17,63] [] 0 0 (by decide)),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,⟨Z3722,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u22 Z1114 22),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2989,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z2989,Z2989⟩,⟨(R Z4122 u78 78),(zp false [51,57,63] [] 0 0 (by decide)),(R Z4122 u78 78),(R Z4122 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1278,(zp true [14,26,35] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2204,(zp false [20,39] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1423,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨Z2329,(zp false [51,63] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3236,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3236,Z3236⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1755,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk113.1.2.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3498,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1976,(zp false [5,57] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,⟨Z3829,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [14,61] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1315,(zp true [14,37,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.1.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3100 u92 92),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u93 Z1501 93),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u56 Z3275 56),(zp false [17,30,63] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,41,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,5] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2646 56),(zp false [3,51,54] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3579,(zp false [20,51,63] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1996,(zp false [9,18] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 (R Z2866 u24 24) 56),(zp false [5,33,63] [] 0 0 (by decide)),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩,⟨Z3868,(zp false [29,51,63] [] 0 0 (by decide)),Z3868,Z3868⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [25,26] [16] 1 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1341,(zp true [14,59,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk43.2.1.1.2.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [9,53,57] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1538,(zp true [25,41,62] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3333,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1862,(zp false [3,39] [40] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3672,(zp false [24,30,63] [] 0 0 (by decide)),Z3672,Z3672⟩⟩,⟨⟨(R u22 Z1045 22),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨(R u56 Z2052 56),(zp false [17,30] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2971,(zp false [6,17,29] [] 0 0 (by decide)),Z2971,Z2971⟩,⟨Z4056,(zp false [33,54,63] [] 0 0 (by decide)),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [35,61] [32] 0 1 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1369,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1369,Z1369⟩,⟨bk109.1.2.2.2.2.2,(zp false [30,63] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3196,(zp false [17,20,29] [] 0 0 (by decide)),Z3196,Z3196⟩⟩,⟨⟨Z478,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z478,Z478⟩,⟨(R u96 Z1605 96),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk49.1.2.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3417,(zp false [18,30,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨bk45.1.1.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2781 u120 120),(zp false [5,18,53] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3759,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3759,Z3759⟩⟩,⟨⟨Z1160,(R (zp true [14,22,37] [] 0 0 (by decide)) u87 87),Z1160,Z1160⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [18,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2993,(zp false [6,29,53] [] 0 0 (by decide)),Z2993,Z2993⟩,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [14,25] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u93 Z1287 93),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3063,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [61,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1433,(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),Z1433,Z1433⟩,⟨bk45.2.1.2.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3258,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,37,41] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1770,(zp true [38,61,62] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.2.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3505,(zp false [20,29,39] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1982,(zp false [6,18] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨(R u56 Z2843 56),(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3843,(zp false [29,30,54] [] 0 0 (by decide)),Z3843,Z3843⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1319,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1319,Z1319⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3104 u92 92),(zp false [9,29,51] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z322 u8 8),(zp true [11,14,25] [] 0 0 (by decide)),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1507 93),(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,6,17] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3291,(zp false [17,39,63] [] 0 0 (by decide)),Z3291,Z3291⟩⟩,⟨⟨Z589,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z589,Z589⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2662,(zp false [3,57,63] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3599,(zp false [20,57,63] [] 0 0 (by decide)),Z3599,Z3599⟩⟩,⟨⟨(R Z988 u87 87),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2020,(zp false [9,33] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,⟨Z3876,(zp false [29,54,63] [] 0 0 (by decide)),Z3876,Z3876⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [25,59] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1351,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1351,Z1351⟩,⟨bk107.2.1.2.2.1.1,(zp false [29,53] [40] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3173,(zp false [17,18,20] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u96 (R u93 Z1549 93) 96),(zp true [25,59,61] [] 0 0 (by decide)),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨bk113.1.1.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3352,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1875,(zp false [3,51] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3686,(zp false [24,53,63] [] 0 0 (by decide)),Z3686,Z3686⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2060,(zp false [17,51] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2976,(zp false [6,18,29] [] 0 0 (by decide)),Z2976,Z2976⟩,⟨Z4092,(zp false [39,51,57] [] 0 0 (by decide)),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [37,61] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1397,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨bk109.1.2.2.1.2,(zp false [33,53] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3202,(zp false [17,20,53] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨Z488,(zp true [11,25,59] [] 0 0 (by decide)),Z488,Z488⟩,⟨(R u93 Z1614 93),(zp true [35,37,59] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3454,(zp false [18,51,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2785 u86 86),(zp false [5,20,29] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3763,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3763,Z3763⟩⟩,⟨⟨Z1164,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1164,Z1164⟩,⟨Z2177,(zp false [18,53] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2997,(zp false [6,53,63] [] 0 0 (by decide)),Z2997,Z2997⟩,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1307,(zp true [14,35,37] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u43 Z2225 43),(zp false [20,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3073,(zp false [9,20,63] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1439 u32 32),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk45.2.1.2.1.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3263,(zp false [17,29,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,37,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1775,(zp true [41,59,61] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3536,(zp false [20,29,63] [] 0 0 (by decide)),Z3536,Z3536⟩⟩,⟨⟨(R Z934 u86 86),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1988,(zp false [6,29] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R u56 Z2851 56),(zp false [5,29,51] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩,⟨Z3854,(zp false [29,33,63] [] 0 0 (by decide)),Z3854,Z3854⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1323,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1323,Z1323⟩,⟨Z2242,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2242,Z2242⟩,⟨bk109.2.2.2.1.2.2,(zp false [9,29,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z331 72),(zp true [11,14,38] [] 0 0 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1514 93),(zp true [25,26,59] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2456,(zp false [3,6,54] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨(R (R Z3311 u112 112) u120 120),(zp false [17,53,54] [] 0 0 (by decide)),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1841,(zp false [3,20] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨(R Z2678 u84 84),(zp false [5,6,53] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3632,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z997,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z997,Z997⟩,⟨Z2043,(zp false [17,20] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2946,(zp false [5,53,57] [] 0 0 (by decide)),Z2946,Z2946⟩,⟨Z3880,(zp false [30,51,63] [] 0 0 (by decide)),Z3880,Z3880⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1355 u92 92),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [29,54] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3181,(zp false [17,18,33] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1589,(zp true [26,35,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3359,(zp false [18,29,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z687 16),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1882,(zp false [3,63] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2734,(zp false [5,17,39] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3713,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3713,Z3713⟩⟩,⟨⟨(R u22 Z1104 22),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2076,(zp false [17,57] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2985,(zp false [6,20,29] [] 0 0 (by decide)),Z2985,Z2985⟩,⟨(R Z4104 u112 112),(zp false [39,57,63] [] 0 0 (by decide)),(R Z4104 u112 112),(R Z4104 u112 112)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1409 u92 92),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.1.1.2,(zp false [39,53] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3207,(zp false [17,24,29] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨Z500,(zp true [11,26,38] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(zp true [35,41,61] [] 0 0 (by decide)),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3464,(zp false [18,54,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1955,(zp false [5,39] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2796 56),(zp false [5,20,53] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3774,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z3774,Z3774⟩⟩,⟨⟨(R Z1170 u24 24),(zp true [14,25,35] [] 0 0 (by decide)),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2195,(zp false [20,24] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1258,(zp true [14,25,59] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2201,(zp false [20,30] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.1.1,(zp false [9,17,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1417,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1417,Z1417⟩,⟨bk109.1.2.1.1.2,(zp false [51,53] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3232,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3232,Z3232⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,26,62] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1731,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3493,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1970,(zp false [5,53] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [5,24,57] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,⟨Z3823,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [14,59] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1312,(zp true [14,35,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk107.1.2.2.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3078,(zp false [9,24,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R Z269 u8 8),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1498 93),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.2.1.2.1.2,(zp false [3,5,20] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R u56 Z3269 56),(zp false [17,30,53] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,38,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1781,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨Z2628,(zp false [3,39,57] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3566,(zp false [20,39,53] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨Z960,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1993,(zp false [6,63] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨(R u56 (R Z2862 u24 24) 56),(zp false [5,30,51] [] 0 0 (by decide)),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩,⟨Z3863,(zp false [29,51,53] [] 0 0 (by decide)),Z3863,Z3863⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1332,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1332,Z1332⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(zp true [11,14,62] [] 0 0 (by decide)),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1519,(zp true [25,37,61] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,9,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3325,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1853,(zp false [3,29] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3653,(zp false [24,29,54] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨Z1005,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1005,Z1005⟩,⟨Z2049,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2049,Z2049⟩,⟨Z2965,(zp false [6,17,18] [] 0 0 (by decide)),Z2965,Z2965⟩,⟨Z3885,(zp false [33,39,53] [] 0 0 (by decide)),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,(zp true [35,41] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1362,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨bk45.1.2.1.2.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3189,(zp false [17,18,63] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨Z471,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z471,Z471⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3386,(zp false [18,29,63] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨Z750,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z750,Z750⟩,⟨Z1888,(zp false [5,17] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u22 Z2754 22),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3733,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u22 Z1115 22),(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,20] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2990,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2990,Z2990⟩,⟨(R Z4124 u78 78),(zp false [53,54,63] [] 0 0 (by decide)),(R Z4124 u78 78),(R Z4124 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [14,22] [16] 1 0 (by decide)) u87 87),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u93 Z1281 93),(zp true [14,26,37] [] 0 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,(zp false [20,39] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1427,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1427,Z1427⟩,⟨bk45.2.2.1.1.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3239,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3239,Z3239⟩⟩,⟨⟨Z512,(zp true [11,35,59] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1756,(zp true [37,61,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3500,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z883,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1979,(zp false [5,63] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨(R Z2839 u87 87),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3830,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,62] [16] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1316,(zp true [14,37,61] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.1.1.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3101 u92 92),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z300,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z300,Z300⟩,⟨(R u93 Z1503 93),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3276,(zp false [17,33,51] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,41,62] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,9] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2647 56),(zp false [3,51,63] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3582,(zp false [20,53,54] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2006,(zp false [9,20] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨bk49.2.2.2.1.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩,⟨Z3873,(zp false [29,53,54] [] 0 0 (by decide)),Z3873,Z3873⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [25,41] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1342,(zp true [14,61,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.1.1.2.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3158,(zp false [9,53,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u22 Z1539 22),(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3337,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1863,(zp false [3,39] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.1.1,(zp false [5,9,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3680,(zp false [24,51,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩,⟨⟨(R Z1068 u29 29),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2054,(zp false [17,33] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2972,(zp false [6,17,51] [] 0 0 (by decide)),Z2972,Z2972⟩,⟨(R Z4068 u87 87),(zp false [33,57,63] [] 0 0 (by decide)),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [37,38] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1371,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1371,Z1371⟩,⟨bk109.1.2.2.2.2.1,(zp false [30,63] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3197,(zp false [17,20,30] [] 0 0 (by decide)),Z3197,Z3197⟩⟩,⟨⟨Z480,(zp true [11,25,38] [] 0 0 (by decide)),Z480,Z480⟩,⟨(R u96 Z1608 96),(zp true [26,59,61] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk49.1.2.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3418,(zp false [18,30,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨bk109.1.1.2.1.1,(zp false [5,20] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [5,18,63] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,⟨Z3760,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3760,Z3760⟩⟩,⟨⟨Z1161,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1161,Z1161⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2994,(zp false [6,29,54] [] 0 0 (by decide)),Z2994,Z2994⟩,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u93 Z1292 93),(zp true [14,26,59] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk43.2.1.1.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3065,(zp false [9,20,29] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1434 u32 32),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk45.2.1.2.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3260,(zp false [17,29,30] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1771,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3519,(zp false [20,29,51] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1983,(zp false [6,20] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨(R u56 Z2845 56),(zp false [5,29,30] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩,⟨Z3845,(zp false [29,30,63] [] 0 0 (by decide)),Z3845,Z3845⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1320,(zp true [14,38,59] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z323 u8 8),(zp true [11,14,26] [] 0 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1509 93),(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,6,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u96 Z3294 96),(zp false [17,51,53] [] 0 0 (by decide)),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z593,(zp true [11,59,61] [] 0 0 (by decide)),Z593,Z593⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,18] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2675 u120 120),(zp false [5,6,17] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3601,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3601,Z3601⟩⟩,⟨⟨Z991,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z2021,(zp false [9,51] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,⟨Z3877,(zp false [29,57,63] [] 0 0 (by decide)),Z3877,Z3877⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [25,61] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1352,(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87) u112 112),Z1352,Z1352⟩,⟨bk107.2.1.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3176,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u93 Z1552 93),(zp true [25,59,62] [] 0 0 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3353,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1876,(zp false [3,53] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3707,(zp false [24,57,63] [] 0 0 (by decide)),Z3707,Z3707⟩⟩,⟨⟨(R u22 Z1101 22),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u56 Z2061 56),(zp false [17,53] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2978,(zp false [6,18,54] [] 0 0 (by decide)),Z2978,Z2978⟩,⟨Z4096,(zp false [39,53,57] [] 0 0 (by decide)),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [37,62] [32] 0 1 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1398,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1398,Z1398⟩,⟨bk109.2.1.1.2.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3204,(zp false [17,20,54] [] 0 0 (by decide)),Z3204,Z3204⟩⟩,⟨⟨Z489,(zp true [11,25,61] [] 0 0 (by decide)),Z489,Z489⟩,⟨(R u96 (R u88 Z1653 88) 96),(zp true [35,37,61] [] 0 0 (by decide)),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3456,(zp false [18,51,54] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2786 u86 86) u120 120),(zp false [5,20,30] [] 0 0 (by decide)),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,⟨Z3765,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z3765,Z3765⟩⟩,⟨⟨Z1165,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1165,Z1165⟩,⟨Z2178,(zp false [18,53] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2998,(zp false [6,57,63] [] 0 0 (by decide)),Z2998,Z2998⟩,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1308,(zp true [14,35,41] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3074,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3074,Z3074⟩⟩,⟨⟨Z244,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z244,Z244⟩,⟨(R u93 Z1493 93),(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk45.2.1.2.1.1,(zp false [57,63] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3264,(zp false [17,29,54] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,38,41] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1777,(zp true [41,59,62] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,33,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3540,(zp false [20,30,53] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z936,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1989,(zp false [6,30] [46] 0 1 (by decide)),Z1989,Z1989⟩,⟨(R u56 Z2852 56),(zp false [5,29,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3858,(zp false [29,39,51] [] 0 0 (by decide)),Z3858,Z3858⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1324,(zp true [14,41,59] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [9,30,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z333 72),(zp true [11,14,41] [] 0 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u93 Z1515 93),(zp true [25,35,38] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,9,20] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3318,(zp false [17,53,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1847,(zp false [3,24] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨(R (R Z2679 u84 84) u120 120),(zp false [5,9,17] [] 0 0 (by decide)),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3633,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z998,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z2044,(zp false [17,20] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2958,(zp false [5,53,63] [] 0 0 (by decide)),Z2958,Z2958⟩,⟨Z3881,(zp false [30,53,54] [] 0 0 (by decide)),Z3881,Z3881⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1356 u92 92),(R (zp true [19,25,26] [] 0 0 (by decide)) u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.1.2.2.2.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3182,(zp false [17,18,39] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1590,(zp true [26,37,38] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3372,(zp false [18,29,51] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z688,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z688,Z688⟩,⟨Z1884,(zp false [3,63] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨(R u56 (R u22 Z2738 22) 56),(zp false [5,17,51] [] 0 0 (by decide)),(R u56 (R u22 Z2738 22) 56),(R u56 (R u22 Z2738 22) 56)⟩,⟨Z3715,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3715,Z3715⟩⟩,⟨⟨(R u22 Z1105 22),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u72 Z2079 72),(zp false [17,57] [46] 0 1 (by decide)),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2986,(zp false [6,20,53] [] 0 0 (by decide)),Z2986,Z2986⟩,⟨Z4112,(zp false [51,53,57] [] 0 0 (by decide)),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1410 u92 92),(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [39,54] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3208,(zp false [17,24,53] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨Z501,(zp true [11,26,41] [] 0 0 (by decide)),Z501,Z501⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3465,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1956,(zp false [5,39] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R u56 Z2797 56),(zp false [5,20,54] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3794,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3794,Z3794⟩⟩,⟨⟨(R Z1171 u24 24),(zp true [14,25,37] [] 0 0 (by decide)),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2196,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2196,Z2196⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1275 u29 29),(zp true [14,25,61] [] 0 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2202,(zp false [20,30] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1421,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1421,Z1421⟩,⟨bk109.2.1.2.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3234,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3234,Z3234⟩⟩,⟨⟨Z509,(zp true [11,35,37] [] 0 0 (by decide)),Z509,Z509⟩,⟨Z1742,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3495,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1972,(zp false [5,54] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,⟨Z3826,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(zp true [14,59] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z1313,(zp true [14,37,41] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3089,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u72 Z277 72),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1499 93),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3270,(zp false [17,30,54] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z565,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z565,Z565⟩,⟨Z1782,(zp true [59,61,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R u56 Z2634 56),(zp false [3,39,63] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3572,(zp false [20,39,63] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z962,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1994,(zp false [9,17] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨(R u56 (R Z2864 u24 24) 56),(zp false [5,30,53] [] 0 0 (by decide)),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩,⟨Z3864,(zp false [29,51,54] [] 0 0 (by decide)),Z3864,Z3864⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1338,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1338,Z1338⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [9,51,63] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u22 Z1536 22),(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3326,(zp false [18,20,29] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1856,(zp false [3,30] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3654,(zp false [24,29,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩,⟨⟨Z1009,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1009,Z1009⟩,⟨Z2050,(zp false [17,29] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2968,(zp false [6,17,20] [] 0 0 (by decide)),Z2968,Z2968⟩,⟨Z3886,(zp false [33,39,63] [] 0 0 (by decide)),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [35,47] [16] 1 0 (by decide)) u112 112),Z161,Z161⟩,⟨Z1365,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1365,Z1365⟩,⟨bk45.2.1.1.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3193,(zp false [17,20,24] [] 0 0 (by decide)),Z3193,Z3193⟩⟩,⟨⟨Z472,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z472,Z472⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3388,(zp false [18,30,51] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z761,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z761,Z761⟩,⟨Z1889,(zp false [5,17] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2768,(zp false [5,18,29] [] 0 0 (by decide)),Z2768,Z2768⟩,⟨Z3756,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R (R u22 Z1117 22) u24 24),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2991,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩,⟨(R (R Z4126 u78 78) u84 84),(zp false [53,57,63] [] 0 0 (by decide)),(R (R Z4126 u78 78) u84 84),(R (R Z4126 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1283,(zp true [14,26,38] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2206,(zp false [20,51] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3047,(zp false [9,18,57] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [59,61] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1428,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z1428,Z1428⟩,⟨bk45.2.2.1.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3246,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,35,61] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1768,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3501,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u22 Z894 22),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1980,(zp false [5,63] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨(R u56 Z2841 56),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3831,(zp false [29,30,51] [] 0 0 (by decide)),Z3831,Z3831⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [14,62] [16] 1 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1317,(zp true [14,37,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.2.1.1.2.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3102 u92 92),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z320,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z320,Z320⟩,⟨(R u93 Z1504 93),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u56 Z3278 56),(zp false [17,39,51] [] 0 0 (by decide)),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z579,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z579,Z579⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,9] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2648,(zp false [3,53,63] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3585,(zp false [20,53,63] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2017,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2017,Z2017⟩,⟨bk49.2.2.2.1.1,(zp false [5,39,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,⟨Z3874,(zp false [29,53,57] [] 0 0 (by decide)),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z87,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z87,Z87⟩,⟨Z1343,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1343,Z1343⟩,⟨bk43.2.2.1.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3169,(zp false [9,54,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R (R Z1542 u29 29) u32 32),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3339,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1866,(zp false [3,39] [46] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.2.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3683,(zp false [24,51,63] [] 0 0 (by decide)),Z3683,Z3683⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u56 Z2055 56),(zp false [17,39] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2973,(zp false [6,17,53] [] 0 0 (by decide)),Z2973,Z2973⟩,⟨Z4076,(zp false [39,51,53] [] 0 0 (by decide)),Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z165,(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),Z165,Z165⟩,⟨Z1383,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1383,Z1383⟩,⟨bk109.1.2.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3198,(zp false [17,20,39] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨Z483,(zp true [11,25,41] [] 0 0 (by decide)),Z483,Z483⟩,⟨(R u93 Z1610 93),(zp true [35,37,38] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3432,(zp false [18,39,51] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨bk109.1.1.2.2.1,(zp false [5,24] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [5,20,24] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,⟨Z3761,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3761,Z3761⟩⟩,⟨⟨Z1162,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1162,Z1162⟩,⟨Z2155,(zp false [18,51] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2995,(zp false [6,29,63] [] 0 0 (by decide)),Z2995,Z2995⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u93 Z1293 93),(zp true [14,26,61] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3067,(zp false [9,20,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1435 u32 32),(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk45.2.1.2.2.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3261,(zp false [17,29,39] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,37,59] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1772,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.2.1.2.1.1,(zp false [3,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3524,(zp false [20,29,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1985,(zp false [6,20] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨(R u56 Z2846 56),(zp false [5,29,33] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3847,(zp false [29,33,39] [] 0 0 (by decide)),Z3847,Z3847⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1321,(zp true [14,38,61] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.1.2.2,(zp false [9,29,54] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z328 72),(zp true [11,14,35] [] 0 0 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1510 93),(zp true [25,26,37] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u16 Z2450 16),(zp false [3,6,29] [] 0 0 (by decide)),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u96 Z3297 96),(zp false [17,51,54] [] 0 0 (by decide)),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z606,(zp true [11,59,62] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1837,(zp false [3,18] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2676 u84 84) u120 120),(zp false [5,6,29] [] 0 0 (by decide)),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3613,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z992,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z2032,(zp false [9,53] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,51,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,⟨Z3878,(zp false [30,39,54] [] 0 0 (by decide)),Z3878,Z3878⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [25,62] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1353,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),Z1353,Z1353⟩,⟨bk107.2.1.1.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3179,(zp false [17,18,29] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u96 Z1558 96),(zp true [25,61,62] [] 0 0 (by decide)),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3355,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1877,(zp false [3,53] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3708,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u22 Z1102 22),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u56 Z2063 56),(zp false [17,53] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2983,(zp false [6,18,63] [] 0 0 (by decide)),Z2983,Z2983⟩,⟨Z4098,(zp false [39,53,63] [] 0 0 (by decide)),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1407 u92 92),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.1.1.2.1,(zp false [33,63] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3205,(zp false [17,20,63] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨Z495,(zp true [11,26,35] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R u96 (R u88 Z1660 88) 96),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3458,(zp false [18,51,63] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1939,(zp false [5,30] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2787,(zp false [5,20,39] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3771,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z3771,Z3771⟩⟩,⟨⟨Z1167,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1167,Z1167⟩,⟨Z2179,(zp false [18,57] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [14,41] [16] 1 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1309,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1309,Z1309⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3075,(zp false [9,24,29] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z247,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z247,Z247⟩,⟨(R u93 Z1494 93),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.2.2.1.2.1,(zp false [3,5,9] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3265,(zp false [17,29,57] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1778,(zp true [41,61,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3553,(zp false [20,30,54] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z941,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z941,Z941⟩,⟨Z1990,(zp false [6,39] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2854 56),(zp false [5,29,54] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩,⟨Z3859,(zp false [29,39,53] [] 0 0 (by decide)),Z3859,Z3859⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [22,25] [16] 1 0 (by decide)) u87 87),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1325,(zp true [14,41,61] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u72 Z335 72),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u93 Z1516 93),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,9,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3320,(zp false [17,53,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1849,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨(R (R Z2680 u84 84) u120 120),(zp false [5,9,18] [] 0 0 (by decide)),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3635,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z999,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z2046,(zp false [17,24] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2959,(zp false [5,54,63] [] 0 0 (by decide)),Z2959,Z2959⟩,⟨Z3882,(zp false [30,53,63] [] 0 0 (by decide)),Z3882,Z3882⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [26,61] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1359 u92 92),(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.1.2.2.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3184,(zp false [17,18,51] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1591,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1591,Z1591⟩,⟨bk113.1.1.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3373,(zp false [18,29,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z696,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z696,Z696⟩,⟨Z1885,(zp false [5,6] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2748 56),(zp false [5,17,53] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3716,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u22 Z1112 22),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u72 Z2082 72),(zp false [17,63] [40] 1 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2987,(zp false [6,24,54] [] 0 0 (by decide)),Z2987,Z2987⟩,⟨Z4116,(zp false [51,53,63] [] 0 0 (by decide)),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(zp true [41,59] [32] 0 1 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1411 u92 92),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [39,63] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3209,(zp false [17,24,54] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨Z505,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z505,Z505⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3472,(zp false [20,24,29] [] 0 0 (by decide)),Z3472,Z3472⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1959,(zp false [5,51] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2807,(zp false [5,20,63] [] 0 0 (by decide)),Z2807,Z2807⟩,⟨Z3799,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3799,Z3799⟩⟩,⟨⟨(R Z1173 u24 24),(zp true [14,25,38] [] 0 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2197,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2197,Z2197⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,17,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
