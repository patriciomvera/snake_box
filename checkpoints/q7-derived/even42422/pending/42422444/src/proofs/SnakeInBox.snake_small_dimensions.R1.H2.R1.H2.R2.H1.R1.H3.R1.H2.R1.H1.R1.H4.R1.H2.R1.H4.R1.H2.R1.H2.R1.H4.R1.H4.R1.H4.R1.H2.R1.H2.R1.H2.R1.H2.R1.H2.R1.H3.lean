import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s33952 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7600959365160463040542) (lf 1106053) (lf 1106053)) (node (lf 3892674603) (lf 141297580048392) (lf 3892674603) (lf 3892674603)) (node (lf 128106595147913) (lf 111060070252556) (lf 128106595147913) (lf 128106595147913)) (node (lf 68177036410924) (lf 1062957274534608964) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 42334217805837) (lf 7822230229749414133804) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 17248190580) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 1062934183985119246) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955257345633878072) (lf 8781713139655863271498) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252833928) (lf 9371864822732938641460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 141298653642794) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 1044925283436396580) (lf 65426915254343) (lf 65426915254343)) (lf 3522845)) (node (node (lf 270365) (lf 9371873840927309676616) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 107761266884616) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 108862791794726) (lf 6376054863) (lf 6376054863)) (lf 9371648630159615164432))) (node (node (node (lf 11208302727) (lf 8855220874082240544808) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 141297177427980) (lf 59926672416805) (lf 59926672416805)) (node (lf 113813212455051) (lf 7453223273088327909388) (lf 113813212455051) (lf 113813212455051)) (node (lf 61580100878382) (lf 8560036937906308562980) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 112711552835717) (lf 9298077842039919706156) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 15839010924) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 8560054940210190172174) (lf 122609439662223) (lf 122609439662223)) (lf 8389566573)) (node (node (lf 1261056277933719577) (lf 9297996782744185028662) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 499771) (lf 1157554860163170378) (lf 499771) (lf 499771)) (node (lf 8120901657) (lf 891820488291565636) (lf 8120901657) (lf 8120901657)) (lf 3408193)) (node (node (lf 810742502202318980) (lf 9298122895628379537484) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412161093) (lf 84671523094536) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 111063828348996) (lf 778333) (lf 778333)) (lf 9371765723749927010320))) (node (node (node (lf 110510650499207) (lf 7896107275837910876200) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460010125) (lf 141297177444366) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 8707908114877520871436) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 8560199067492894195748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96216999387275) (lf 9297978763947629002798) (lf 96216999387275) (lf 96216999387275)) (node (lf 483381) (lf 17248239734) (lf 483381) (lf 483381)) (node (lf 5436416017) (lf 909805197839646734) (lf 5436416017) (lf 5436416017)) (lf 140754602934462)) (node (node (lf 120409073868939) (lf 9150666024534118629430) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 76974940848136) (lf 12685107381) (lf 12685107381)) (node (lf 14832853147) (lf 111060607483978) (lf 14832853147) (lf 14832853147)) (lf 3490135)) (node (node (lf 100066833784966) (lf 9372062995410194464846) (lf 100066833784966) (lf 100066833784966)) (node (lf 47284235075655) (lf 8707745983091911983112) (lf 47284235075655) (lf 47284235075655)) (node (lf 1810593) (lf 13556957258) (lf 1810593) (lf 1810593)) (lf 9297861658262689251352))) (node (node (node (lf 7379454317793767399556) (lf 9298239969427482083368) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61027123585067) (lf 1157555955648282638) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886822541) (lf 93468018163726) (lf 130305886822541) (lf 130305886822541)) (node (lf 68177774944308) (lf 882798993372381226) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 7600842263877932630150) (lf 9150512897748741242926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655847) (lf 1157533967026012198) (lf 3825655847) (lf 3825655847)) (node (lf 14631485652) (lf 1212534) (lf 14631485652) (lf 14631485652)) (lf 3408145)) (node (node (lf 8117414157133615939732) (lf 8855419042361449857082) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341871) (lf 9933225992) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 15838953580) (lf 8389369885) (lf 8389369885)) (lf 3506545)) (node (node (lf 128105521160359) (lf 9372063002007264231514) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 738671712144752652) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803241) (lf 882796796765044774) (lf 136905372803241) (lf 136905372803241)) (lf 7527109337371195686940)))) (node (node (node (node (lf 9463472261) (lf 9372026940224896368670) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431499) (lf 1157532865501102088) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 9396191244) (lf 119310502109321) (lf 119310502109321)) (node (lf 138554573168844) (lf 1062958374046236742) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 86321394720907) (lf 9150395803058917769260) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010555477762724118670) (lf 17248337958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 6125057700878335901710) (lf 114912858300615) (lf 114912858300615)) (lf 140754200232120)) (node (node (lf 99516071190661) (lf 9298086853637220974644) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 1157554859760517188) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 891803995617148966) (lf 14564384967) (lf 14564384967)) (lf 3473695)) (node (node (lf 1319069) (lf 8855419050058031251528) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 129751499767816) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 130853024677926) (lf 6375989279) (lf 6375989279)) (lf 7379454313390888255504))) (node (node (node (lf 13356032135) (lf 7600878305864728363048) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 1157516373094875148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113263389532298) (lf 7305658327697637818380) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654084813006) (lf 7231889378995314442276) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 7527046280383705464964) (lf 9371873825534146887724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 2105462) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 765690009897746446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104127525053)) (node (node (lf 119307280490633) (lf 9371846809433940754486) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295844155546) (lf 1157554862176436328) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384921) (lf 1071964473386713156) (lf 14564384921) (lf 14564384921)) (lf 3522881)) (node (node (lf 98967590576260) (lf 9298276018015710412876) (lf 98967590576260) (lf 98967590576260)) (node (lf 5637767237) (lf 7453223270889304653832) (lf 5637767237) (lf 5637767237)) (node (lf 1056861) (lf 13154287684) (lf 1056861) (lf 1056861)) (lf 7600959357463881646096))) (node (node (node (lf 92918464454789) (lf 9298059825442386935848) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709976289488486564) (lf 141297580097550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 765693310043242510) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074417) (lf 909817292601770020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113809185431687) (lf 9150422825756193669166) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094074917) (lf 1157533966891794468) (lf 4094074917) (lf 4094074917)) (node (lf 16174948559) (lf 1062927585304739854) (lf 16174948559) (lf 16174948559)) (lf 1056893)) (node (node (lf 981886983818403978) (lf 9372080996614564446262) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685058221) (lf 6272523563778688778248) (lf 12685058221) (lf 12685058221)) (node (lf 14698504347) (lf 127553281900648) (lf 14698504347) (lf 14698504347)) (lf 3375457)) (node (node (lf 22542605918217) (lf 9150666041026793046100) (lf 22542605918217) (lf 22542605918217)) (node (lf 5772001351) (lf 78074720927756) (lf 5772001351) (lf 5772001351)) (node (lf 2105553) (lf 15570223208) (lf 2105553) (lf 2105553)) (lf 9371765728147973521432))) (node (node (node (lf 13624254603) (lf 9372080988917983051816) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585039) (lf 2105492) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707800064226900869260) (lf 127552879132686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69827109511223) (lf 8781541985277836836906) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1187857) (lf 9150548926545760272430) (lf 1187857) (lf 1187857)) (node (lf 7986470967) (lf 1157555957258895398) (lf 7986470967) (lf 7986470967)) (node (lf 1531274456747122756) (lf 107762475499588) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3522833)) (node (node (lf 1288081174635479071) (lf 9150666026733141884986) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 17114325179) (lf 882786899952435208) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 91270471270436) (lf 14832853149) (lf 14832853149)) (lf 3424633)) (node (node (lf 101716168319113) (lf 9372081032898448162936) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 891794099475628044) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033337000) (lf 1071947981114949670) (lf 131957033337000) (lf 131957033337000)) (lf 9371864809538799108124)))) (node (node (node (node (lf 10000375941) (lf 6641602578033813061672) (lf 10000375941) (lf 10000375941)) (node (lf 102266125508746) (lf 1044923633363648520) (lf 102266125508746) (lf 102266125508746)) (node (lf 8560262142083443769480) (lf 882790198755753996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135039063399170220) (lf 127553684553832) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 112710479093899) (lf 7527109346167288709164) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 13154656324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 738668411999256590) (lf 114912858267791) (lf 114912858267791)) (lf 8523849787)) (node (node (lf 117110136348821) (lf 9372026952319524274228) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 1157536168196784198) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 882798995385647146) (lf 5973401685) (lf 5973401685)) (lf 3424553)) (node (node (lf 29140078370853) (lf 9298239987019668127816) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 738675010411200520) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 108863060230186) (lf 17114587355) (lf 17114587355)) (lf 9371720687753653223440))) (node (node (node (lf 40133852274697) (lf 7379535391378320605224) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059301) (lf 1157532865769537548) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 7305676342096147333132) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654017433774) (lf 7305793448880598712356) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1171471) (lf 9298276000423524368428) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 141300532985926) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 7453376396575170412558) (lf 5436465229) (lf 5436465229)) (lf 2089087)) (node (node (lf 7969822190145161560200) (lf 8855364996966898057270) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366643761306) (lf 1157555961956515948) (lf 103366643761306) (lf 103366643761306)) (node (lf 16711885001) (lf 1044943975134068806) (lf 16711885001) (lf 16711885001)) (lf 3539273)) (node (node (lf 3624255527) (lf 9298113889528636407886) (lf 3624255527) (lf 3624255527)) (node (lf 117111747289221) (lf 8707610875103090622472) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 129755660517446) (lf 1827037) (lf 1827037)) (lf 9371873810140984098832))) (node (node (node (lf 110511187435657) (lf 8855364989270316662824) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 1157518572252381198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629963) (lf 1044916486940721166) (lf 130306960629963) (lf 130306960629963)) (node (lf 9445818464107209818288) (lf 7453376409769309945894) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113810124955787) (lf 8855337970971087274030) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973625493) (lf 1157555957124677668) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 11409719338) (lf 14027432081) (lf 14027432081)) (lf 2105597)) (node (node (lf 1279072875734892573) (lf 9298059835337991585850) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 16980091053) (lf 693632417067548680) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 130851816783982) (lf 6241869901) (lf 6241869901)) (lf 3490145)) (node (node (lf 57727112224777) (lf 9150666042126304673878) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393151111) (lf 7305550241306580729868) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 15972860014) (lf 66528037642313) (lf 66528037642313)) (lf 9372026936926361485336))) (node (node (node (lf 11476885643) (lf 8855220876281263800364) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 107762945261636) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9530425358) (lf 1695823) (lf 1695823)) (node (lf 69277286588470) (lf 8781559999676346351658) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 82209907429036952849055752) (lf 9372026949020989390894) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 104465954168998) (lf 891806193365336106) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368533) (lf 129752708055148) (lf 14564368533) (lf 14564368533)) (lf 3473689)) (node (node (lf 122608365592731) (lf 9372062984415078187066) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 1062930885047582728) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 111061680865316) (lf 16980353229) (lf 16980353229)) (lf 3391869)) (node (node (lf 6789194545579406164104) (lf 141303082745889) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485861384) (lf 1071938084570775564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 891806195043057706) (lf 1941613) (lf 1941613)) (lf 6346436652957855711262)))) (node (node (node (node (lf 13221666949) (lf 7379481348182792060968) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 141296371925000) (lf 33538124898341) (lf 33538124898341)) (node (lf 5235114059) (lf 84671791529996) (lf 5235114059) (lf 5235114059)) (node (lf 62129856700463) (lf 130852219437166) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112709673787525) (lf 7527172396562072010796) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719377) (lf 15570108449) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491851) (lf 8707610878401625505806) (lf 131406606491851) (lf 131406606491851)) (lf 8456732730)) (node (node (lf 954862087519273109) (lf 7896044233139708969014) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416524441) (lf 1157555959406379078) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1062942980480794666) (lf 5973385289) (lf 5973385289)) (lf 3391789)) (node (node (lf 28590255439909) (lf 9372081006510169096264) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105521) (lf 891797397742075912) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 130853293113386) (lf 14967038111) (lf 14967038111)) (lf 9150395787665754980368))) (node (node (node (lf 39585103085577) (lf 9297996775047603634216) (lf 39585103085577) (lf 39585103085577)) (node (lf 130304812884139) (lf 1157555955514064908) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551710789) (lf 8560199054298754662412) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991999184944) (lf 8707755005684329529380) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 43433863667727) (lf 7600878309163263246382) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 130852219371553) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 891790799464349710) (lf 5436448841) (lf 5436448841)) (lf 8523735135)) (node (node (lf 120407060603019) (lf 9371909859828724056118) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107765) (lf 141303217045614) (lf 8389107765) (lf 8389107765)) (node (lf 6241869899) (lf 1044946174157324362) (lf 6241869899) (lf 6241869899)) (lf 3424597)) (node (node (lf 100617059360903) (lf 9150666037728258162766) (lf 100617059360903) (lf 100617059360903)) (node (lf 116561655931012) (lf 7453250292487068925960) (lf 116561655931012) (lf 116561655931012)) (node (lf 1826977) (lf 127556905664586) (lf 1826977) (lf 1826977)) (lf 9372062961325334003728))) (node (node (node (lf 7379382255801213173892) (lf 9150548923247225389096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189316623) (lf 1157536164438687758) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 81373390880782) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867061) (lf 8707908129171172032550) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198697607) (lf 7896125293534955274286) (lf 113811198697607) (lf 113811198697607)) (node (lf 101167217803412) (lf 1157518573862993958) (lf 101167217803412) (lf 101167217803412)) (node (lf 14698602709) (lf 15570468968) (lf 14698602709) (lf 14698602709)) (lf 3449251)) (node (node (lf 121506572230797) (lf 9298077849736501100602) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 7453124191697502322696) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 13154598980) (lf 8389369941) (lf 8389369941)) (lf 3408241)) (node (node (lf 101716168335525) (lf 9150666044325327929434) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661167575174) (lf 8781289767206029213708) (lf 117661167575174) (lf 117661167575174)) (node (lf 65978214719560) (lf 891802896508174372) (lf 65978214719560) (lf 65978214719560)) (lf 6641602571436743295004))) (node (node (node (lf 1155085) (lf 6862999537914772619308) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 141303083073644) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534087) (lf 882790198889971726) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528440393833) (lf 8560199086184591867974) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6493974569610265067656) (lf 9371783757939645825076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12752183462) (lf 1157552658992398378) (lf 12752183462) (lf 12752183462)) (node (lf 119311307415701) (lf 747687708029403172) (lf 119311307415701) (lf 119311307415701)) (lf 3391773)) (node (node (lf 999903581619609754) (lf 9298077857433082495048) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 499745) (lf 10335879176) (lf 499745) (lf 499745)) (node (lf 1826911) (lf 11006804004) (lf 1826911) (lf 1826911)) (lf 3359103)) (node (node (lf 1400875) (lf 81372988317704) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 91268860657676) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 93468824076330) (lf 68726792233005) (lf 68726792233005)) (lf 7379481342685233922078))))) (node (node (node (node (node (lf 1138821) (lf 9150485867354883948574) (lf 1138821) (lf 1138821)) (node (lf 3892690987) (lf 1157515273314795528) (lf 3892690987) (lf 3892690987)) (node (lf 128107132035269) (lf 127552744914956) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091597) (lf 1071964473789366340) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 41783321034765) (lf 7896017206044386557996) (lf 41783321034765) (lf 41783321034765)) (node (lf 131404458746023) (lf 17248190582) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 1071941383239876622) (lf 52232104501263) (lf 52232104501263)) (lf 136904835801273)) (node (node (lf 86321931657349) (lf 7822347327737772490804) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639541) (lf 1157533969039278148) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907527) (lf 1062939681945911332) (lf 65427317907527) (lf 65427317907527)) (lf 3359007)) (node (node (lf 270361) (lf 9371900862525073948744) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 108860778528776) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 111061815083046) (lf 8523604055) (lf 8523604055)) (lf 6715326490739862650896))) (node (node (node (lf 13355786375) (lf 9150368779262130241576) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 10805673996) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410282221707) (lf 8560027917512914272268) (lf 120410282221707) (lf 120410282221707)) (node (lf 69276682272814) (lf 8707610890496253411364) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 112711552966797) (lf 9371864818334892130348) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670225) (lf 17248911468) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 8707628892800135020558) (lf 131405532684431) (lf 131405532684431)) (lf 8389566525)) (node (node (lf 10330573028833030774792) (lf 9371783759039157452854) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 483371) (lf 1157555959674814538) (lf 483371) (lf 483371)) (node (lf 14564384981) (lf 909834886801080388) (lf 14564384981) (lf 14564384981)) (lf 3440961)) (node (node (lf 98967590600869) (lf 9371927886321861476428) (lf 98967590600869) (lf 98967590600869)) (node (lf 46184589230149) (lf 84671523110920) (lf 46184589230149) (lf 46184589230149)) (node (lf 1056863) (lf 127556503011396) (lf 1056863) (lf 1056863)) (lf 7527109330774125920272))) (node (node (node (lf 92919001325703) (lf 8043681228427855724584) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884133) (lf 10805690382) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 9933275150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192107217) (lf 8707773020082839044132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113809185431691) (lf 9371765740242601426990) (lf 113809185431691) (lf 113809185431691)) (node (lf 483383) (lf 1157516374705487908) (lf 483383) (lf 483383)) (node (lf 7583965201) (lf 909805197973864462) (lf 7583965201) (lf 7583965201)) (lf 1153061708313116862)) (node (node (lf 837756402579759242) (lf 9372026953419035902006) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685107373) (lf 693631317555904520) (lf 12685107373) (lf 12685107373)) (node (lf 14967070923) (lf 1062977065341255784) (lf 14967070923) (lf 14967070923)) (lf 3539287)) (node (node (lf 100067236438150) (lf 9372081009808703979598) (lf 100067236438150) (lf 100067236438150)) (node (lf 47284235075655) (lf 8781532959386884407304) (lf 47284235075655) (lf 47284235075655)) (node (lf 1777873) (lf 129757942218856) (lf 1777873) (lf 1777873)) (lf 9371648634557661675544))) (node (node (node (lf 9597722763) (lf 9372026945722454507560) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 141296774578190) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629901) (lf 107761669537806) (lf 130306960629901) (lf 130306960629901)) (node (lf 65978550091828) (lf 7453376411968333201450) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 7600842271574581174410) (lf 9298086850338686091310) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7986421815) (lf 1157536166049300518) (lf 7986421815) (lf 7986421815)) (node (lf 1744981) (lf 90170289455140) (lf 1744981) (lf 1744981)) (lf 3440913)) (node (node (lf 8117414157133615939724) (lf 9150566947541339553850) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 738671711876317192) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 15973171310) (lf 14832853205) (lf 14832853205)) (lf 3539313)) (node (node (lf 128104447402121) (lf 9298276037806919712880) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 747678911399510028) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 891803996019802150) (lf 132506789159081) (lf 132506789159081)) (lf 9150422815860589019164)))) (node (node (node (node (lf 10000343173) (lf 9372062969021915398174) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654346) (lf 891801246032773128) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595131529) (lf 9396207628) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554573168812) (lf 1071965573300994118) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 95117487743115) (lf 9297969755648862617644) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 11408850977) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967755) (lf 6272631653468280750094) (lf 131405666967755) (lf 131405666967755)) (lf 1153058409375531192)) (node (node (lf 117108257235077) (lf 9371873829932193398836) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 1157555959272161348) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 1044926382948024358) (lf 14967038151) (lf 14967038151)) (lf 3490079)) (node (node (lf 1319065) (lf 9150566955237920948296) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 130851011411976) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 11141021734) (lf 8523603999) (lf 8523603999)) (lf 7895963147455695224848))) (node (node (node (lf 891803995215036551) (lf 8855256902879259574312) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 97318390292645) (lf 1157518572118163468) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860459298954) (lf 8560036924712169029644) (lf 119860459298954) (lf 119860459298954)) (node (lf 139654084812974) (lf 7305676355290286866468) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 7527046286980976582794) (lf 9298140892434703007788) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702697) (lf 141298653937706) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 8560172033800502018062) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140754468831452)) (node (node (lf 828750302635262088) (lf 9298077847537477845046) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 104466222637226) (lf 1157555961688080488) (lf 104466222637226) (lf 104466222637226)) (node (lf 14564368585) (lf 107762072584260) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 1368103) (lf 9372062994310682837068) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 8560027915313891016712) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 13154304068) (lf 729169) (lf 729169)) (lf 9150485859658302554128))) (node (node (node (lf 110510650499205) (lf 9371846801737359360040) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707655931444491223180) (lf 1157515273717448718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 882786900355088398) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057856721) (lf 8707745999584586399782) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96217938927759) (lf 9297996778346138517550) (lf 96217938927759) (lf 96217938927759)) (node (lf 7852171301) (lf 1157536165915082788) (lf 7852171301) (lf 7852171301)) (node (lf 14027448465) (lf 1261716) (lf 14027448465) (lf 14027448465)) (lf 1056889)) (node (node (lf 981886983952621706) (lf 8043681238323460374586) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685058205) (lf 7231754255613330292744) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 1071986463619268716) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408225)) (node (node (lf 57727112241189) (lf 9372026969911710318676) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393167559) (lf 693632417335984140) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 130857722298476) (lf 1712289) (lf 1712289)) (lf 9371846792941266337816))) (node (node (node (lf 10403045515) (lf 6641611587432091074604) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 10805788820) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 129751902421006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528440148023) (lf 891806192627138602) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 9371909855430677545006) (lf 9346855575561) (lf 9346855575561)) (node (lf 7986405415) (lf 141298385190950) (lf 7986405415) (lf 7986405415)) (node (lf 1531287651155116117) (lf 108861987127366) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3375385)) (node (node (lf 10551960982613844549646) (lf 9298239979323086733370) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819292335) (lf 891794099207192584) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 93469494558756) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 128105521160357) (lf 141296773898254) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 909808497985142796) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355079848104) (lf 91269800820774) (lf 136355079848104) (lf 136355079848104)) (lf 9372026939125384740892)))) (node (node (node (node (lf 11074117765) (lf 8855211866882985787432) (lf 11074117765) (lf 11074117765)) (node (lf 102266259726474) (lf 1157552656710696968) (lf 102266259726474) (lf 102266259726474)) (node (lf 8560262142083443753096) (lf 891797398010511372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 1071986464021921900) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 8043618180232095678508) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 17248600134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439695047) (lf 7231871352502177021966) (lf 122609439695047) (lf 122609439695047)) (lf 8389353531)) (node (node (lf 117110136283269) (lf 9372062981116543303732) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622761) (lf 1044943976006484038) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 891806194640404522) (lf 5973401673) (lf 5973401673)) (lf 3457321)) (node (node (lf 2953117733) (lf 9372026963314640552008) (lf 2953117733) (lf 2953117733)) (node (lf 1515681) (lf 747682209665957896) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 111062083518506) (lf 14967070879) (lf 14967070879)) (lf 7379481334988652527632))) (node (node (node (lf 40134926016521) (lf 8043618178033072422952) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119232770189) (lf 1157533965281181708) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162635) (lf 7453250294686092181516) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 7453367401470543560740) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 9372062976718496792620) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 141300801421386) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 8560181040999756775438) (lf 5436465225) (lf 5436465225)) (lf 8523800687)) (node (node (lf 87421711769739) (lf 9150512902146787754038) (lf 87421711769739) (lf 87421711769739)) (node (lf 104466155389082) (lf 141303082811500) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564270233) (lf 1071965572898340934) (lf 14564270233) (lf 14564270233)) (lf 3490125)) (node (node (lf 100617059377319) (lf 9150548944137946316878) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924391109) (lf 8781397851398063046664) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827033) (lf 130855172161606) (lf 1827033) (lf 1827033)) (lf 9371900831738748370960))) (node (node (node (lf 110512261177481) (lf 9150512894450206359592) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 882794047180668942) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1062930885450235918) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445818464106941382832) (lf 8707755006783841157158) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113811198697611) (lf 9150485876150976970798) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996881045) (lf 141298250973220) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 13154549828) (lf 16174948553) (lf 16174948553)) (lf 2105593)) (node (node (lf 10478164998020239958028) (lf 9371846811632964010042) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 6272532570977943535624) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 11007115300) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 89464347826477860678582280) (lf 9298276023513268551766) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117661570236615) (lf 7453124193896525578252) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642281) (lf 15972876398) (lf 66528037642281) (lf 66528037642281)) (lf 9372062965723380514840))) (node (node (node (lf 13624369291) (lf 9297942734051098345516) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221927) (lf 141300532936774) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139655) (lf 738675010813853710) (lf 44535523139655) (lf 44535523139655)) (node (lf 65978684325942) (lf 909820591002435626) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 79724190736521) (lf 9372062977818008420398) (lf 79724190736521) (lf 79724190736521)) (node (lf 12752191671) (lf 1157533967294447658) (lf 12752191671) (lf 12752191671)) (node (lf 14832804037) (lf 130852219682926) (lf 14832804037) (lf 14832804037)) (lf 3490073)) (node (node (lf 122608365592719) (lf 9372080998813587701818) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 1071938084302340104) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 127554355527716) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 8560118009301034123428) (lf 17247928353) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 81373256646668) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 1044928582373933098) (lf 68727060930637) (lf 68727060930637)) (lf 7379454321087469649950)))) (node (node (node (node (lf 13221798021) (lf 7527055300772736909352) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 141296371941384) (lf 24741897609229) (lf 24741897609229)) (node (lf 6040420427) (lf 6125057699778824273932) (lf 6040420427) (lf 6040420427)) (node (lf 69826438094895) (lf 7231871364596804927524) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95118293082253) (lf 7600977387255553949740) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703087) (lf 15570575464) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 8781397854696597929998) (lf 122609439694991) (lf 122609439694991)) (lf 8322236474)) (node (node (lf 954862087250813060) (lf 8043618185729653817398) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622825) (lf 141300532674630) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 1071950179735552042) (lf 8120901717) (lf 8120901717)) (lf 3506477)) (node (node (lf 99517413531813) (lf 8855365009061525962828) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 1044919785072951304) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 11409457194) (lf 17114587343) (lf 17114587343)) (lf 9371756716550672252944))) (node (node (node (lf 39585103151113) (lf 9371783751342576058408) (lf 39585103151113) (lf 39585103151113)) (node (lf 130303739125901) (lf 141296640360460) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 8707773006888699510796) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991998988336) (lf 8781541981979301953572) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 25290780835855) (lf 7896026214343152943150) (lf 25290780835855) (lf 25290780835855)) (node (lf 16174686353) (lf 130852219527278) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 8560199055398266290190) (lf 7583965261) (lf 7583965261)) (lf 115457138711701987074490430)) (node (node (lf 120409073885339) (lf 9150566945342316298294) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 17247944820) (lf 4094009373) (lf 4094009373)) (node (lf 6376087627) (lf 1062960572666839114) (lf 6376087627) (lf 6376087627)) (lf 3539285)) (node (node (lf 819750800968704134) (lf 9298239990318203011150) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 116561924366468) (lf 8781415865796572561416) (lf 116561924366468) (lf 116561924366468)) (node (lf 1810649) (lf 129755928952906) (lf 1810649) (lf 1810649)) (lf 9372080975723843518480))) (node (node (node (lf 7379454313395251101828) (lf 9150566937645734903848) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743847) (lf 1044923633766301710) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 10335928334) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 8781713119864653971494) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198828687) (lf 9298077843139431333934) (lf 113811198828687) (lf 113811198828687)) (node (lf 103366241058964) (lf 882796790993436705) (lf 103366241058964) (lf 103366241058964)) (node (lf 1761493) (lf 15838904428) (lf 1761493) (lf 1761493)) (lf 3482023)) (node (node (lf 103914386137229) (lf 9371864826031473524794) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 8559928836122088685576) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 13288816710) (lf 6241820701) (lf 6241820701)) (lf 3441009)) (node (node (lf 92919941079177) (lf 9298239996915272777818) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661570228358) (lf 639588120685297676) (lf 117661570228358) (lf 117661570228358)) (node (lf 65978214719528) (lf 1062939682348564516) (lf 65978214719528) (lf 65978214719528)) (lf 9371720694350722990108))) (node (node (node (lf 24740957921293) (lf 7379508371979579588652) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105904783) (lf 130851816718369) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556295) (lf 891797398144729102) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077785) (lf 8781695123058330501190) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7674566190327676371080) (lf 7527172400960118521908) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655849) (lf 1157554858015686698) (lf 3825655849) (lf 3825655849)) (node (lf 121510330671253) (lf 765702106538917924) (lf 121510330671253) (lf 121510330671253)) (lf 3440925)) (node (node (lf 8191210140627843104910) (lf 9371864833728054919240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056817) (lf 90169080578056) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 11006820388) (lf 6376087639) (lf 6376087639)) (lf 3383707)) (node (node (lf 32438747504683) (lf 141297177395208) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035271) (lf 93467883945996) (lf 128107132035271) (lf 128107132035271)) (node (lf 68177238007884) (lf 93468824092714) (lf 68177238007884) (lf 68177238007884)) (lf 8855220868584682405918))))) (node (node (node (node (node (lf 1138823) (lf 9371846796239801221150) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 1157516372826439688) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 129751768203276) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057627309) (lf 107762475253828) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 41784394776589) (lf 8043591158634331406380) (lf 41784394776589) (lf 41784394776589)) (node (lf 131403384938639) (lf 1319066) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 84671925747726) (lf 61028197523471) (lf 61028197523471)) (lf 140754200363224)) (node (node (lf 99516339658901) (lf 8855364995867386429492) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 1157536168062566468) (lf 3825541145) (lf 3825541145)) (node (lf 1540295950055702615) (lf 90169886539812) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 3408159)) (node (node (lf 270353) (lf 8855401035659521736776) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 111059801817096) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 127554489745446) (lf 6376054815) (lf 6376054815)) (lf 7379409277394614468624))) (node (node (node (lf 11208351879) (lf 9371729708147047514152) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 141297580081164) (lf 59927477723173) (lf 59927477723173)) (node (lf 119860593524939) (lf 8707601870102859120652) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507191861423) (lf 747687705881919524) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6346382602072256233604) (lf 8855364991469339918380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703081) (lf 17248927854) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 8781415869095107444750) (lf 131406606491791) (lf 131406606491791)) (lf 68727329366077)) (node (node (lf 10330573028833030774792) (lf 8855337975369133785142) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 103916399583387) (lf 141300801110090) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 1044942875622441028) (lf 14564384969) (lf 14564384969)) (lf 3473729)) (node (node (lf 94569275629700) (lf 9298239989218691383372) (lf 94569275629700) (lf 94569275629700)) (node (lf 5100863557) (lf 6125057697579801018376) (lf 5100863557) (lf 5100863557)) (node (lf 761945) (lf 129755526299716) (lf 761945) (lf 761945)) (lf 9150422809263519252496))) (node (node (node (lf 110511187370119) (lf 8855337967672552390696) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 17248141326) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 84672328613902) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107185) (lf 8781559996377811468324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87420906365063) (lf 7600896323561772761134) (lf 87420906365063) (lf 87420906365063)) (node (lf 3892756532) (lf 1157518573728776228) (lf 3892756532) (lf 3892756532)) (node (lf 14027448525) (lf 8707908115977032499214) (lf 14027448525) (lf 14027448525)) (lf 2105473)) (node (node (lf 981871590655615114) (lf 9298276005921082507318) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107357) (lf 6051162634893771505672) (lf 12685107357) (lf 12685107357)) (node (lf 14967070875) (lf 1071984264596013160) (lf 14967070875) (lf 14967070875)) (lf 3359067)) (node (node (lf 1384489) (lf 9371909876321398472788) (lf 1384489) (lf 1384489)) (node (lf 5235081287) (lf 882780301540491272) (lf 5235081287) (lf 5235081287)) (node (lf 2105561) (lf 130857453863016) (lf 2105561) (lf 2105561)) (lf 7379454317788934766616))) (node (node (node (lf 10403029131) (lf 9298275998224501112872) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 141296774594574) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 108861181181966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68177573347380) (lf 8560181056392919564330) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 7600842271574581174406) (lf 9371873826633658515502) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424767508519) (lf 1157552658723962918) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 91269801082918) (lf 64327403610181) (lf 64327403610181)) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 9298140900131284402234) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 747678911131074568) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 1261684) (lf 14832853197) (lf 14832853197)) (lf 3375481)) (node (node (lf 97318121808009) (lf 9372063014101892137072) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 765693309909024780) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880520) (lf 1044926383350677542) (lf 136355549880520) (lf 136355549880520)) (lf 9297996768450533867548)))) (node (node (node (node (lf 11074084997) (lf 9372080983420424912926) (lf 11074084997) (lf 11074084997)) (node (lf 102266259734699) (lf 1157533965012746248) (lf 102266259734699) (lf 102266259734699)) (node (lf 8560262142083443769540) (lf 738675010679635980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957301805228) (lf 108861986865222) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 112709673787531) (lf 9371756731943835041836) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781442908838841073806) (lf 11409825834) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 7453223274187839537166) (lf 114912858300559) (lf 114912858300559)) (lf 1153058409375531192)) (node (node (lf 117110136316053) (lf 9371900851529957670964) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 141300398456900) (lf 12416639145) (lf 12416639145)) (node (lf 122060287959238) (lf 1062940781457539110) (lf 122060287959238) (lf 122060287959238)) (lf 3522847)) (node (node (lf 1319057) (lf 9298140907827865796680) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9127755784) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 11141038118) (lf 14967070935) (lf 14967070935)) (lf 6641602564839673528336))) (node (node (node (lf 1122313) (lf 9150404808059149271080) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 882794047046451212) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860593516682) (lf 8707610877302113878028) (lf 119860593516682) (lf 119860593516682)) (node (lf 131957436039342) (lf 7453250307880231714852) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7527046286980775231620) (lf 9150666019036560490540) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702673) (lf 141300398768196) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 8707745986390446866446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140754468831420)) (node (node (lf 972878685320454292) (lf 9371864823832450269238) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 104466222637210) (lf 141302814376040) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 107762072600644) (lf 16711885013) (lf 16711885013)) (lf 3457353)) (node (node (lf 3087335463) (lf 9372081008709192351820) (lf 3087335463) (lf 3087335463)) (node (lf 112713432342661) (lf 7231871349203642138632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056857) (lf 111063962566726) (lf 1056857) (lf 1056857)) (lf 9371846788543219826704))) (node (node (node (lf 110512261111941) (lf 9371864816135868874792) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488486540) (lf 747686058359308302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 891794099609845774) (lf 130305886871749) (lf 130305886871749)) (node (lf 9445818464107210014928) (lf 8781532975879558823974) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113810124972175) (lf 9371783754641110941742) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864357) (lf 1157552658589745188) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 11007066148) (lf 14027432137) (lf 14027432137)) (lf 1056881)) (node (node (lf 1286173) (lf 8855337977568157040698) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 666610819303325704) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 129752305156204) (lf 1810525) (lf 1810525)) (lf 3440993)) (node (node (lf 31338833174537) (lf 9372062998708729348180) (lf 31338833174537) (lf 31338833174537)) (node (lf 113812943986823) (lf 6051171644292049518604) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 15838642284) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371864807339775852568))) (node (node (node (lf 11476787339) (lf 7527055302971760164908) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 93469294100522) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 130851414065166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 8560199070791429079082) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072140) (lf 9150666020136072118318) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65425170161703) (lf 141298385207334) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262711230532) (lf 111061010382922) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3408153)) (node (node (lf 105014032031887) (lf 9372026955618059157562) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 909808497716707336) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 107763145932836) (lf 16980353237) (lf 16980353237)) (lf 3473785)) (node (node (lf 128104447385737) (lf 141298653020193) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 1044916486806503436) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621220008) (lf 91269800837158) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 9372062967922403770396)))) (node (node (node (node (lf 13221601413) (lf 9150359772062875484200) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1157554855733985288) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1062934183850901516) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 129752707809388) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86321394720901) (lf 9297996777246626889772) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719405) (lf 13557309514) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717255) (lf 7305658328797149446158) (lf 131405532717255) (lf 131405532717255)) (lf 8523571259)) (node (node (lf 810733705035423876) (lf 9372080995515052818484) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416622745) (lf 1157552660871446598) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 909820593149919274) (lf 8120901719) (lf 8120901719)) (lf 3506473)) (node (node (lf 3489988645) (lf 9298276015816687157320) (lf 3489988645) (lf 3489988645)) (node (lf 2105529) (lf 765696608175472648) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 127554758180906) (lf 14967038159) (lf 14967038159)) (lf 8855220860888101011472))) (node (node (node (lf 40134926082057) (lf 8855274917277769089064) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 1157552656979132428) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 8781415867995595816972) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946281) (lf 7453376408669798318116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789811215) (lf 9372080991117006307372) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 141302814687336) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 8707754993589701623822) (lf 7583965263) (lf 7583965263)) (lf 8523800671)) (node (node (lf 120407194837147) (lf 9371873831031705026614) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 141303082827884) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 108861584212038) (lf 16711884953) (lf 16711884953)) (lf 3359055)) (node (node (lf 96218610196615) (lf 9371909873022863589454) (lf 96218610196615) (lf 96218610196615)) (node (lf 954875284611965060) (lf 747672312719130632) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827025) (lf 13288505414) (lf 1827025) (lf 1827025)) (lf 9298239956233342550032))) (node (node (node (lf 110512261243017) (lf 9371873823335123632168) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 1157532865903755278) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 1071938084704993294) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445818463007429755056) (lf 8781541983078813581350) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 96217938911367) (lf 9371846805035894243374) (lf 96217938911367) (lf 96217938911367)) (node (lf 103366442524836) (lf 141298250989604) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027399313) (lf 13288767558) (lf 14027399313) (lf 14027399313)) (lf 2105585)) (node (node (lf 86322065875085) (lf 8043699252721969889338) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 7231763262812585050120) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 11141333030) (lf 6241869853) (lf 6241869853)) (lf 3539297)) (node (node (lf 89464347826477860678565896) (lf 9372062999808240975958) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 963883583378350214) (lf 8559928838321111941132) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129453998121) (lf 966772) (lf 62129453998121) (lf 62129453998121)) (lf 9372080980121890029592))) (node (node (node (lf 13624500363) (lf 9371729710346070769708) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904807) (lf 141300801372234) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139599) (lf 747682210068611086) (lf 44535523139599) (lf 44535523139599)) (node (lf 69277219209270) (lf 8560181070686570725444) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 114908697059469) (lf 9372080992216517935150) (lf 114908697059469) (lf 114908697059469)) (node (lf 12349530278) (lf 909820591874850858) (lf 12349530278) (lf 12349530278)) (node (lf 14832803989) (lf 10335977588) (lf 14832803989) (lf 14832803989)) (lf 3522841)) (node (node (lf 855771900802187406) (lf 8855355999663247949896) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325151) (lf 81372988211208) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 129753378816036) (lf 16980353181) (lf 16980353181)) (lf 3441021)) (node (node (lf 8560118009301034123400) (lf 725157614459142152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502125765) (lf 10335911948) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 1062942980883447850) (lf 68727060930605) (lf 68727060930605)) (lf 7895963155152276619294)))) (node (node (node (node (lf 7231862348606289805445) (lf 7600842277067709333544) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 1157503178955145228) (lf 59926403964965) (lf 59926403964965)) (node (lf 6040436811) (lf 6272631652368769122316) (lf 6040436811) (lf 6040436811)) (node (lf 69276749652046) (lf 7305658340891777351716) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 112710479126669) (lf 8043699245025388494892) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703017) (lf 15570313320) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 7305676343195658960910) (lf 131405532717199) (lf 131405532717199)) (lf 8456454202)) (node (node (lf 954862087519248516) (lf 8855274924974350483510) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622809) (lf 141300532691014) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 93468421423146) (lf 5973385241) (lf 5973385241)) (lf 3391797)) (node (node (lf 95119098552453) (lf 9298086866831360507980) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 1062934183582466056) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 11409473578) (lf 14966972575) (lf 14966972575)) (lf 6863008529720864587792))) (node (node (node (lf 84122371432583) (lf 7527172394363048755240) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390243469) (lf 76974471954444) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625469003) (lf 8781559983183671934988) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279995991730552880) (lf 891802893958037540) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 42882966880271) (lf 8043600166933097791534) (lf 42882966880271) (lf 42882966880271)) (node (lf 3959873589) (lf 141303217340526) (lf 3959873589) (lf 3959873589)) (node (lf 5436448785) (lf 8707773007988211138574) (lf 5436448785) (lf 5436448785)) (lf 140203773386943)) (node (node (lf 120407194820747) (lf 9298140897932261146678) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107757) (lf 5239505895649074839560) (lf 8389107757) (lf 8389107757)) (node (lf 1558297154291458122) (lf 1071967771921596490) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3359063)) (node (node (lf 100067236446375) (lf 9372026966613175435342) (lf 100067236446375) (lf 100067236446375)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 130855440597066) (lf 1810641) (lf 1810641)) (lf 6862891440528599253016))) (node (node (node (lf 7379454317793297612932) (lf 9298140890235679752232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 1157552657113350158) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 90169483231246) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329169461) (lf 7305793452179133595690) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6420178585566483398790) (lf 8043708253324154880046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 846777897163456660) (lf 882796795087323174) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1794261) (lf 15973122158) (lf 1794261) (lf 1794261)) (lf 3514795)) (node (node (lf 121506572181645) (lf 8855364999165921312826) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 8707502788712033533960) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 13557252170) (lf 8389369933) (lf 8389369933)) (lf 3457393)) (node (node (lf 128104447402149) (lf 9372026973210245202010) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9933258764) (lf 1646665) (lf 1646665)) (node (lf 61579698176040) (lf 90170289209380) (lf 61579698176040) (lf 61579698176040)) (lf 9150395794262824747036))) (node (node (node (lf 42333143965709) (lf 7527082324569524437036) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746027) (lf 130851816874094) (lf 131404458746027) (lf 131404458746027)) (node (lf 43435743043599) (lf 909811796654243854) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077753) (lf 8781695125257353756746) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7674638256168252850316) (lf 9150485879449511854132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 1157555957527330858) (lf 8120639543) (lf 8120639543)) (node (lf 990910679573102740) (lf 891802896105521188) (lf 990910679573102740) (lf 990910679573102740)) (lf 3473693)) (node (node (lf 999903581619609742) (lf 8855365006862502707272) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 96718788214909369626001440) (lf 91268592222216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 93469628776486) (lf 6376087631) (lf 6376087631)) (lf 3473791)) (node (node (lf 31888924573739) (lf 10805641224) (lf 31888924573739) (lf 31888924573739)) (node (lf 128107668906183) (lf 107761535320076) (lf 128107668906183) (lf 128107668906183)) (node (lf 68177238007852) (lf 891820488694218820) (lf 68177238007852) (lf 68177238007852)) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 9262121092) (lf 9371873817837565493278) (lf 9262121092) (lf 9262121092)) (node (lf 96218878664843) (lf 1157518571849728008) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668906181) (lf 130851279847436) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127393965) (lf 1044943975536721990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 41784394874893) (lf 8855247897879028072492) (lf 41784394874893) (lf 41784394874893)) (node (lf 131404458745999) (lf 11141390374) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 84671925764110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754200363192)) (node (node (lf 117108525703317) (lf 9150512901047276126260) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 1157552660737228868) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822150) (lf 90169886556196) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3440927)) (node (node (lf 1319071) (lf 9150548940839411433544) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 127552476479496) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 129753513033766) (lf 8523604047) (lf 8523604047)) (lf 6346436645261274316816))) (node (node (node (lf 13355835527) (lf 7379517376979811090472) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 1157515273583230988) (lf 59926403915789) (lf 59926403915789)) (node (lf 981897982156300426) (lf 7231871351402665394188) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203773255855) (lf 747687706016137252) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7526974222789667537028) (lf 9298086849239174463532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 2105460) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 765690009763528718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 114852675792886373586534460)) (node (node (lf 101715094446217) (lf 9150485880549023481910) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 141300801126474) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 1062957274131955780) (lf 16711885015) (lf 16711885015)) (lf 3506497)) (node (node (lf 98967322140804) (lf 9372026965513663807564) (lf 98967322140804) (lf 98967322140804)) (node (lf 5637734469) (lf 7305649318299359805448) (lf 5637734469) (lf 5637734469)) (node (lf 761937) (lf 130855037943876) (lf 761937) (lf 761937)) (lf 9297996761853464100880))) (node (node (node (lf 110512261111943) (lf 9150485872852442087464) (lf 110512261111943) (lf 110512261111943)) (node (lf 6936768500368374268044) (lf 88521021964302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 738671712278970382) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192074449) (lf 909817292467552292) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96216999387271) (lf 8855274920576303972398) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 1157532867380150308) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 8781695092272004923406) (lf 14027448521) (lf 14027448521)) (lf 1056895)) (node (node (lf 981886983952629915) (lf 9372062982216054931510) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091067) (lf 6124949611188743929864) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 127553281884264) (lf 122610245001371) (lf 122610245001371)) (lf 3539291)) (node (node (lf 31338833174565) (lf 9371927890719907987540) (lf 31338833174565) (lf 31338833174565)) (node (lf 5771952199) (lf 666610819571761164) (lf 5771952199) (lf 5771952199)) (node (lf 1777825) (lf 15570206824) (lf 1777825) (lf 1777825)) (lf 6641602569237720039448))) (node (node (node (lf 11476770955) (lf 9372062974519473537064) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 1319060) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 111060204470286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69827109511255) (lf 8707755008982864412714) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7600842271574514024582) (lf 8855401021365870575662) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228309031) (lf 1157554857747251238) (lf 4228309031) (lf 4228309031)) (node (lf 64327672045637) (lf 93468824338474) (lf 64327672045637) (lf 64327672045637)) (lf 3490065)) (node (node (lf 1302559) (lf 9371927876426256826426) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 765693309640589320) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 1261686) (lf 16980353243) (lf 16980353243)) (lf 3408249)) (node (node (lf 128104984289445) (lf 9372081028500401651824) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 882786900220870668) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355549880488) (lf 1062940781860192294) (lf 136355549880488) (lf 136355549880488)) (lf 9371846795140289593372)))) (node (node (node (node (lf 13221568645) (lf 6420241649148895789096) (lf 13221568645) (lf 13221568645)) (node (lf 95669055742090) (lf 1157536164036034568) (lf 95669055742090) (lf 95669055742090)) (node (lf 7969930299079227113608) (lf 765696608443908108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554371571884) (lf 108861986881606) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 95118293049483) (lf 9371765739143089799212) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 17248370730) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 8707601871202370748430) (lf 131405666967751) (lf 131405666967751)) (lf 8523849819)) (node (node (lf 117108525670533) (lf 9150548929844295155764) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639129) (lf 141300398473284) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 1071947980712296486) (lf 1777753) (lf 1777753)) (lf 3375401)) (node (node (lf 1351717) (lf 9371927884122838220872) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 9127772168) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 107763548586026) (lf 14967070927) (lf 14967070927)) (lf 7527046280379342618640))) (node (node (node (lf 22541666230281) (lf 9371765736944066543656) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577771) (lf 882782501436162060) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 8781397853597086302220) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 8781415881189735350308) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7527046286980976582788) (lf 9372026947921477763116) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 108861986971718) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 882783600209592334) (lf 1712209) (lf 1712209)) (lf 140754468700348)) (node (node (lf 972878685320454280) (lf 7896134305132256542774) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 855787295844155546) (lf 141302814392424) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368537) (lf 909835986312708166) (lf 14564368537) (lf 14564368537)) (lf 3490121)) (node (node (lf 3624206375) (lf 9150539936938691559502) (lf 3624206375) (lf 3624206375)) (node (lf 117111478853765) (lf 8560036922513145774088) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 127556637229126) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9371864802941729341456))) (node (node (node (lf 92919001391241) (lf 7896134297435675148328) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709974640019669132) (lf 1157516373229092878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 909808498119360526) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107210014896) (lf 882796794349125670) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 113811198713999) (lf 7600959373956556062766) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 1157554857613033508) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 11141283878) (lf 16174948557) (lf 16174948557)) (lf 2105599)) (node (node (lf 1279055281669775372) (lf 9150485882748046737466) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12684992669) (lf 78074452492296) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 130851816767598) (lf 6241869909) (lf 6241869909)) (lf 3473761)) (node (node (lf 57727112241161) (lf 9372081013107238862932) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 6272532573176966791180) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 15838658668) (lf 1908841) (lf 1908841)) (lf 9371873814539030609944))) (node (node (node (lf 13624270987) (lf 7600842279266732589100) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221931) (lf 141298653888554) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898083468) (lf 9530408974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69277286588502) (lf 8707773023381373927466) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 82209907429036952849072136) (lf 9298239972726016966702) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 104465954168998) (lf 1157532867782803498) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368581) (lf 127553684799592) (lf 14564368581) (lf 14564368581)) (lf 3424537)) (node (node (lf 122606218076303) (lf 9298276008120105762874) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325175) (lf 1044916486538067976) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 108862657576996) (lf 14832803997) (lf 14832803997)) (lf 3506553)) (node (node (lf 128105521160329) (lf 141302814277665) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 1062930885316018188) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621220008) (lf 882798995788300330) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 9372080982320913285148)))) (node (node (node (node (lf 11074183301) (lf 9297933724652820332584) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 1157555955245629448) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 1071941383105658892) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 130852219420782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95117487743109) (lf 9371783753541599313964) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719401) (lf 17248632906) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 7453232281387094294542) (lf 113813078204559) (lf 113813078204559)) (lf 8456732762)) (node (node (lf 954848893111279748) (lf 7379535399074901999670) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16711622837) (lf 1157554859894734918) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 1044928581971279914) (lf 5973401625) (lf 5973401625)) (lf 3522857)) (node (node (lf 3490021413) (lf 9372062992111659581512) (lf 3490021413) (lf 3490021413)) (node (lf 1450145) (lf 882790198487318536) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 129753781469226) (lf 17114587351) (lf 17114587351)) (lf 9371729694952907980816))) (node (node (node (lf 39584029343753) (lf 9150422822457658785832) (lf 39584029343753) (lf 39584029343753)) (node (lf 103915460059277) (lf 1157554856002420748) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688581) (lf 765688910386118668) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279995991999184976) (lf 8560181053094384680996) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 43433863553039) (lf 6863008546213539004462) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879653521) (lf 141303083122796) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 8781541969884674048014) (lf 5436465169) (lf 5436465169)) (lf 8523800639)) (node (node (lf 102814874558603) (lf 9371900852629469298742) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124061) (lf 141303217029230) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 108861584228422) (lf 1794139) (lf 1794139)) (lf 3391829)) (node (node (lf 100616656707719) (lf 8855419053356566134862) (lf 100616656707719) (lf 100616656707719)) (node (lf 112163609419908) (lf 7305676339897124077576) (lf 112163609419908) (lf 112163609419908)) (node (lf 2105567) (lf 13288521798) (lf 2105567) (lf 2105567)) (lf 9372026932528314974224))) (node (node (node (lf 6198790635083801870468) (lf 8855401018067335692328) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060971) (lf 1157533965415399438) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 81373390864398) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727597867093) (lf 8781559997477323096102) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113810124955783) (lf 7600977388355065577518) (lf 113810124955783) (lf 113810124955783)) (node (lf 103366442524820) (lf 765703206922960934) (lf 103366442524820) (lf 103366442524820)) (node (lf 16174948497) (lf 13557203018) (lf 16174948497) (lf 16174948497)) (lf 3416479)) (node (node (lf 121506572230805) (lf 8855355991966666555450) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 7305550239107557474312) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 11409768490) (lf 6241820749) (lf 6241820749)) (lf 3375473)) (node (node (lf 97318121824421) (lf 9372081014206750490710) (lf 97318121824421) (lf 97318121824421)) (node (lf 113263121064070) (lf 8707502790911056789516) (lf 113263121064070) (lf 113263121064070)) (node (lf 66527500509225) (lf 765702106941571108) (lf 66527500509225) (lf 66527500509225)) (lf 7379454319987958022172))) (node (node (node (lf 7453250302387237781643) (lf 6715425585324827770924) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 141302814638184) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 765696608578125838) (lf 44535523106831) (lf 44535523106831)) (node (lf 2039929) (lf 8560199085085080240196) (lf 2039929) (lf 2039929))) (node (node (lf 114908697043081) (lf 9371765743541136310324) (lf 114908697043081) (lf 114908697043081)) (node (lf 104465954168998) (lf 1157536166317735978) (lf 104465954168998) (lf 104465954168998)) (node (lf 14295802005) (lf 10335977590) (lf 14295802005) (lf 14295802005)) (lf 3375389)) (node (node (lf 999887088878043278) (lf 9150503904843137646664) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 9371806279240076607646) (lf 81372988227592) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9298154428528259072156) (lf 130852890460196) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3506557)) (node (node (lf 8560118009301034107016) (lf 1157503178686709768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 90169349013516) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 1071950180138205226) (lf 62129722466349) (lf 62129722466349)) (lf 6641602572536254922782)))) (node (node (node (node (lf 9597689991) (lf 7895990182247599030312) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 81373256753164) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416455883) (lf 7305649320498383061004) (lf 120410416455883) (lf 120410416455883)) (node (lf 69276749652014) (lf 7453232293481722200100) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 112711552868493) (lf 8855355984270085161004) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 17248878696) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 7453250295785603809294) (lf 131406606491847) (lf 131406606491847)) (lf 2072701)) (node (node (lf 1253401) (lf 9150422830154240180278) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1157552661139882058) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 93468421439530) (lf 8120901705) (lf 8120901705)) (lf 3424565)) (node (node (lf 99517145063557) (lf 9371900864724097204300) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 1071941382837223432) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 108864805060676) (lf 17114587295) (lf 17114587295)) (lf 9150404794865009737744))) (node (node (node (lf 92918464454791) (lf 7600959370658021179432) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577765) (lf 141296640376844) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 909804098328018956) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279994892218925104) (lf 891802894092255268) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 42884040622095) (lf 9150404811357684154414) (lf 42884040622095) (lf 42884040622095)) (node (lf 450613) (lf 17248239732) (lf 450613) (lf 450613)) (node (lf 7583965257) (lf 8781559984283183562766) (lf 7583965257) (lf 7583965257)) (lf 140754603065566)) (node (node (lf 120409073901723) (lf 9371927874227233570870) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 666609719791681544) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 111060607467594) (lf 14832853195) (lf 14832853195)) (lf 3424599)) (node (node (lf 95668787273862) (lf 9298276019115222040654) (lf 95668787273862) (lf 95668787273862)) (node (lf 47834058006599) (lf 8560172030501967134728) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 13556940874) (lf 2105565) (lf 2105565)) (lf 8043483061248158040088))) (node (node (node (lf 7379454317793767399558) (lf 9371927866530652176424) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 1157554856136638478) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 91268994875406) (lf 121509793800333) (lf 121509793800333)) (node (lf 68177774944340) (lf 8781532978078582079530) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 7600770206283894702214) (lf 8855364992568851546158) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499191) (lf 1157532867514368038) (lf 1499191) (lf 1499191)) (node (lf 1794263) (lf 1212532) (lf 1794263) (lf 1794263)) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 9371873833230728282170) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228243487) (lf 8781289765007005958152) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 15570518120) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 128104984289447) (lf 9298276025712291807322) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453701) (lf 84672328597516) (lf 44535120453701) (lf 44535120453701)) (node (lf 65977744687144) (lf 765703206453198886) (lf 65977744687144) (lf 65977744687144)) (lf 9371765730346996776988))) (node (node (node (lf 42334217707533) (lf 7600869300864496861228) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 141303217291374) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232104534031) (lf 1044919785475604494) (lf 52232104534031) (lf 52232104534031)) (node (lf 113643749955258445145505848) (lf 1044946172144058442) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850312) (lf 9371846808334429126708) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 141298653626410) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 909817294615035940) (lf 1761367) (lf 1761367)) (lf 3490077)) (node (node (lf 270367) (lf 9150512912042392404040) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 93467615510536) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 107763280150566) (lf 6376087583) (lf 6376087583)) (lf 3506559)) (node (node (lf 3087368235) (lf 17248092168) (lf 3087368235) (lf 3087368235)) (node (lf 119310502125705) (lf 108861046964236) (lf 119310502125705) (lf 119310502125705)) (node (lf 61579966644268) (lf 1044942876025094212) (lf 61579966644268) (lf 61579966644268)) (lf 9150404802561591132190))))))
set_option maxRecDepth 524288 in
private def p33952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ddc5948401162e0f7449a8515078d3dde1838309105e01543e44935927e2854594840108161b3c36a89431eea18e43ad86d90ed21bbc4f886d3128e1b444a486c50b8a16fc340865909fa23dc091810d0f9118e649f86cf0daa250c36285c90b7e16dc31f8639097612d42618613125a24d43d0846f01e612b27bac2a5054e20bc02987a09ee724fc36786d512861b444a483ab125a17cc50a840b16513dc626180f09edf0a9c261863e9edb0ce43534f6b867e158434086a71eaf1d9c7a6c7730ee124fe36786d3128e24fc41783070da23d344a486c51ec63d5a7b4c5c907360e6404f81009ec7195c28d85590d0213ac77f87669eaf24fc36a86d10c1210bc7a686cf126e3d3c53b84f707522c1a7a7c6d30daa179a49fc6cf127e1b54368860b072a3d3c36786d3128e1b543688f4d12923d4e32c85e5165924fe36a86d10c161b3c369894712920e541c783871de223dc32c893f1ebe3d8a49fc6d50da2182c1cc83951d6208ec49f8a3b008e3d4c01281f09e9f3bc447b4f4d8d9e1b544a186d3128e174449485d3105e173c36889490b9217141cc83950c163bc447b86591e9e07dc0fa84111d6200a40e18f4d1ed13d3e36786d3128e1b444a486d51286174c41783950c163bc447b86590ba224a4023804d00aa3d5c75881db1e9e3da67af89229eaf1b3c36989470da2252447b865915020454003808f127e3d5a7b3c6d10d9e25243698947126e195c36a89430ba224a42e9882f008e015449f8ef702362a0237ac6df0de93d96023804d000d2a0e541867914ed3d8e19589229ec315840a94f5f86462bfa7aecafb146e086c5674f5b8daa1b443054f598b8a0e6c1ca812c927f24fc55f8071000e2a0458d86cf0b921714005801914322c3420783e5125124fe55f893f15013d5e57f8a3b0d9e0e641c78f5715a524fe36786d512861b444a489f30d8a0e641c7893f0fbe158419f81510dfe1b743bb86a70be217d44478251049a005c7aac071000d24fe367815514763d5449f81031eb21f2249fc6d10d9e252400381370272248c349893e9eb328ec36785c907360e641ca838f0016005c50c81011ea62b4c3d0802f105e07c478c827715fe3d5e123821b111d3d5601180271ea53d3e7a78f51000e2bac3678399070e01c40358aff14c60a2412e88c29ea7298c36785c907360e6450c80ff01d61e827a8c38f070e0cb27a7cf4f002e2a027a7caeb0d9e0e641ca8ad31502002c50c81f1039220ba7a6c6cf0daa250c3688949071e0e1c19582050c16223c7a5c5f516653d26035814a9e8f1b5436786289e8b01940034f439e5e2ada7a0c5c90b8a005400484129e7f0e641c38029004e0a2279ec06b000d3cee36a86d10c113ce6367859b0b991a362f0868c9e6f0ac40cd81f086b7145436582fd06b619ac79ac37d0cfe3c243914f27899a3c9a799cf0702a53c462db86cf1e213cc61c385b702f504de09b80069e5f01940544f1f831215a478f4f2d8e3a0b3a795c189068a0d8c1ce4f2985520932793c3ab081d3c7e2c785cc9e2b131c2c78f1f1e2a173420f8f258a560eea32ac6d509a61952516ca2d14620e72791c3ab0ad6119a790c6d50ca93c7e2b1856507753c7620f84a89e3718d43104f15898e3c542e648018a9613823fcc801016e02d43fc4801900202cc4674f19838607c278bc19b03ed3c561fa84a89e270f340034f118c5612b2787c06501493c3628a8f069e171b7c3aa4f098db21da2783c5af0df21dcc3a5414f8e4e053a782c1890ae6028c0b14f038b5e3c06274874b1dff1dcc39b47518dba1d442d7471b867a1c6a77ec5b309513bee1e6802a8e3715742fc822908861c6c399c7530e651de63bd87789df307d401484109def0ac41a4819b048d3bd60c58ee50b8a0e72779c153059e1bec3b5871e9de3066c777c34905a904ae0c5812a82eb061c0ba47278dfe0df436e872695af2b5c56c839c9ddb0d8c1944eeb8052001a774c2d103b2069a537c52f1dc929b65368a6f07393b9e0c58533025d3b960c5812e9dc30cfc77046bb8d8e161c35d4ee38d8e1aea770c6c90ac20df40a987211dbf1dcc37c4edd8d9a18f4392c37d0eba1d7c3924edb8ee61d6276cc3f707a53b5e033823301491d5e00283da8e6b1d5c3bd87349dab1b5436886cf1386185c4dd4ed384be099c528483787320e3c00d801504a120d62e4839b0732027c07e48318daa1b4c41b88310ba220d2768c25304053b3e12e82029d9b018c75249d18daa1b4c4e84ecb800e00341234ec9838a073c0e58a1b15aa3b1e00681a49d8b1b543698ec38bca0f741e24ec187ba0f8c1f38b0f14363afe00783b69d7b003c0034ebb802e001a75cc6d50da617542eb894093a317542eb89d09d6f1b543688eac9d6b005422783ba9d631b543688eb09d67186c30b89309d6308d43054eaf87ee1792756c44d0c113aae0e581949d53099c0d84ea7967211ec58e4ea5802a001a751c5c50b7e005c00d84fc9d43006427b811c9d3f010407f4e9d81e6007c03180e09d3719b447948ef8cd62702439c6d50da223bc4394e99958e072c5834e9780c63a5601380069d2707140d648ef8daa1b442fb85f911dd21ce43985f310e13a460318e8f803e001a746c063000d3a2e21c83a89d131b5436782790c553a1e12f82029d0b2be412f8b2a9d070e641ca81b303e5) (ReplayFast.packedGroup 6 0x256c79d86d1135a1b544d385c907360e640cd819f03da228c080888f0f5d3d6636a86d303ba179a796cae714130bc44d1c2eb0c710d6e36986cf13561b444d6865913e60ce44ad86d5134e17241cd83990bce17940e281ed03ba0f740808aeb0f5e06b40d782a7074a0d6c58683c707ee2c6a4adcf3b0d9e1b444d68b29128f1a845964943804a001a49fc6f90ee61bb249cc6db0eb924de0648006926b009407f49298d9e1b444d685bf0b6e0e3c1c3832f0a96256c34989a291ef004c16e48c387320e3c12880670491223e0a682150bea01ec0578a36905f1b543698b2d15a607b42f747c9941a28241f18a128f4300fc003476780361cb600781f68e2f0e641ca81f303ea003474746398d9e1b544a18639125212fc36989470ba21b444a48717111e17d436282a10c7e1d6c36c86ef0ece1f2418481830a3e048238bc6cf0ece1f2449b86d512861b4c4a386391252174449f86d1129217241cd8399072a0e3c396865911ee1c5c49685f31652230c16e824904a2044c08880670f42001c053802d006a03fc41780251e6d230e36a86d3033617ba3d0c93f0d9e1b544a186d1129217cc50a86d3128e18e449485d116521d9c3e483090a3e12fc3628399070e24d431f863705360a941538613118620bc3d081e301e60a4249ac1830fbf3dcc3ad47178d9e1b4c4a387670f920c240c186391252147c36a89430fbe1c5c04f87a1054e3e0449a47178fbe1b3c36989470da22524396865911ee1d9c3e483090daa250c31c89290ba2147c25f893f0b9216fc1cc838f08de09441cf818f03360fc44178731054a075436f87168e5b1b3c36989470ece1f2418486d5128618e449485d10a3e12fc49f86d112921b142e485bf16661a042f9876d125a1b6c39687df07e23dac1cf846e8fbf1b3c3b387c90c7224a401680311ed21e823b3c9370d9e1b544a186d3128e18e449485d10a3e24fc36889490d8a0e641c78f7b1eea3d64086810711ee1f7c19c83030d0224e43b382510dae063c7964f75926e1b3c36989470da2252432c8f7511ed3dee49b86cf0daa250c36989470c7224a42e8893f0da225242e285bf07360e541c7888f0bea2ca4599865911ee043427e82dd0262003c7bbc1ed03493dd60868f589ed701e436786d512861b4c4a386391252174428f84bf0d8a0c2434087690db224e40c186e30fbe026c3d082a701e124e603c86cf0daa250c36989470c7224a42e8851f0da225243628f6b1eea17cc3d0809f125924de36786d512861b4c4a386391252174449f86d1129224dc1dc8837111e3bac2fa8b28926f1b3c49b86391dd616fc2e4893f0d9e1b444a486d5128618e44948939125a11bc03c846500d21b4c4a385d107320e5459485f5111e027c05080a30f421f7c7bb830706120c0c41787c911ee066c0fb8043000d3bae36a86d30bc924e62f983a1161118e636786d512861b444a48639125a17cc49f8aa28c7318e401686d50da617242e289391dd60eac2f384129dd71b3c36a8943127220bc31c802d0da225242e283951dd617d44478f690f4200bc7bd4eeb8da21b3c4a486d3128e24dc32b893f166524e649c893f1dd62cca7b3c011000d3bae31c802d127e1b3c36989470da225242e485c50b7e0e6c1cc83950cae196449b88f707563c9c27e811108ca11bc0088069000e009c01480ff1e6e029249cc639005a24fc36786d3128e1b544a186d1129217242e285bf072a17d47be888f1ed21e847b3846508de104c207806900f2028405185cf0fbe24e47ba865911ee3bac79b49398d9e1b4c4a3851512720f3c0034f758da21b3c4a4833f0ac2061436989470d8a3dd27bbc6d10d9e252419f8561030a1b4c4a386c50cae146c7bac6811efe1d9a7b3c6cf0da225247be86d3128e1b141cf83ab126e195c28d85591ece173c34087670dae1cdc2764f678da21b3c4a483ab126e1b4c4a38657075a1b544a18639005a17d4447893f0b9217141cc8395071e10440fa802903862cb431a8b3704f23de41264639927e1b3c36989470daa250c368894907320e5431c85cf0ba620bc7b38a1503ee17d4447819b11ee196450c4f678d9e1b544a186d3128e18e42e9882f1eea3ddc02a804700a601343e487a1030614842618f67125a3e1436786d512861b444a485f3127e16fc1cd8399071e28dc03e807f0fbe223c0b18f5504993d9e36786d512861b4c4a386390ba620bc02987a100aa1f2402680471eee3dd449f85c90b7e0e6c1c78f8708de11ac1d58f891ece223c03d87df1f1b058c7c5c073000d3e2636886cf12921b4c4a389370cae28ea7c3c6cf0daa250c26186d3128e14840c18f8580f23e0e0788f818dc63dce36c86ef02453dc604880068c7324fc36786d512861b444a485c90b7e18e42fa85f3111e24b47be8f711ee611bc03c809f01461e843ef8185054e158419f89350dc23dfe36b86f902a53df636786d3128e17141ca83091eee3dee77287c89ef3024c0034f718d9e1b4c4a389370da2252432b8a190d9e1b4c4a389370a361b444a486570d8a1a043b486d90dc61b544a186390be624b42fa888f127e17242df8f75126a11bc2058b2c926b01e404f87a1030a3dc231cc93f0d9e1b4c4a386d512861b444a486c5142a2ca4200840b1eea18e43ad86d90ed23ddc49a89370cae146c34049358d9e1b4c4a3893f142a)) (q (ReplayFast.packedGroup 6 0x16dc00f86a7138212a420f8455028a13b237fc5c50b6e0e6c1ca83871dca007c0be44ed8b9216fc23384150da61b3c276880b0dfe270420f89e10afe0544380853d0dbe1d1a37fc399072a0e3c1c38ef50d4f1b3c36986d513ca00f400f804500861ee44cb88670bde02d42ea8a5c89db16dc1cd838702f1041636986cf1e76034408187ed067e0de42ac86c50d4e1ddc36e86ff02a1040e36986cf0b9216fc1cd838f02060414489865d09da001c048846700e6058a276cb1b161a17242e284ed008a103a276c6d50da61b3c4cb83e507c6286459680430bdd0de636986cf0302060c3f687d3020a27cc32e891281a33cec27186d30d9e17241cd8399003211841dc837901a2060c0c287d30f72014408040d18d9e0de436980d10a2227542e285b70a1904f63bd870281a31b4c36783790daa279479d844d00320e7c2ac86c50b9216dc27680d10e6e16ba068cf3b003211341bc84e307721dd436986cf0daa17242db80d113c204f440585891382129c254806b000e0364315413d8b8a0e5409e8135000e045c780c0451dc9034636986cf0b9216dc2be857f1382202c25480d701a2001a3bac6d30d9e16fc2db87750a9627823bac6d30d9e16dc1cd83870afe05e44054737896a130c23c89c10f7212a4061800689db156478044798d9e1b4c36a89e50b9216dc25a84c313821ee406484a886f33cec226839f085e156436286570a3613b439b87390dae1b643a587750d4e0de43628b1b164a106423984790b5d3e3e03a80069f1300641dd4f87824a24fc0a94f8580ca3cc24cfc08b000d24063e483ed12011fa636a86d10d9e1fa44cf89e6926b0e641c782510fd224d27bec0131eeb01a40034f2d966a0e541c38f2c9187230c0034f6b8bae218a7b1cb0f08722c9a494c5d310951f2e2e485c508261b5436986cf0fa21f4c49487ca9ec300cc5094ef38da21b3c2e485c50b6e0e6c1cc8395070e3bcc013802901fe05f477287bb101a1f547a58eeb1df63d4e4e180b514893d2e36886cf0da627a436a89e70b92171420989990ba200c45094ef38da21b3c36989e90daa279c2e485c5081e3bac49489989db714344d5c6d30da21b3c4f4866b13ad267e2fb88b492f707cc02385e4926b1b4436786d513ce17241cd8399071e040412887bb116a01fc2fb8a368fd31b5436787e8925317443e48b0712030f9458a48a38daa1b4c2e285c9081e17bc36789970fa6219c01a87c8909b1b5436985ef0d9e27943e888631326175c01a8a128fd317cc2fc88ae85cf1b5436985c90b8a103c2f2409b8d9e1b444d682e70b9e026c36989ab0d8a0e541c782d5120219641818a811ec6267c27b83a916191f3620583b68e3f1b5436981e30bcd0d6e0368e8e8673196454042e78672026c79d835b11861b3c1c7839904a2004400386d313561b544d3871f109a174c4f782a5060e01e436889ad0d8a17241cd87cd02aa1fa4053833f029e0b9c010893485cf0e541c38ae505ce0bbc31c47cd8da61b3c4d586d5134e1c7c42685d315691ebe0178a1286731b4c36789ab0daa269c19c871f81363cec1ad88c3071e0e64128839503ee07cc010871d8012001a1adc09b1e761b3c36989ab0da226b436a89a70b7e0e6c1cc8395071e228c2fa8b290ba2174c4bd884d1df207dc029804d0f5e223c3f4835b1eba3d540b1435b8152019c034806512510ce642685d314ed026e36986cf13561b544d3809b109a174c79d86d1135a0ce41ad86a116510d6e36986d50136179a19cc6d30d9e26ac36a89a7013621342e985e71659026e1ad8079031e1b3c36989ab0da226b436a89a70d8a026c4bd84bf0ba20ce4451819b1ea6240219cc2a10bea0cf4114863f1db61c6204dc35b00f2063c36786d1135a1b544d3809b005a014c3d78185054e130c07886e10dae1c6419c89010336228c2fa833d04510ce6367809b00aa1f3402987af0da626ac36889ad0cb21c7204dc35b00263cec36786d313561b444d686d5134e026c32c86571202267c0cd88a30bea0b3c0888a78859f17241cd8399015e02b403180fe81370d6c0098079031e1b4c36789ab0da226b42e4839b07320b3c3d780ff00c6026c3f480ad0ac20cfc0cd890106060604779409b86b63cec36786d1135a1b544d3809b1e950b3e79d86cf0da226b436a89a7059e066c7a542cf8d9e06141ad8079031e1b4c4d586d1135a17141cd839512020ce4181871d0f9a04c4167871f0db21bec7b58f610fd13dae0aa8abe8e3b1b4c36789ab0a420c0c36889ad067206140c782cf0e3a1b5c376812086b7063c79d86d30d9e26ac36a89a707320e3c1ad85d10ba625ec426895b0f5e3dac0c28f75049a066c48086d30d9e26ac18186d1135a0ce436a89a70ba621342e8897b1e760b3c38e86d70dda3df401680550f9a3dfe29081249efb173c1cc839503ea2ccc31a8e89166d3be62e485c507320e540238ef89ef700a40fa4f759ed61b3c36a89a71e761b444d68f4b9e96228a7b9c01703513dae36786d313561b544d3835b0ba225ec2e9884d12b61ebc79d86d1135a16fc1cd838f0cb2195c480899f0336067c451888f0fd204440b2495b8b920e6c1cc805302010d6e79d86d30d9e26ac36889ad0daa269c2df839b071e0d6c480895b03363dac45187e90bea059459981110cae267a4adcf4f12b53dae367835b1202) (ReplayFast.packedGroup 6 0x1edc37c8993053e1dcc3f64721954e2a7c33c8aa88e330e541c782d686bb3d1419442298da21b3c36a89e7115e0cf419c89431012213443186d313ca013c3e88309030601e436285c90b8a104c4c9810307ae0d740d988f106be0a541be87210dae1c6411487e901361f9c003435d8da21b3c36a89e7067a250c404884d10c61b4c4f2804f0fa20c2429081830d8a18e40e1835d12da1edc14f8031137b0df4091872313071dac377496d8b920e6c1cc80cf01fd0ce600980110da21b3c36a83389287218c4948007002224a443186cf0daa001c00986d10673279c36989e5072a0e3c19c4105820a2c6a36cc7eb0ac21b6449f812092530e6c0318f84909b218c4268929000d213636a804f0da60e641ca8013001207c442685e71e810ce616e8339122124a636886cf0daa279c2df85b7071e0e1c033806500d20cbc2a5896d0d262772486c6d50d9e18aa480c6d50d9e1724788862e91ff1b543678399070e06d4314829090c729a436786d30daa279402787d10612148403c86d113ce1b1440585a70ac215642ae87eb1396026c08880a3013a244445787b70cb20a7c36e86810b9e22cc018802f13263be443148b383063e0a36ec1830ede1b7437981209147272c088891090171b3c36986d513ca013c3e883090a42060c03c86d113ce2a9c09086570cb21bb44e589110dae044437c86d90fd5201636886cf0daa279c36989e50cae19644e5810d1221041e1318ae8809f0e641ca838f070e3bd400486d50d9e1b4c4f2804f000e010c02285ef06f22a7a027c39b072a171409686d10d9e1b544f386d313ca16dc1c3806302fa202402787eb020e024404789cb0136184445786570dc317e4599404f82fe019403380790da21b3c36a89e70da62794362838f0ac20cfc36c86f90dae1c8437088af009e218c183829d06fa0d741ab86391dda25b2027c6cf0daa015402789930f6e0a7c3f646e18da21b3c36a89e70ac205fc03c86d90df21b5c370806300ce00b41cc838f070e022c04987b7013612f40788299054623c4431828903b63cec12447ed8daa1b3c26081810dc217141ca80f1005a00c477287d08fcf1b4436a85c90b7e1f9c04980690c1611923f3c6d50d9e17242df839b0732119c0378073084203f479889bd0f6e202405a8a488f970a6c31f47c98226154c1f18e8515c9154e5708af304be2c62068c6d50da617242e28553081e179406847ad84be281a089caef1616097c56f410594320f9458640d18b8a17242a9840f01a21b5436986cf07360e640818993132e260c3e489ef165a196447f8111021a044c3f387cb06121fb442582a5020a1eb408080ff00f2018c7708007018a031c402835f11a91fb62a981030b8a172420786cf0da6265c3e48b2d0cb223fc36a86d1026a182a3e4c5bf0aa6171436785c9081e040c36989970daa1b441cc839506f207dc0fa80170f9218243058f69026a09143d688ff08ce196451d80eb14c61f4e03789428f931b4c3678997143219e450d45538b92171400c855308221ece27b83b88f5f17547b047778daa1b3c142862a8eeb034c06c80068ee32c5458f847b1655154e36a86d30bca034436a86d30da21b3c2e28553139a3c9c30447478cb20c0c38185a50d011cde36a86d10db710bc30446d9867e054a2a9c0d10b9e1b5436986d10d9e1b142e285e70c12182c7938f6913961ecc26182a70c7e1d643ad86d70db21dc43b485530db627122a9c6cf0d8a0e5426f89c71de2154c48687038cb23db236dc6cf0d8a0e5428a8ef1121a19641818680820724043e48b0307ce2c1a068c1030cae034479d842f0db62cb45868b1b0dff0f8c1d246db885e2c3436a86d30bca13b61ee83a488f3179402385e686f31b5436783790ba23daa1bcc6d50d9e24a44c9413587320e5478b41058ba61eba081c0d11e76156427186d50da61b3c4f2837902061f4c28e81050002045c08d8479026a01e422a80a3013a055445987b905421bfc36986cf0d8a17242db839b1e6212a440589c10b1202d42d780ed0dca1d3a09ac479000a1b4c36786c50b9216fc1cd8399071e119c0b186ff09da03f421689c10f7204d409d880b12e2162405a83570b5e05ac09e874889db1b3c36986d513ca1b142e485b707360e1c20f89e109da1ee415384ad0c2618ec3ae86db0e9e16bc2bf817d10151bfe36a86d1072a007c01288a31e6e182a276c5c907360e6427644798d9e1b4c36a89e50b920e6c1cc84b5098611e44e087b908aa13b606480fc820b3cec276800b020a138c2e485bf08ce1a9e2df839b071e3e3408b44ed8d9e1b4c3e985c90b8a0e6c1cc840f132e041408087b900620b9c3e441059e7600447b884e3022d040e1bc86d30d9e034479d85590b9216fc1cd81030fda0cfc082865d1226042427680070dfe202c38186a708ce024c0468f0f00c63cc2381c5c90b7e16dc1cd8387005a1c0c0bc807308cd1bfe36986cf0b9216fc1cd83990dfe00b4381846700e610840378a49138203f405a87b88e071b3c36986d513ca01e4049808d02a622cc3dc86fd0542130c07886e58db61b9237fc6cf0da61b544f286c50b9217142df85b7081e265c28c84bf0d4e119c03c80631e6612a42c489c08d4f1b4c36785c50b92103c4cb8073155a2ac41f28a0089db0e641ca838f070e3bd436786d30dfe202c00287ed0b92))) (q (q (ReplayFast.packedGroup 6 0x11c36a85c50b6e0e1c42684111eb2272c48082890c523e3c254484d81121b3c36885c907320e6c02680ff0f761b4c4f4804f133217447758a5d142603ac51a48058daa1b4c2e286a7881e26642f2810282671b3c36885c907320e6c02680ff0f7604cc00c801705ce1eba099c0890d9e1b442e483990736013407f87bb144227ec0758a408113013402386d10d9e0e6c2db8387026620340bd89291e8a3d9c0444133808e04cc0088f750da21b3c2e483990736013407f87bb0daa16dc25489c3016a296452b847b0c5229822d5c44f00d2029a099c6d10d9e01e42e483990736013407f87bb0da627a402785c5072a04c43ea8133073e16ac4cc8411148229cc05a8ec48b57148426182a7030a174401880f107e21ba4395873082671b3c368839b072a171409887d50b92103c4cc8105806227ea044c6d10d9e17242e280150026103c4f281051331013636886cf0da627a4027802d011217442e9899910d20a9402a80530faa1eec1848521098622cc36786d1009e1b4c4f480890ba226642e9886900a61eec02a804d0b9217142e7840d054a00b4023813303b6272c30985a780f2013c26186d10d9e1b4c4f487d50a420c240c186c5024a1bcc3a987610c7612ec3f7880500fa22d44d6819b0756245408d89cf0cb62a0225dc39b0b7e0e3c0b186d7000d04ce03c804f0d9e1b4436989e9011217444cc85d310d2014c3dd84c300aa1f542908309030601342e485c50b9e1034152802d008e0e6c2df85b7071e0494377876b0dc603bc04584bb000e045c3538163095204cc42689c2897701e436886cf073616fc1cc838f075626b403e807f0fde22d40b18f55048d022e36886cf0da615644f440898da21b3c36989e912da24444b68a9f0d9e1b4404487bb030a00b404587530de61b4c4f484bb10d201547bf87d4897707147a7408b8d9e1b4404487bb12da2a7c04e82a5005a1b4c4f4804f0d8a1c543b0863d0c26272c0d581e310d20c1c0e9408992da00b402386d10d9e1b4c4f4839b0b920e6402580fd00a6014443487d5060e1b3c3688943135a1b4c4f4852100f2001c044808b0fde22d42af89e6853f156c14f409d805a1b4436786d313d2013c1cd85c9073216ac2d384c309761eec4d680fd00a6014404f809d00f221a43ea88b50fde0c1c4f3c33b053d0a9602786d10d9e0a94153886900a61eea4e5c5c90b6e0e641c389ca93cb1b4436786d313d217142df8395071e0b7427e89dd922a196c4e7496d9dd62a7a461ca4b008e1b443678007118622d452f8227043a28740338a50808f1b4436786d313d2013c02389990ba225b454f49cb895a0a443ef49c7852223d24b6c0471dd51f7e36886cf1386013c47a861913b9011e36a86d10d9e17242db89cb0f7625b423883cd0952011c4f28f10808f25b44e38613009e1b3c36889cb0f76130c15381850da627a4362802d008e011443487d50ba60c1c29087df0c7927964e586d50da617242e28399072a0e1c208840f0bce06d40f8828913ca279c76289f3941a03ac51949e780020014119844f015127967628a5693bb1b4436789c30daa23d431780b714c125b636886cf138627744b689cb0f761b541cd85c50b6e0e541c3812f02fa1f5440680b513ee2984017862f11fe21a24eec96d009e12d436786d113961eec15381850da627a4362839b0b6e0e1c016804702fa21a440685d3016a18f407789d58ec227363a986e693970e6c2e483991d3d25b636886cf009e17142db8399070e184c30c88f5052206e4014896d1291271e2e485b7079a12b24e2c6d50da60e6c2e4839901fe010401f85ee93270a9c26180ec92db14343f54943811a001a49fc0650e392446183830910d201543ea48af8fd62522451c00b000d0426084800690c71b5436985c90b6e12a41e685e4909b02d440647af809e1b4436785c90b8a0e641ca81f7082221a43d7899890770874566480b80ca3d9a404c019000d1f4636a86d10fa2026a402c04f0da21b3c2fa807b0fdd1fb600783f9076d1fae4d58aa88fd3125c216470d875611ba36fc6df0e191f6e1918aaa8f031b54368809b0c221fa43c047258e4a18fa3c8c04f0da61b3c4b885d310751e063678399071e28dc12687db0f0202043c847db80fa01fc3ed408f95ca0bac597404f954e0e3c02785bf07361b3c36a808f0fd6059436889e70da6279432b865911451f9e0358e948fa318443f48a368ee72acc21f8a248e27060438947218a361c660c083090e27049449f81508df3091c30540d18be20342378c38f0732091c36a86d1013618443f48f5c8dc301b400346d987422c3236bc5f10b9216fc1cc838f00e201cc126846b0fd2026a047c08f0dae1be436886cf0daa279c19f8561067306040a8422980de001a047c6cf0daa060436989e50dda023c3e8852106120482047c5c507360e540968805154d013e36886cf0daa279c36989e500f2013c3e881830a420c2436c833910c6001c36886cf0daa279c36989e50452244432c808f012222bc30886e1013515665418a8084531b5436982290bce1b3c36a86d30e422792167c6f10ebe1c4a14fc1831f0d08a636786d5072a3bc4426838f05aa076c7ac818f0e321b444f38229053e272c2ac880a853f1b4436786d513ce22bc19e833910c6013c3e8818300f2044400387eb059e02342b081530756) (ReplayFast.packedGroup 6 0x16fc02382cf011601ac1c7839b00c6058c3f785c907321b4c36a804d00da01bc17781010f76013c0c080b10d8a173c2c285f11ede1d843a986e7132601ec45a807d135a02742e283af0bce3c9c77b811c8b0b17242df8399071e09342358780875f3bac02642ef8816179216ec047059e022c0318a2115021b4436785bf00d60e3c1cd81630fde01b4026809d0da627a42e485c507320e54080813113f61eec3ea802f006201f403d8869133226b445a8f271dee2772167c6d10d9e1b4c4f4839b0b9217141cc8395071e003c00a801b0032040416e81310f7624543ea8a8113f6196c01889cf075e2662045c0070d9e1b441cd8395008e171400f812f0faa009402685cf0da627a41c382ef1292148418481830d8a048454486f305d61d4c3b7867e809b1b4436786d313d2013c2e485c5009a022c16785d10ba626644348f6508210b3e045804d14ee006400380470da21b3c1cd85c90b8a0e641ca801f004a284c20881f5025e266443480350fa90a96003801f0821022e026804701621b4436786d313d2013c1cd85c90b8a16fc1c7806300d6058c3f78181011617442e9899910d21044029802d054a01543dd87d509860c242908f8101dd013602386d10d9e1b4c4f4804f004e0b3c4cc85d1009a0224003404d801e006c026455984ee084a167c047004e1b44367838f070e0fe4026801b000e01ac03683290fb625ca045c047011301ac55a404d808e1b4436786d313d2013c1cc8395071e07dc43485d3159a29dc00c80071d9a01b451a824715f2086c45a40478da21b3c36989e9009e0e641ca804d0112022c023809d14ba17442e9899910d20fe40fb409d8daa1b4c75740478116013436886cf0da627a41cd85c90732027402387bb01fe10047754047811602244f5804f0d8a173c1678559008e230c03c85f1132627547b7455989c602240458a5514c6279436886cf0016042c4fb87d500620e9a167c08b14c6022436886cf0da627a41ca838f139e196c16a8914808f022c0238a1d0976297c003808b0112292436a86d10b9216fc1cc838f00e201cc082c24708ce1842045c04d073617141ca808b020a100409782ce87df0044183c067000d0b3e36886cf0faa1b3c36885c907320e6c026808b020a100407f87bb0b6e0e541c3817d101a02cc05a88f513860f2c3f589ff129200bc17b81b310d104ce4f28a80820b022c044804d0da21b3c36989e9009e0e6c2db8399072a0e1c54f85d310d207dc02987bb02fa203405980b511ea270c74183cb115d02765318a5d0cf22992044c0890d9e1b442e483990736027407f87bb030a01341de85c50b6e0e541c3812f02fa1f544068031133204141e58f52820b1b4436786d313d214841848395070e275c2c28aa702421bac3bd873d0a0e19e44d58a9f12923d6417b4089813a1b4436786d313d20e6c2e28395025e1f542908309009e1b3c36885c907320e6c04e80ff0f76130c15381850112005c02386d313d20e1c08f812511661bcc3a98761020a173c2e885d31e96266443485a70c2618d450a81331d620a3a099c6130d9e1b442e48399073603fc3dd85b70fbe3adc2554105809e1b3c36885c907320e6c04e80ff0f76130c1538089002e013402386c5142618fc77583f7097502760c786d10d9e1b4c4f4804f005a022c152809d00a6014443487d50ba60c1c1f781830a420b3c092409d811601341fc809d054a00b40448017008e1b4436786d313d2013c3628399070e1eec0c281330ba621a402a81db0faa156457583090a4204944598a630de612ec3a98761020a18ea2acc6cf0da2022c36989e9009e04cc2e9886900aa1f540ed87bb030a01341fc809d054a00b40448017008e1b141cc83870cfa19ec09288b30de61bbc3a9876b0ec21b8c07784bb0c76184c14888f504ce098c5738eb115b112ee03c86d10d9e17242df85f1097611bc3f7807d13590fbe18381d4826701340458401153d04163098267138d022e775804f0da21b3c36989e91332174454f4089831e013402386d10d9e1b4c4f4804f073617241cc80890f7603fc07e800d020a26642e8882f0116250c1db41058da21b3c36989e9009e0fe42008053011621a42e98b2c8113013404481050da21b3c044800d026600b402784c301d201341de80470da627a4362899900b6174428f81ed156a0fbc39780070ea61b5c3b08f6e826700b402784c3054e061402683bd0da21b3c36989e900f203c4374872b0e6204cc4cc85d10a3e0fba099c04d020b1b4436786d313d210042ac408b8da21b3c36989e90b8a16fc27e89cf072a0e3c0824089809a1b4436786d313d217142df8395071e02244cc8a8101160fdc27e89cf020b196c16b891481131b3c368839b072a171409881050fa9013636786d10b920e641cd804d01fe1eec36a86d3109a1ebc09980890bc904ce4268399070e1b3c36885c90736013407f87bb0b6e12b43ef828f138604cc02386d5000e081c038817b0c16203405a88c281131b5436786d10b920e641cd804d01fe1eec42687af0da624a42f385cf0112013c26182a713d21b142e285b7071e184c4808e890c7a06cc123875d129222d43af82fd0de21db479389cf0a363b6c33f49298d9e1b442e483990736013407f87bb0f5e1b543698395122307c42f3484d82661b3c36885c907320e6c02680ff0f76)) (q (ReplayFast.packedGroup 6 0x18e4333893b0d1e251248fc6cf0daa18a423883c892331b3c36a86290c563a2412984711056247c1c3839505e220ac31c8f510da61b4456089190cce1a444a2491f83620f2457048e191c20de248cc387072a0bc436985c50b6e20ac28686391232199c48f492795e62be41f18aee900f201c05987b091df1b4c367892711de18e2493c6670cda24ca492c6d30da22654347898a92432c6431a8b1692372a9431a8aa28fff174c424479f8ffe02d43cf48038cf219ca3d5c803016a1eaa429c6d510a6246c2eb85d312f9246e36a86d3137217544bf491586f217142db8395070e143417b88e191c21fea47ac1cf035d23ae2a4842c91c319b4413481d8daa1b4c40e88e10ba6237a42ac04f1382174c42a482d8fb620b2474c021000d224e44989b4915717242e283ad08192086369882090a71b54369885290e31b4c455883090b70e3c1c3832e904723ac4748b189043208443888230ba22062421c85b0ba2210a420c6d50da2237c2fa88e2820f041c12e826715f9041e0838ad88ff71b4c3fd884091e3087410048eb89021214588484d8872106a3fdc6d3109a27443fd48e988fa2c8a420c84d130e174c42048e7870e0e5446dc2f11056209c54f48d3870e0e54178882b0c71233e00584fc90bf1b4c367804f13c2174c42f47e18fc21a4c36886390fc21a4449e48c98daa1b4402789db0d222582461c6d50da2013c34789ba917f1a8434d48bb961a22de1f183c4916b081430546f18daa1b3c37848b38d661a72457c43b0751208636a86d3104106660e581989157174c4a7489d870e0e541788b19163a21a4570489b9382238430b89b8912724bc33489b2909b1b54426489188e2223e129862e905720ac544485786f21b5436987ef0d2220c44b485d712991fbe36a86d30da21fba426c85713a226121bcc6d30d9e013c1bc884d0baa265a40fc6d50da6207a438c5d30baa234a410c8ed1042175c468486f870e0e541788a61149e2994434c6b31345207e474881f0ba6239a433c73d0daa1b3c4ae861712bd20b636a86d30d9e231446688c9118e22dc33486151671209e36a86d3104e3ae449285d3124d20ae1758aa8904f1b54369882b105a174441348618da21b3c47288e310b31a3c20e485390a2214c2e8883e909b1b4c367837910cd20be35986228dd71b4c36786ea901b1b5436988e111be174446746eb8dd6203433486671175203636786d30dd618e433588ea900b0854305408f872a0e1c178808f0c711fee2e888588fdf278c43085d713211fae57382eb16691f86368863912361a3c49046938d2a1a4c02347df966211ec58b47d5885e106a3e8c6d10136256434789548f9b10e455647958c2a1e5405a87fa8f7721c430a886e8f6f28a410f8ae68ed31b3c45485c9082a16fc23586d51136229443786170ee51d7e34788948b0b10542df838f0736058c2c285c908d61b543688387065e1d7c3b487af0f461f844ab888f12b11da63af85c9082a16fc23586d103f61ebc34888da8ebf10543af84150b7e16dc2a585c908d61da23d7c4150ebd1e5e51c821f16611dce51c843f16611da6448869511391d7e3b98ab68ebb224c34888aa8e7b186c30c804e8e632ba40ed8a168df3026c36a86d11336185444d85f513391bce23086088de3233c4c0861712f901863fc87a880bf0184000805e824b060418281248ddf0acc07e46eb917e3a6c47446e98c3e174c33846e789ae0aec07f46d7898a3c72353c4cd0aca173231ec6cd0c7918fe0c5817c8b4f135407e44bb853618ea221c56d0d5d05960c48164875f0814794433785660932177c00f0f990b3e2d885b508d50a662928595098e17320a8c3a10972110a099c181066e0542097c5170241022e045879705361eda045c2a7053223c2040c017034d01360c2807d0abe054a023c0470116007c040806d1146011c045801f010201b40268a81000e00344f2408b8d9e1b442e483990736022c08087bb030a1b4c4f485c5072a04bc3ea83090a4204cc3b586ef059e26640188124859f1b3c368839b072a171409787d50b920e6404581010f7601347a586d30daa179c36786d10b920e641cd808b02021eec02683950b8a04bc3ea8f4b081e011c01386d313d21b1429083090b9e04cc3b587690d02020403682ef059e001a177c02707320e541c381f104ee0bcc0e142cf8da21b3c36989e9033e3a8c4ee41338d9e1b442e483990736022c08087bb009a3d2c2e7804f09860a9c0c2804701621b142e285bf0dc61d6c07789931ede00c401785f1133221a4237840f135a0b3c0138935033a12ea045c047010201b40458007009a3bca040c04d008e1b5436986d10d9e17242e28081003e009c35340818102022c74680468117013400980110265020602686d10d9e0e641c7808b01020034005824713ca22d45698a3b04362bfa040c5bf0b9201340408467008e01bc747808a8103011c045801f0da21b3c1cd85bf07320e3c4d68f3b049a22d43e886f1010200343f78f3d02c50b76595825f15c9022e36886cf0daa0e6c2e48399071e04043dd808b059e182412642cf8d9e1b444d688b500fe1f42045c5c907320e6c080804d008e1b4436a85c50b7e0e3c1c3846708de01bc0458027092e03847a3828b07ae104c7ac86f881171b3c36885c9100a013636a86d3009a0bbc16e86cf0da2) (ReplayFast.packedGroup 6 0x3b5e0148af29dab0f741d14ec9801e0fe41dc4ec186121ca275cc3f307ad3a961fb83d69d4700641da4e9f8392064a74dc26303fd3a5600783b89d1f003c1dd4e8588f60f221e0c47b07813a0e0138c5c93f711c44fd42ed84ba06c2172c2ed05ca1ca2579c3f707b12b662f485e506362b4e293868895830b2c0cb4ab182ae0072556c1cf03592aae1ee84e307712a9e0e481ac95070f9c1e34a778036085453b8a81838a069253bc42f0bee0edc1ee85dc94e70fb45cc4a698cf2198a524c47d083129060e181bf02da289618682f2944311c420c4a1d89a203fa50cc2d30351283613981d7037d2806009845f88be0eea042c0eb010927de26489f693f71ac431849f785723c824f9c21d136927ae0e8819293cf0b7c0e149e5838a06fa4eec285037d276e27683d693af070c4e8c25303fd273e1ee89cb88e20f5a4e3c2530c6618b24e1c439083126d60c981ff038a094c0df49b380ca3a924d6c343049926ae2ec86b10c6618a24d1c01b0775267600d81a8933710641ee842f076d26660328155029125a621f841892bb004c7a24927858e065a475c47d07911f2e0aa87c9802204723a6c63b12721d322c2c1f90b091e560c08f32829f06040a7477b80e625a230dc61b0f291dae1cd87c88eab184c4ae429f8a3a0a7a390c55b0e411d1e36587468ea70e6c493474f80e623aa092c51d024912ee36684ba825f060c09741518aae0542381c6cb0e05154e1cd85528e571b343e540d181a2011a346c6d30d191a0636586808cff1b2c33f41538302054a078c18501e103b60c280ec8c6f1b3431b412183060482091c183024518ee366863a8e031cac38047418ea61d02397c7530e5d1c2e3a9870a8e7f1dac39f47398ed61ce23a2c77b0e8916be3aa85ae8e9b1d3c2d7474b8e9a16ba3a4c74b0b5d05fe3a485ae82d305fc0b4416b82fe05aa077c18501dd18fe2cc863e8daf163c36b44438da2110a377c18d0ddd169e0c685a68b5700542d5499380360ee21d7c343075d261e0c289928267155409949858d9a3dba4c0c52b1e4d25fe2668f2292e7004c76b495f86263bc249ac0171dd1246639e8ed48203063408040fb831a03ea07cc18d01f103fe0c680fe82c306240b040fd831a03f20afc18902bd058e0c4816282fb061c0be4179830e05e2329c6d50ca5194636a86508c9f1b54327464d8daa1932098c18b026104b60c5812c8d171b4c34546898da61a22343c6d30d0d1a16369868482ef061c0bb417b830e05ea361c6cf0d851b0636786c08d7f1b3c35f46af8da21aba356c6d10d591aae36886aa9187019c4af46e7831a1b9a391c34f1e091c4603a842c86fb0e6c57941d383a60df4391876b0e211ca61be85af1e161ca2455c37d0e561ca23f0c4a3004e0f6a38fc06301e602a2149c1cb035d0a361468383052517b621c83a487371f8448c86d50da21b3c1cd85c90b6e0e6449a88ab095a17b452b8b19163a1acc023871f05ce03fc58d86a1162e182475b8461104627cc3d845ed872a0e1c17987e1126a25cc03a85b70b92246445584ad08520e647ac88c3071e0e1c475832d0422094422780a1042617b447f80068bdb1f8436a86d30b9217142f681c10042103a173c71f05cd25ce1ca838705e616dc2e48919115612b42e2850d12da25744498aa892db16dc2e484ad167229844118892915722ac49a493d91261cf43754935927a0e1c1ca82f1155220ac359863891871b5436985c90b8a11342f2871f081d1f8646187e114ae16dc2e48919095a2c6458a85c5163a24d43598eb1159225b44118075085210b42268537081a0de40e2869d03260c7c10a821092db2c5436986cf138219e458d47e18fc2230c570802504ee06fc0e2806d041e085448c89351d62064c564455980da15624b4c42d027e039a4aac395070e0bca48dc40d001e1042477c5370839224e47786d30d9e224a461c9190b9216dc1c78387127a230c03a891b12aa0cb4109821104ee12b4216842912d217242e2844d106e001c010841109ba0ee24b4c5c50b92103454f8969090a29124b4c95712c31acc56049578da61b3c02789c10ba2260248dc7e10b9217141cc839515ca2bb4359804f0c6a2b9c75881f306f23adc20648c3923224f43f085c90b6e129c4ab88ab12ba0f241ca838705e62a7c4778b27083a1064461842f1e76246a4afc23b04212576411847b14b1255e36986cf15ca2bb457186b308f6270433c8aea92ab01d448c85c90b6e23ac45584ac9293012406e48ab872a0e1c179889d84ee00940e148318baa20c2434c04f0daa1b444ae869113751f863f08071035624642e485b710d223ac2a484ad08561c5c45588e690d324640d5889d127a21a45978b2708f60f147608943885e1062434c1ab070e0e541788868927b246455247e19ea21f8403a821304a606ac41581b08fc316fc2db854b03563d441c3839505e220ac3f0493b80da039a49acb19163a2c54490892f8d66013a455c5c90b8a10444558e8e925301b410849199d122a2436786d50c5211c448c8ec51525246636786d50c56094c48c8b1d123f0bac0d84919923e172436786d50c5216dc315827f095201d448c8549040a0e6c1c3817d0295247e2e486cf0daa18a42db862b04fe12a448c85490daa1b3c31582531d12247c4948b2f1d9206b2494c387072a0bc436986d105d6)))) (q (q (q (ReplayFast.packedGroup 6 0x17242db8737094e17c436a85c504ae0fc400f8717004a104450b8821122a2ba47e4885306f20f9c12d884508e61aec25d89390ef90fc6000890d16561dac2e485b70e6e129c1cd8a61104609840108107101a3be440e426194c22cac58c85c90b8a0e642088a1701fe0edc1f384610f5203ac51c4257921a022c595876b0b9216dc39b84a70b8a0e641ca825714c2208c003800f003610440fb885284af24343b585c90b6e1cdc25385c504ae3a7400a846108220eda12bc5c9121a16dc39b84a701c20e6475e81008117022c39e847b026b23b41be40d183b63f32045c1350ed617242e2890d0b6e1cdc25380d10de21044007839b0da61b3c12b8af901163f340838a51003e098442a408b8de21b3c2db83871df2014c02a8261011602c40be880681171b54367808b005a0fc2130c9190daa0e3c1c386170d1e21a413089b684af04d42e4890d0b6e1cdc25389190b8a034437884110da61b3c12b8fcd05ba216442a425784c6095c2e4890d0b6e1cdc2538919005a014c02a885907e31b4c367804f13821ec43e784c301de0c2429086e31306048a09ac76b0b92171448685b70e6e129c06886f10822003c1cd8135103a3be436888e30d9e23941c783870d221a3c46288dd04c30cbc0a08006826b0e6c09a40d18e6e172448685b7094e0e6c1ee8fd108f60344406813591da2be2068cfd108f61dac1cf85c9121a16dc39b84a707363f4c57c82dd04c6297401281bf1faa0e6c57c825704c227bc48c85f10da61b3c36285c5072a12fc30b872b13821d843b187590eb6147c3978f4d1e120fc43a3802d1216034409a813111521f3c19e830911553f561c78387065621a27e9c5c9121a16dc39b84a712323f4423d83dd12af21644ab4fd187ba172448685b70e6e129c58a8fd112ae1acc58e4fd186fa1cf4476c6d50da23f4a43ac73d0daa1b4c36788ed0c2a23ca3b5c5c50b92103448685b70e6e129c43a86f10ea6040c36a86d11fa23a743b58fd3900a07fa3b5c5c50b92103448685b70e6e129c43a86f10ea616fc131876b14a60f8c52e4fd18b921cdc36a86d11f9f16fc468c4670c111dae2e285c9081a24342db8737094e21d458a88d10de21d4c081839b04c61dac52b81db1d3a041243ac737121a2c2c5918b1916560f8c43a8ad1074a1b54368842f087618441228a3890eb243443a86d50da220140c941058daa1b442e485bf07320e3c0824875839607440e28ae91f9a285a3ddcfcb0f7621d27e5c73d0daa1b3c452861711511eb6034845508511cde42587370b8a172475b840d121a1b54368860b0c12085421784550f5a3f2c37881031f9a1dac7654fcd804206fa468c8210e7a214a3d6c38f07360e6412382150b8a172420687ad02061bc41d28b0a8de31b5436786f10e7a234430a88d48f5b1eb47e5cb0b16321bfc59547ad83b607141cd87ad15f22b9416e81ac8f5b076c0e287ad0e7a3b2e1cd81ff15de1d4c1d2484b9d6e0e6c36a86d30da217242e28399071e179430586090bce103c22a81ed048d206e10d81928e6f3adc39b85b70b922434256806f07361b543688399071e182c3048455048e067438b80068f5b1eb41be855303fd1eb61e2876b07c606b456f4717804a1c5a39bc7370b6e172448684ad00de11c41cd85c5081a212c0df87ad1f963f3457c82dd1036206476581029f9b17142e4840d0daa20841bc876b0c2e21127e5cb0b163222dc59547ad873616dc2e4890d095a212c79d87ad00de3b2e22a86d50da20e641c78ecb0c151eb6486839b037e17142e4840d1f920e641ca838f070e1eb4544484b8b8a172420685b7121a12b42388025003e040c4258fcb078a2b827e5cfc9072a0e6c1cc838f070e1eb654f8821039e1eb27e4ca171656073c574484b8b8a172420686d50d9e206442588451427185c5524a059f92284c0e58a049f9307240e88ae49f8f1b54368861107320e1c7a38429040e0a3a313c6270d85057e0af81630696046a7e2c01b076d3f0e1a7824c9f8300a40e14fbf8a56148c1e94fb38c6a17fa52ac48104c63eca529ca5314aa17322edc6790bb53ef61ee85e89f770ab40804fb98cee19ca7dbc5b308213ed61ee83d8953f2a7c54d839c9f673da40ff4fb18b6214327d7c25d1f353eb61dd84e30cc93eae07f80a8950308545404fa982f2039a7d3c34905520e727d2c1db03493e8e33c85de9f4319e43304f9b9d263e6a7cfc4cf1e413e761fc81f49f3706947ccc21503fd3e5e18582f29f2b10fc21c8c269f270ad43284f91858e069a7c6cc7907ca2d427c3c21504013e161f28b9a9f0713241eb4f8183ba06fa7bfc3ed0bd93dc618981f49edf13443774f6d80263a327b5c1ed080217a27b4c4190bee18827b2c4ff0ce93d862718e8a9d2b102c74a49cb93961072057c0af000602aa7aac48f1d713d4e1b5828e9ea306cc4eb4f4b86221a22798cf31014d3cde24783fb07ad0be623e899a85eb0be41c082f49337266c1e24f3384a606c2798c34f04913c9e27183a89e3b10e478e4f2387ee0eda78ec9c308e2276a4e7c3a5139e106278bc31b0d113c460f786889e1714942864f07802a0eda782c1e1037d3bde23d84189deb133c3284ef389921942139c39104e6077c17981bc9de30e0c1c882f287d70fac7834eed83be06fa774c145031205642e64ee18d1217ba76dc6890bcd) (ReplayFast.packedGroup 6 0x245c0d98ad690df022c12988ec90d3022c12986d50da207fc10182150d261f54308484b8daa1b3c1cc838705160a2424e8628901b3adc406884b0116094c36a86d10c12182c21782151d9520d633c866e901b203436a86d10c16182422a808b105a20941298399071e0e1c41a824710aa11c424b8291042a25540e081c5032620bc56a485587b6137c388480d8daa1b443058215101a20b441a8ac115a120d6045882d104a0e641c38eb1051e01bc24b83db09be10b2416c6d50d9e1254314480d811620b44068495166e11c4129882f1675203675b8b0d10962c6c59683e3101a3cea416c08b1e8e20d40028825085210bc41648359e8e3adc586808b07320e1c41a828f1f8e0e6c21789da906b3adc586806f085210bc4ed882d9d6e2c344258b1b0dfe2cb2415c2f3038120961cc8387004e00a4148481d94721acc51f480d9d6e2c34403c42f07491f3e2a48abe8f77099c0d647b180460f623bec02311451dee11d8067041d1dae101873d08391d8e36a86d10b9217142df8467020a1df4308475b930a27544c3409580d6050c04a80dc8dc721d436a86d30d9e226a351c6a30e51186e36a86d10832107421786931f0e1842089c6790d6619c2047c6930401022e047808b0c36027436886d50c1211340898029037e182c48685c90b6e0e641ca823503ee0fe400783d706b612aa047c6e3011e1b4436a86090c361134217875b0e7a106457b826314b201ac559475b8da21b54304861b0c16044c0458029071e11841cc82470e6f006c003461b8116044c01486d50da2182c30485c90b7e1d8c0458113005206fc0e2808f0c361b8c36a86d10c16085430485c90b8a16fc2db84550f9e294c1318aef046a064c5634113811e186c37186d50da2182c304808b121a17242e285bf0b6e0e3c1c3873702262b7c11d826708ce294c03a8497004e084c3bd832c8e6f1b4436a860901160274226875b0dc6023c39e842f0da60e541c382f111a6185c3b5873715c62c7c175867912811cde37186d10daa1cdc304476b88322c9a3adc6d10daa182430d8b0d089a2c943718737811e1cf44a1472d87320e544c9872d0771023e04588070da61b3c39b88f3009e186c0458399072a023c587809d0ed62cba047c6d30d9e1cdc479804f0c36022c1cc83950eb60274047876b8ba617444128f9d11a91d6e56f8395070e282239bc6e30d662aa230dc6e30daa1b443058609011624342e485b7072a0e1c39b8027005220d40be82f3105621bc31c861b0eb61dac45c84ab083e0f44270476b80521daa3adc387072a0bcc41584dd0eb61dae1338a888eb718e436888c10d1e22f23acc75b11891cde3d88eb10e6e1b4436a86090ed60e7c305808b121a1eec0ce87588eb71b54367875b11991d663ac85c90b8a20340ed8f59082520361c3839505e21d541c7838706561d3c41647bb871e0e1c3d88eb106561cdc36886d50c121dac1cf890d0b9217141ca8f4f037e0bc44738413001a001c039842110591ec636886d50c121dac22a839f0c16022c1cc838f070e091c03a821312aa3f043dd8f4f065a15243a7800711ce17242e285bf0796104c46784e08e6f1b4436a86090ed61154371860b01161cdc3e787b1046a25543dd47b18f62201e4aa8fc08f9f01bc24b80e112b60f5a39bc1bf1e9e1dac36886d50c121154371860b011624341ca838705e21f3c758882b0e6d1f3e36986cf07320e541c78387048e0b5403a8213065a1d3c24b886f04ce2b0c5728aed15d60b2c33c86b312251eee7e086d50da60e641ca81f31e3210042f247b187320e541c783871da61bcc56b47a98d662c023bec19d001a3d3c209476b873e1b54368860b0c1217242df876388ce02847bc475b8c2a231a3acc3d70eab108400347478d662cba39bc6390daa041c759849710dd1cc601481f08dc7243455244bb80d605e2045c90d01162a92130c8231d89022e04586d50e6e172448685b7094e0e6c3688399071e098425d86e31eb2091c30883f1085e3bdc1be8ac9043628ca371c08b0daa1b4c2f282610bce07141ee8731078a243404586d50da6179c0e282610e6e1cc42e485b7094e1b8a398c73d08f606b4570472f890211ec52b46f384c6097c52746e38aa6218225dc6d30daa022c2f385e50e6e172448685b7094e0e6c37186f303da3a743978ed3097604d2397c08b0daa1b4c2f285e70dc61bcc2e4890d0b6e1cdc2538e9d07360e641ca838f070e2b5c527826311d91bce36a86d10b9217141cc8395081e07c423082450c211b8e36a808b0da21bcc1734261871e0e6c39b808b04c20e647ad824716221b4c36a85e507ba172448685b7094e12ec57182e70dc61d541e246e3804a3b3225dc6d30daa179c1cc839503563b140f88e9d0ea90fc636a86cf0f7509861cd8af70da61b542f381c51eb22b8c12bc25f0359022e39b85c9121a16dc253839b0daa1b441cc838f01162bdc59182570c160854123826101a22b8c12f81fe84c32c4458f85c90b8a283c20883e70de1095e3b586d50da21bca045c90d01162cac1cd876b0b9216dc39b84a704ae000c00283f114c2208c13084bb13661b8c7e6810710391b8e486802d07361b8a395c21b13691b8e57e86d50da20e641c7860b048e3ebc39844bb8daa1b44379807687e3095c486808b00d62af212bc90d01162cac58c839b15fa)) (q (ReplayFast.packedGroup 6 0x197c5988767054218ec3b086db162e209458483ed07d228543a880230a76272a412c0891f8a0edc00a8f5c8db70f7404483e307ce2c2475f8a148cbf02242e485b70c26197c3ef84a712ad197e309838f070e197c42c841d0a6e0cac36d4141811210643998471166205043ef48058c6a17d4350876395fe1d9c59b46e38dc618d42f98aa50e5b28847a346e3873602242e485b703e62cc40a084ab004e0f6427f8b350cdf1acc337414182821b8a32fc471028221d20f9c089121a3a2412981ad15cd054604585d10baa0f742e780890da61b442e485bf0ec607cc0a886350bee26a4232872d09c6197c59b873315fe24347448253035a2baa399c6d50d9e106420d84710d263b44317415181122cd42e783dd0ba2022c3b1880500f207cc15086d30da21b3c4f484bf011217242df86b30c761d840a889a908ca1cb4271882482a31ccc0448151104b197c599480581121b4c36885c90b7e11ac51b89a90876203458441f38da61b4436789e90b9e02241cc838f1162201441289a9166a1acc59881f304a228dc7e2843b1611209636886d311621b3c4f480890b9216fc217846b03e62cc430a841883e702240f9876715f520162e786350c0210bc21c843f100a203609a83b6900b1b4436988b1161628c40f98aef0ecf023c1d141f387320e541198e8903e50e8e36a86cf03fe224420e410583360922045c5d101121b4c36885c90b7e022c5828465020a26a41d083a281170224590808b0ba20f742e787630e5a138c1d1c65f164904d61cc83950ecd04160448b2101171a8459240898daa1b442e485bf0116203404483dd020a04d458f83a30c12182c11d820508ce20e41bc876310ae1a4441843a38daa1b441d1860a8c370c8c10143a3842a203409a8af713a2022a09ac1350c360e8a3bac1cb03591d8e1ee86d30da21fbc2ea85d110c90e8e04483dd01163d1c0a0c82507ad04d60458253026a05041cd87631e8e041404483dd101a0e8c3b883bf08f60f8c1f38b0b142e22ac2308399073602241ee86d50da217142db838f0c16091c0ed850d0ff51d8e40686118b9216dc2538777095105061cd808b07320e1c3b1828a820b02241ee8eea8113022c36a86d30da20e641c783870282022404e85e50736182c3048461075a091c7ac828b05121dd47a3408981161b5436886110112081c3054089820a203458f80890ec73d1c30dcf3b08e2250a044c1050c22022c1cc838701120a3a308c80d020a2c7c3088805074518460a0808b0c223d1c41283d710be001a308c1051e7610bc238880d08322c7a0a0c10501160e641c388710ec62be44548f3f0c3611c47a383d7051e0504746880d0116094c36a86d10b9216fc2338f990c2122a608287630c36201640684711e8e1dc230dc10510e21d8c57c880d0c362c7a3b1c87101160e641c3876305ce0a2c7a38f3b08e210bc1d28ec516051d8e79d842f0da61b542f3808b10e21d8c0d98f3f0da20e94577880513ad21c640686d50da217242df8f5b0c1221be11d846690733ac41cd880d011617242db8399072a07cc0fb8e8904ee06d41fc883890bb17242e2891a907312ac1eb4833838a3e42082c86f02091e4641987908ec7022c36a86cf07320e1c1458289094618a20a0c80d1e821d8a082c105101a022c36a86d10b9216fc0a0839b1072230c7ad820710ba234442fc3ad1e75217678980071e8e20923c8c7910d26217a41cc08b0daa1b4445a48338daa1b4c36888330d261a3c4b5896f0ba620e2419c6d1119221c42e9885d0d2220ca438c6d30da2277c348896282830414580814115fd1b6e36986cf13c21a4c4b841418daa1b3c0a086b315fa18a4238880d15ee0e8e36a86d10db610620a0c67901161b543678399070e19c42ef82df038a0504314847107460a242518869878a0df21d1c6cf0daa18a4406808b0b9216dc14281c1079a12a20a0c399070e0a3c1458025038104164548869101a022c36a86d30da21b3c0828141160a2c9c57b8679132a265c348894f040a201c3084141820a22a443485cf0da61b3c0a08aef161e3ac433c89970d662c2c2ef8e891d322b7a0a0c105115221a4438880d01161b4c36785bf0b6e0e641ca838f070e0e8c79f8b01028219e44cb892514da202c2a543a390d2022c36a86d30da21b3c1ca838f1d6222f433c8995132e1a444a782050c220b5421788fd0cba0e8a45ec6d50da20e94217843b0c2208ec51f410590e2022c0fc8f3f07ae11c430d81048283203436a86d10b923f3a082c87101163cfc4548869101a1b4c36886cf0b7e16dc5938679132a265c348892514ea253c2a5814110163aec08248a990e2022c36a86d111523cfc1ec860b115611841cc838f048e136c4c948ab8daa1b441cc838f0c223f141db8015048d22a604586d50da222ac04586d50da2182c10288a909ba137c45cc3b900020f62434c80d164a21a457f88b90faa3cea45cc08b0daa1b44455c8b511351ea63d48afc91371a4c36886cf113522a636886cf1296263c348898c9137254c347895090e30e6c04586d30da21b3c1c78387113622a45808679132a265c348832b10e122a644d880d0116094c36a86d30da21b3c4348b270cf226544cb8691100a07f244dc80d113621a4592489b87362bfa438c2530daa1b4c3678399072a0e3c1c3894f12a6253433488710362) (ReplayFast.packedGroup 6 0x27443183cf08ca18bc05488910f2e1edc12f88d88ed300040d281f90e2e0e641c38289152e022404789010ed207b452e8b29162a0b744398a488ed300ac38bc0b30002001436a86d3004a009c00f808f0f0e069438b87690bca0f741e38a928f0f1b543698399072a24443da4769872a0e1c01284ff05ee009c0008005152e17242db81a50e2e1da43c3880f094e2a9412f893d15d9203e3b4890c8fe3022459a821f147d1e1e36a86cf0dd62c7476284710c5e3a9a3b4c025070e07e41cc8772816707e41cc8387016600943b48773851603647a347698166009c36a86cf0c5617242db84a707e22a92059c001016606940fc8005152e022436a86cf0b9216fc1cc83950ed200a479f802301fe07d404e886308ca18bc1f880a914c2041c3b9886c816707e436a86d301661e1c3b48a4b00523cfc01187311586280c2f3825d159a073c40747878daa1b4c1cc8395004a009c00f808f03e2179c56640b38daa1b4c3688399072a02cc0128027003e023c0f885e7140a205c40a8871165902ce0fc86d50da617242db8399070e1da40148f3f00461cc40be80ff0bce28143f88787101e02cc522476983f217242db84a91e8e17242db84a9011e00040028a9701120e641c38875051e29845958823138a1da4456c943015122ae2e485c500a6256c766840e91530e641ca80091e8207dc1bc48998bee1d72448c399072a0e3c1c38891087e28b421c889181122c2421d8a36911f019c05448758b9216dc1cc838709560a3c1f8471f80121c7a438c6590329219e21d841890bf01b4107485d9d9a28d2428cf090e9520f6565847b159120ee01481c0900b01940aa80ac8e630e641ca80230e611fbe2ea81928f6b022441d8b288ec72cd410e8ad48ebf01d4108842b063e1d6629b869a8e7b02243688399071e0e1c215807300d201d4197824d0eba1a4c3af472d965e18d42fe46f9809e17cc02346c5809e011c31a89468d4b007c79e467d80e6152421545d980ea084221ec07504250f064338758874701a42278428854b17dc2fa8958852f11bc2154105811217242df8399071e093423587691082041451c82631455041621f821f0df22bf2047c6d50d9e04143148297011e17642e785c90b6e11c4254894300c600542e485c5054a0eda1b0c28501a10a5e082808f0f6a17641cd8f4708e2106421f8a2b01121d9c53b8824820b04143da85d9011602242e485bf0b6e129c1b0846b052e1fbc21f8a32852f0e6c1cc838f011209342e786d50b9217141e0847b0df20e8c14b841087830e641c78089049a1b4451c877315fa087c35088a086c317242db84a7020a023c2ec87b50116173c36a86d30da217141b0841107820e8c21e86a1132910f633c8b388783022436a86d112421a844c843618736022436a8399070e1d8c1b0837d12422c6439e8a57051e12044024361805a0a5c39683c4852f10f421980890daa1b4c36886c507320e3c31a847b009e26e44dd867d0cf617e432c86a5114a2414124819b10a23c6c1e0829706c220f42c189ed0e511fbe04486d50da2248435089a48ec71d8c58c841909021cf452b4763805a3bdc20c872d88fa1fba082c5d9020a173c2e485c50e5a104442e85d907362bfc58d808f0f6a1b5436885b7085e10fc51d8763094e2cdc31a847b137617e441e8f1a8ec70e6c58d861305f2298c03180f3015208543b1472d811e17643da8105085e10fc1db8015147504160828b1a874718d423d897c820b1b54367841908e211ec3148b36811f17643da808b0b9e022436a85c90b8a16fc232840d011e2c3421c89750c6a1cb459b408f8b9216fc04484650b8a173c206839b020a10e442f8aef011e0e8a42fc6d50da2217a082c0890daa1b4c3688399071e25d44bc897710b219642e98899020a23ea3dac5c50b92173c3da840d01122ccc1cd808b01122bec369838f070e2cd419586790646253a3dac0890bb22c5c04585cf10ea21c427f82f914be29e404485c90b8a16fc2db84f70f6a0eec400841108d6007c7a248758112006453c487181120f1c58b48658872216242fc5f70bf2264242cc6d50da225d42fa8978907b02241cc838f04a63f2c124824d01a23a743794105820a20f22ecc08b10b211c4593808916421b543678629164618d42ec86791649216604583c51621215e01483d890a708cc00981a49073173c32f88529063041c53048259eba2094562821f144d209610e822714551b6e01086da902700641db480584c6237a3f7ca61142e1cf600f8ecc8db700340ed805c8db300347d2465f87320e5432f43a3887207fc20e83a30e7a2c2a32fc3d700463dea045c08b009e054436d868f0d42197c36c47cd804e0f5a3dac0890b9216fc1dc83b3002a11aa36cc41b1649197e0a886db0d42022c027868f07ba022436a86d3085e17e432f89d9115a1b6441b83b68db31b5436984dd0db22722371c6b3166d197e0a885cf07ba022c21786db0bf2175c371865e8ed71f3455946e381121b541db8837101a204a32fc1510db61a8432f46db8da21b4c36a808b13c60f743f781510b9e17ec217880d1ec619e432fcb2508722c322aec07f0f690fa659882a18d662cd20a8c08915450506347869101121b54367885908e21dac101888f1661022e04583dd0baa17440a886e30112201457d89f1097e1b140a0842f0aba))) (q (q (ReplayFast.packedGroup 6 0x7b420780b30112106476687ae81df0e6c1c783990112092406981ab011e2a5c36a86d30b9216fc1ca80b106f20fc42f385e5052a07c4016840b08ca1c7c448882510da1e3c04d889f0536185c261863d13aa03ba1f8c37907360e3c1cc80890492023c36a86cf07e211c4317877087e3034c047808916520e6c57c81ab152e1b5436783f105bb18ac16e43f190e610621bcc0d30356023c1cd8a9707320e1c145837907e22be43da876687e3022436a86d30bce3b140e28b1706fa0b9c564437981a606ac1cc839b070e0a2c36a86cf05ef11c431442958daa1b4c1cc83950bce179402981f084c3034c1cd8a970b9216dc2548f47052a0bdc1bc837d04c229421bcc39b03560e641c3828901121b5436886f31d8a238c3758b1685ef2a5c397882314c10a561cd85c90b6e12a40478a970ee20fc2083c06b01661b5436985c90b8a179c2f281ed0e6e103a069c5c90b6e041c25484a70eee1b5436982950bca179c2e485b7020e12a41cd80b3152e02242e28399072a0e3c1c38ad705ee07b4455840f1d9a006c003824d01a601ac2c24295820e023c3088ae4836f022459480b3152e10e421f885d160d041e047810715ca0de40db829487e32cac0448b2915f20e641c38a5d051e098c3b442958112023c5948a9713862c1a0dbc379036e02240478b2907362a5c36a86d107320e3c14a8249114e22942f9841886f3023c58a8a970daa1b3c3b8847d0c5e0a1452e4295873602cc0448399071e0e1c00d82951f4a03441268ecd06f10a5600d808f162a02cc54b80890b9217142df8411076e10bc2358ecd149229720dbc089011e2ca41cd8af901660e641c382150f6a087c51a80131f4a0a5476681b706f33d1c14742958b9217142088089011e2ca454b85bf08ca2c1c0818864820f0a54570808915ce0e1c1cc839b152e0de41448a4f120211f4083876886f30a5454b808915ce0de421f8a290da61b542f382f703da17242f285c5081e02cc7664379852a2b8454b841908f61c5a17bc08915ce1b5436985e507ba179c1cc839503e2102c2f68ade852b3d1c1cd838f073202247ac82490daa1b4c2f283dd0bce02cc54b82f7052a1f7c1bc883d043a3d441f84379852a022454b87df0daa1b4c2f283dd1eb20bdc2f381c506f10a5636a86d30bca0f747ac82f70112179c0e2829516620de656882e7843a064a14aca970daa1b4c2f283dd05ee022414a83c5162d0a56173839f0832107421f84330d26080c10082951232087438d42f7952e0e6c1be8afd020b11ec1e240b3952e022436a86d307320e541c78387000a0004059847905ee0e6c047837d15f62b5c57c80250bce3d6443189c514a206d4124847d120222b408242f788f200a40138a4f0b920e6401180ff0b6e0e1c0be86d50da60e5417b8aed0c720f441e785e50cbe2b94045883906f2209c33487aa8c7311e40148aed072a0e1c17b8027149e2a5c36a86d30c72179c37883cd1126120438bcf4715d118e623c802915da0e541c382f7004e293c0118a970daa1b3c1cc81f510c6224c47f84810c5e2ba223cca9701121b5436986cf0b9216fc23c85e70bca18e4013809d079a0f3c47f84650c5e1c5c5328b3516723d8c133848111ad1c5e1ca838703560bdc36a86cf0c5e24f4552463981660e6c5474479816611e41cd808f15f111e60d58a970b9216dc1cc8395070e008c013817d01fe07d438b83dd079a0f3c23c8a450c721cc40e789fe8e631fd442780b50f1518e61ca838703560bdc31c89ff1552073c33585de8c731b543698639126220a42e989328c7318e436984810f3e199c7a38b388e2f0e641ca81ab0046154e0fa838711b511e61cc8395071e0e1c54f40b38daa1b3c1cc8395070e07e423c85531e7e008c01380b30de618bc43183d11df607d417b86f104ba29744708a648de32b944708aec81673e64059455388f207e41cc83870de21dcc23c86d50d9e18ac3988a97011e1c5c36a86d30b9216dc253876905ba3b0c2a947698daa1b4437588e28e63023c54b86d50da61b3c238862f0ee2179c0e2873115c2154c0d6473188f62a9238bc0890daa1b3c5948b171d8a11c431787de8de311e4059821503f20e641c3828912021bcc0ff46eb883217cc46f447983f20e3c1cc80890166092454b85c90b8a00a401080251eb2023c58a841114ba2ca423e8419085e10e47e28b06836f023c58a8a9714ba11f42e485c5082216dc254890116561bc44a18fc5020502ce00080890b9216dc059871708f200a404784a9036e06947ac81b514ba2ca448088231656098c42041b788f200a4047871701661b5436985c50b6e1ed42f381b7036a143448085c90b6e12a43b1893d12d911e638b80b303f21b5436986cf07320e541c3828908f213fc39887690bce1ed404782f70ec61bac47086f3079a18ba3b1c0890ec51da636a86d307320e544bd81f08e6311e427f81f90e2e0e641c382890166000400280890daa1b3c2e485bf072a06943b4802301fe07d417b809d10c6119431780a90de61bac3f844798f6e1c5c05986d50da61cc4047878708f21ed2398c1f907320e1c14486d50d9e008c3988787101e1bcc31783d11df61fea407c821079e207a379c1f90de620c23dbc1f90e2e0e641c38289016600040028a9701121b5436986cf0b9216fc1ca81a50ed2008c07f81f50bca) (ReplayFast.packedGroup 6 0x2caa083c6350e8d02ce1c78387011e0cac02786d50da20e644b580b31eb20a2c50988ca81670e3c1c3808f0656013c3d480890da20e641248895043a1d8c3598ad0809f02cc023808f01121b4c3678395071e0e1c195804f15f62ccc79683231eb225c416a865911f1013e1c78387011e0cac36a86d30bca179c023804f00fe022436785c90b8a0e640f985f50d423d7c44b87cf049209340498135085a07b42278f13081d02ce04480b316521b1459540b3871e0e1c047832b01121b4c36780b315f62ccc59a83230cf225c2059c047009e18d43508b36811f0e6c03f808f092e009c42a408f811e0e6c059807f00ea1b543698399072a0e3c1c38291041e084c196874f0cfa04d40038f13004617942a9408f80fe01d41cd8029000e01fc03a808f04260e1c1c7832d041e04d433e408f873600a40838395070e0bcc0e0839b00fe01d4003808f01661b5436985c50b7e0e641ca8855042e13f410c8009002607dc53f85e5079613842a4841f12c207ca10cc39b011e01fc04485c90b7e0e641c7838708de19f419685d9033a094210bc07f00ea02242e485bf07320e3c1c380170022094423782110cfa0cb2083c253020d04d604488370b9216fc050846e820f02241cd80b3166200a403f8855166a11c441740b3905a01fa04ec4710789026e22782ee811f027409a408b82a6261c37286fc80ff023c04485c90b7e01fc04e84650116041c05982a1013502ce54b808f00fe02744488089020e02cc55b880b14f1041e04585c90b7e0224047807f013a11940f986b3020d07ce37c809a820f023c03f809d0daa1b4c2f283dd1ec60e94587408b8da61b5403f85e7073217940478401072a041c0f8808b038a027410b8b0b158e3a241738aee820f022c047807f013a1b5436985e507ba2a5c7ac81f30432041c03f8a970daa1b4c2f283dd0bd9041e36986d500fe179c0e285e5011e027436886cf161a2b7c3508047035a094c0d7862f0cda19a4083421980fe023c04e8b0f042f2a5c03f86d50da617941ee85ed011507ce2f68b0a828324e43b640d38d1e24aa045ca9700fe023c04e80890daa1b4c2f28b3101162bec59a8b0913e20f742f381c50b9e1b443b38733074e10c40698f59159e085c10c81951666197432d82cd008e278c35b8edc81a702240e28ae70fd606ba045c07f0daa1b4c2f381c503e501fe044807f02822bec0458b311d12243457382530fd606c2045c08f0112050459a807f15f6034c0458a970da61b3c2e485bf07321acc14a846b146e026c59988910cf2044c3f682df020228543dc80eb0bbe297c0e7889d15cd0a560598067000e004c454414182822cec0a0807f01a60a9414a8aff1d122434129891f15d50a9631a892e852b050459b41b7803606920a0c07f01a6022404586d30da20e641c786a102822c0433c89950bbe3e840e282c7036e068c0d38f41049906de04486d30da20e641c78249158a064445841418d42011c04780d301162a5c05986d50da217241cc8141036e18d435989910e5a08542fd842f087e3d8c3f6881d1d9a03fc0338f41015106de069808b167219e42ef8fa1038a0b1c1658a7f01022b420a0c08b011e2a5c36a86cf072a0e1c744890d04a618a423882f102822bb420c81ad085e3d8c0e787ed1435050602386d30da219e44a289950cda041e1e589d280ff034c08381f90a6e1a4c045808f01660e641ca814104060804129821500fe00540db879111360fe40fb81f50352070c163826185be0b1203fc107011217242df846b011e1fb41308399020207e41c7824d104a006c0d483bb00fe1e04088816480ff07e41c780890b9216fc2358693070e1a3c19580890daa1b443d3896b00fe0a9451b426183f20e3c3498537070e0cac3e84141820e2a5c0fc80890daa1b442e485bf07320e3c23281411122093404d868f1142269420c86150e661e5a0a0c5c90b7e022423281f9020e14dc34980b30282004c0db87d11e8a1dac55b41418b9216fc044846503f2034c083869301161b441cc8395071e09241008141038a07dc2ee8009036e226c15280531e8506de05981b6828307e406981070a6e022c05986d50da20e3c1c38791065e01940038f411152249434787ff1321041e54b808f0166041c20e847109be0f6a083ca970836034c05981f9152e041c448808b028206dc4648f4504c218d421c85f70ece2c2a130c089156d050636a86d307320e547a080090026262c4c481f70ba6210a083c1f9071e0e1c19583990b92023c0a0842f0fda098408081f9071e022412680d30da216fc3c888c9026a0eec27b81650f0222640834261828207e405986d10d9e00540db88c91e8a1f6c4b389650be6041a0dbc38f070e0d720a0c41b152d041e54b832302821a6a077c4710839034e069847101122ca436a86cf165a1a8402387470c522caa069c08916522a5c0598419156a10e421f8b07136628d2047c6d50d9e0e6c04780d3035603bc57c810704a60b72083c08f01de0e6c06981ab152e17242db8399070e041c253828b0ee22182083ca97011e0e6c0778af904c206dc39940ef81a606ac1cd86d50d9e0e641c380ef05160bdc14a40ef8b6e098407781070736216c2e483790c26129c3ed83c086f3098407781070daa1b3c14a84710c5e2af214aca9704c203bc08386d50da617942e485c50bce)) (q (ReplayFast.packedGroup 6 0xfb41f18a0a8f2f132c3cb482986260c2c0e0482786920d34307482587da0e9a072c013048a06a2071c0e3000a0392377c40100460f5a127c5e70bd214c418b868880af015c02e84d50ddd092e125838b049d208e15384c30c7920862cf817c903f14ac29183d8903b090c11f8102847b08f41208102902f01bc24b8428902b0f2c3b48fc50ad6264a407c6eb1f06194a32ac6551f063c82406c2af07e21bac37c47ff804a27723fdc6eb0ca6135c02d47f5893a10a23f8c0f9141a075c159800103491fae010800d03b61b640688a0d034e0a0c36d80468fbf132c3edc58f09591f460098455048a02a23e7c1db001a00847c081a70db21ee60e0836b0616011a36dc021001a1b6c18a81a68db7015c2d386da8f6f104c1ec47ab8002069a0cfc001033e06fa3aac22b0f55081e103826b040a1d523dac211042608c411587af84ea040a103c1dd000600140d282071f011b160ee831706221b140d347ab846207741028f81037a00041b181a70616040a3aac1dd041e084436781a304ea0c2c3aa479f84661e7a3d4c4c907e2083c11582351e411e9e11a860c8f3f083c10882db0e651e5e15680cf01f91e46119823508dd1e3e2d8846e8f171644360478786e60da421e478186d60d8c21e462786e6189a39ec01b00ea1cb40d481a504220d0439e4745868e084229ec17f0e8a14f21aec59b06b91dde2cd877386d21b023b8c0750ece11b23b6c6290c620abc790476b8b1a041c292852313251da60fe85951326148c083476780360eec2158fc50a56163c2b184c7020d1d8e1eb83db0c73163431c475d88760e923acc2350c1d1cce009823310a61c5c39981a88eab0d04081475380e208423a3c253041d1cde00280010422083c0d281a90e5a0d0439b473386821cca39ec5d9041e1cde1b287338556040a398c57302c91cbe2b781648e5b06a418981a483d300340f481a48e3f00340f481a68e370fb41d247178466004c429831303511be601483d68de703ac01c46f180de10a430584470ca51bae26986528dc700340ed86d08dab009414281c28da715ac08346d1834a0d240d346cf83ba0694362c00103811ade01483da87d308c41c5837f041a0844001806d03520694148834d03ba0fa2236c075085111a623685bd08d11a9e1f283a48c4f166c31345f780da09dc01285f70ab11a4e1098343041d19b60df8005041d197e13c820e8c9b078c7e646398a4a085a2fac029037e17d410940ab8476230c055888f068a04ec00881608c2f112c1fa81068c2301d4014843d0bef06fc2fac20f06c60c342e245f386da16640be45cd80ce09422e4c2790b9a17242e9c36702f9172613c85cd0736084c1b685c88b9b16742cf86308b9301c40bd45c585620d0c08145bf83ba17aa2a9c0250aa516de0c6818b004200340ed80568b0b06340c3855384ee0372253c32b028511e600d834d0c06110c1dd44338c1618341a684318ae21aba1f8c4c90c4a0abc32943e98c1e0f06305839d899e194a1cdc279042600140e143998b3205da1cac595020d0e3e315863113ee06fa09fc3670b2604fc0bc4387869e05821bec59706b90de607280e10b320db425d435d86de1b02199c44d08510cc615d810085ef073c2ef42f180220452173c2790ef50b762308f0685b7019c107836504210b6632082cd06e618a2166c6410c590a9605680a7056603fa0aec5bb02ba0a8627a8299823a045c18a8ee4852b118c117c6410c19011e0238fa68433011c7744217808e1a9a0fec047053107ce0238f1482a3011c78f4135808e3caa083c0470b99040e023839c811f0cc41bf833281130b6c1c482d880ff194c32682af009f08bc1074047811e040c580807f009e20b4081837d1e8e023c0a880890d2611c436986d115fe1f6c3508549008e277c33383c882070c8c044c1070112023c36a86d1071e0e1c195896b0d4204d457f40898daa1b4c04485e507ba1b3c027862b04a6080c03f804f1e8e11c441688688113040c03f804f1e8e11c4416808f011204d457c8ac506fa0f141ee87530baa0f9c503800f076e113c4128192826b1b54367804f1da218aa083c6d50d9e013c3158253011e02240834103811e1b54367804f0c56094c0448103020f080c57d410380fe023c36a86cf009e18ac4258f59105a17242e28107042a17d42fb8135081a07f442c86d9020504d603f808f0daa1b3c027862b10963d647a3882d0b92171400d81a51f4a06d420887551019041e083808f00fe02243688399071e0e1c0f98217026a14dc39e844f049a0cac44a421780fe07f43ac873c83fb17142e4807f011e1b54367804f0c56212c7ac882d081a022436885bf071e0e1c23781fd02060cac4a841fd802600847d281db013e016a0f9c10700fe023c36a86cf009e18ac4258f590d1e1a8409a807f009e20b47a38471163622ec596413580fe006c09a83bb09ba1cf209ac07f009e3d1c24e882d011e02243688399071e0e1c36b844f049a0cac3ae410780fe023c36a86cf009e18ac4258f5901120e641c78387008e07cc2fa8107089e09341958896820f17142e4807f009e20b420686d50d9e18ac129808f071e0e1c195895303fa1d4a059c42f08e210a2027c089009e041c05983e8820f1b8c59d40b3809e023c3d48323071e0e1c19586d50da61b44350896f12d602cc0838b390cf2) (q (ReplayFast.packedGroup 6 0x842528c42f0c1d1e5e0df879700b5293e2658a4b856e03fa522c5970d7d278e25187e1050a278c1eb852512da104a51fc6410bd128ee1a3860a947307147de4a3786ea1b0a51ac6330c410de61bc864113ed28ce10a860c94630ffc1ea4a2d8e8224d40814a2b85d63aa2514c2530599289e21d8c2c943b07740d24a1b846a197a50bc5670c1128561318202942710ec20d4a0f88763012506c43303512466238884e902f0f5c40b83da8e8308c450c467f8e8219fa068c5b701a117d613c85f4902f20f424b8919102d282e12981ac941311043004a0784be3e6a502c3fb0ca1280e081827b10530c9c10540d18dc603440ed86d90382069c154836b1052040a3dccf8103ba069c3dc81a493ff20a402349f789460a1431649f184ee17d23f7c441044e1fba231c34105ad116e22d846293df08740ff473b8e021cea250c4a10922041a4f6c4a107b527a61c1824893cb127c1ed477583961dd24e5ccb70c6a32ca4adc95b12790de63f084a3050a1b543ff89e313960de24f1c7e109460a1436a87ff06f2014c1eb47278e4e01324f0c42d13c210a249dc13f1275278620f86f90c721ada4efc2bb0572016a4eec5b302f9276e0f187fe93b3087c100481b8396206a1a7c34f0421275622086fe8edf0b2c68e41a183ea06823a0c7410edd274e1e280b30dfd1dd60c987470ee927460e1830d037d272e15b81f7837e070c18681f69267074449947ef8fde0e92096c12d00b527261f283c48fdf1fbc2ff49c5838a1ffa0bcc37102f127060748036937b09e40e149bb845a0842231c463020d26e627f86b6936f0f7423886f892b700a437781e31f9a0704480895a936b0f7427f88569353072c0e48b5a934b055408b4997856a0aec05440a5814a28740564995869209224c8c2d50696045a055c45501561eb24c7c3150a523b924c6c189031a02924a9c3e312a526261a5834913120e2c1a5834901fe0292173c1c5032902ae2c782e7015616f4256482b86920d042ec42378022056c11b80a483bf0e0c1c881df1055262e23282a4931302b426880a488a70d8c08144498892114a4c3c3e5078d26160e18a25037d0e1e1c380a892fb0dfc1c5838905e607dc0e0497b84a627940ca497987ca17b24bbc4391ded0e562168899072913f62d885b309f925d601081c092e331f4641847b18f525be010893e92db123c321862c92cb062c0c4811492b70f2c4ad896492d70ab407f49678596315a4b2c3cb0bde1324312865092c714241fe885692c30b7c0de495b855e17ba4acc5670d55255e0a1854a92ab09e4349495387ca2d6a055c58f05ce02ac26584ac92a3085418f85d8929f0f7442b494d84f206fa3b1c495085a1d8c214494b87ca0e9a4a3c1c9035d25162b1856b08550176093805c928301a4245844908511d1e10a8746927b008c20083d890d321a41624933832a196c2ef493185960652497c32311e12496191820092430b2c653491b84a618c2229c453020d246631c842c922f3b94773852907a5245608a8a6f0239244e116826f041d233e0c188ce8e4b0614392474d830a1d32463c183118d00be0c2802e92230d8c17940958002025210cc065043121460c18850915712cc45546db83b61b6a3f8c7f10fd716dc3f540ab80ce02aa399c3650e65185e1f986168beb17d47e0415d802205723b3c767085118ee262863a81db0a9c076463d853618f242ec44d10b9243613a81be8c2318447e0468d86361a3246ec52111b922d601288b490c7101c431490b846a1cda402c01110091f4603487d08bef17dc36a458580da16122a9c06d0aa5241613c863091bf0da446f48ad86da22b2454c34f1151228603688a0907b01bc41e487186ea21c2410c37510411f3e2db87ce9203149c7a5433189ae0cc247fc3690f151ebe0e081c303b2075c3d748fd834a000c108412d863204b247dc075085523e632085e68c77131c1db40ed898603b44ea863a91e7147c2e8867e91db159c35748e785520a22346c52d0d1923961a386ae91c7004c12281a48c7b186431e48e19966331c23d8cba91bf164436148dd861219fa376ceff0dd91c9615384c30e49236e11a820c91b301a421548d78436065a46ac6410c55234e24e842c91a30c8c768463b854e18ea3a6c2a709861d32467c5211d8119d63598674919b01a422a842a9197061c0c48147150900be182802e9193120420c48c78612148479a402f805e0a8c4de48c58e961cfc28248518d960c2429088510cfd230640f8106917b0aa412845698ad20e1a3dbc89f0f6d22ee18a810d0a5e04c245ac277037d22c61318620915b16640bc48ab8a2616042d748a981461cc2453c2b302012296226842a914309fc109489f87b2131c1ed489b86a20aa41234899885613142164897888e19f244ac00f0769224e31f8529070204b2448c56508d5223e264865290eb0914072846108f3183423c860e90e713dc7c447b187f21ec2438c59f0d8121b6006835a84f709ec136810288bf005422f4869863e0842432c3f50771218e27783b890c30024748485d8666163c215485b87ee17a2429c18d03120e342e585c1072e1194057885304912166113819290a706340c48013014d213e129882e909709e4316484187ba07142f5483d831a061c013849701bd20e63508600906f0ce40b4813d0ded20c610a8196905b) (ReplayFast.packedGroup 6 0xe5e271806107260e3416a818903160e5c209c06107260e3416b4397802e045a0c3c1870312104a030c397083e0184217867d150901862178a91031a062454a843b0872288c55080af01ca08ec030441f883e0e5c1d48a90883f06240c584e30232299a1cbc39714cd104e2a48073028903662d580d8872f00644b24385846a06921afc267105d0cfe0e48194865f00041dc4093831a06244c68093014d0ca6163831f05890bde22683b685170fdc1dc424f887e087c41c4219890206d6131882e81b306d406c420983ba06f20dac385000a000c03081b507260bcc0e0819b12ca299a0cec67905ed03660ce80d8836b03640da8061033a000c5438faf151906d60ce806b148506760c38189071a0e1425340d9870a16e41c685c1065e152c465406180c20e5c1c68247031a062406c80a700ca028206cc397071a091c0018956814316e42e0854b043101860308397071a091c050824908c20e4c1c68a7105aa2592030c06101b2107c3a78a8480c301841cf85cb0b8221bc23240d980c2232c10488cb030e06240a2838d070a0cb2030c39f030e06241c685cb0b820e14049846700c2107c210832880c301840da8003072e0e340498247033a093430280d9031a061c06f85b9072e0e140df828f0d8218a206cc061031a061c0da800301be0e5c1c68093048e067412686050b8e0e4c76d838511ce01843fc838d072e024c12686050c0e17c42e085cb073e119c2e3839308261a2c1eb878501b106d603085c10b960e7c049842308cd03661c9839703ea0a2c19f40618ff20e5c1c68093048e17042e5839f08ce001412780d906be1d3c002802500520d7c2168785073e171c2e5841300020e4c1c684c305ae069c0da8061148d130e0c4818b0f25036612787f901b227f454d81cf150d0a2e1c288e700c2293452d81cf13e901860c6818700c103661c68397012609341c9824f0ff217042e5839f08ce181c30285c70d1617c42618393072e07d41cf85c70b96104c0c6818703120e140c5883d0f0a21143e287f30fae21244238789067e14842b0828b01b2184c41f85890e99130e1c683970126093400082470726093c3fc81f5034e17042e5839f08ce181c30285c70d16104c00285f1070a239c19f84c3085a1e141cf85c70b96104c1c98189071a062c16b811709b20f4a261c00506bf061c0c4838d070a107c194c8cb028a0ca219fc18d030e06240c588450f8a1fcc3eb8849108e1e2440c86cd054e0c242b0833f09860d7c46787250afe1624421841f107d093e04985c10b960e7c233838d072e093430287f90002001412385c7049e066c4b2882d081e3c4c3a78a6a905b171c1c986890bc9093e12781a68ff3024c2e085cb073e119c1cb838d048e10bc3fc818703120e1441680050656050c535482d801a108e1c68385000e3e2c211832911951fe61cb838d048e00340c681890316259408b895f09c63b5402f479389ba045a049cafd01261e4c10c8245073e214c2a48a6a8f2702840c4818b022e137410c4785905a28441f28b1280c31fe4030879301721e12030c18d030e018257ecafd071a0e5c124845515292bf61cf85cb0b82105423284670476024c20a89578b72061c0c4838d0b820e1410c832b12ad08662e385b9030e0e342e58385119608641974afb89f213ec0834af9856207d2114c01f04512bde296868895df14c47a54aed83ba0202206c40d1d1e1042575c2b702012ba664b8c9b08f63252573c5230ada041a572c34d0d5d2b8e262846708d215c43054ae18272001a340cf570d012b161b5836304251f0e26b8ac483cb08ac0f281a48f830ac47e147bf86960592347c67907da0bda0c1c18303021efc3e0868f0f85114e185845295bf19142194ad780760e9c08f84e30235045608a811b0ade058a53bc27d14ed2b560028212918323042564ad18036069a55ec0750f6925164a28abc959f000c1074acd80ea083a1a7c071069e050a565c5bb0a1919b60eb866c837700940dd4ac989ae194a563c07104152b1615d80fc8cdb08ac135866c9587190455fc60d0c12110e1a88442957b148c1ca45638ac6148c2c68106956f134c3044ab586ce0caa31cc32b06ce05120fec639089607f421646d387720edc29186d295670fec7c185e49553113c1db474783923a7c3a381ac954b097c0d84aa382aa029254fc4411071294e624800b16a5280e0358a028b6f00842db474d8d9a1d32392c6cd0e49034601080d08db70e4436d4741802e1d0211bc067046d26ee03389ba8c7b12d431e491380ce244a2fbc07114a516162fb80250b092a5e03980751bbd2a4e17385ea951f05540a14a89862a0b52512c0250dc1156644e88b50ab20d8c5124a7f8c6229e63d4862a94ef09bc08149e3805227dc3ff89e314eb0ae432a49f18052161403689f0871f0df41c74a6f892a0f6a536c4010bd529962698f9292eb078c4ba479f80ce1e7a531c47105991e5e014879694c33b942dd8162947307b400681a6946b01d411a82110c1a182c22888e4902f01bc24b8027102d1e5e377840103c6002c3cb46e3946a1b8a4e9c2eb05d9243632085e48dc70f1451c81ac8db30f8c4e945b78dc616dc0ed86d90456243252fce59088230aa364c6c70d921a62486c90d020529762f582b90ca1296624e82cc94af0a1416640ab81562332529c239064a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e43ec85b30af216c40c0870102ea04bc3fb80b510fe129c2ca888d11061b1c28985ae80a30d4c1a8834d0fb20d1c19a812500a21e34079833910f2041c0ba812f0fee02d41abc87f094e288a0bac6f7027a21e42bc816b0fee04be2c9859f142103ce1a683510a661f1c29888890612149444183530fb20cd4097833880a30d4c1a8834d0fb20cd41c580510f8e03cc28785310a4a222444183090e3200b4080807902a604be37d8983025d03ce1a6835100a21f1c0928353068e0cd41c5810701e6169c08080b1005a014c40883050fb21c4c19c85170dee220c09e84bc81e70494083807906ae0104079893f06a20d3419a83530fb20dfc0a986f7027a16640ba87f68b3315e41a88347069a27d21abc125020e15e41a6835106a61f641a38879066a0e2c07f8599018a1fdc1ab88368b33041c766840f0a1627b420744bd8af221e42cc87f702d70d5c0b5405187120144773412586a60d441a687d9068e0e2419a838b0b7615c42b686a90ace0ce437d86fd1dbe260c37284bd024a014408087c9026104963ec888110fa04643e38125020203fc03180ad002a0524674840f19e210e46768497084d04960168053024a204225ec7d910fa22144408181015e1e3403e84bd0b4a04643e38bdf143e14743a4853b0cfa2faa2d2cee7005a015407882a3102112c61a8834d096e12c443f834710f20d5c1a987d9071615342d2855b0abe1554440887d110a163c083852f0a561f1c43d830902d21c1c4c18123005a00c43c6810101fe02640468936896f0d441a3834d10f20d5c1a987d906fe16d42e184b70abe155443e8885042e134426784c510f61e34443887f0ba202d40b587091272185641186130c2a1b0c44644b786a20d1c1a683530fb20cd44fa84b70e0919463658181066a220428d85078e9212de76f833889630d441a3834d10f20d5c1a987d90d96060419a838b0962220c28384b70dee3b7c09e816b016202d43c680ff005a1944440851b0e421d243e384b300a221ea328c351068e0d3443c85630f0a22142cb86951119141e1a683510962220c1a987d90ab619442918880896f0d341a883530fb20cd419c44b186a20d1c1a6887906ae0d4c3ec86cb03020cd41c5851502d21c1409e86df1dbe141c0a988ab02fe01e443d84b7096a12c43c6888710fa04044fe86030ae21c32283c34d06a20d4c3ec834710f20d5c0b487070e7e14541bf855b110219442d9852b10f60efc28386670d771b04446465186a20d341a987d90aaa22142a6810706a20d1c1a6887906ae16342c88883111a145433386510d761dfc38581688ca30d441a3834d06a61f6436581810716184c30a88870ca2180c43e855f096205fc09e89f49447163c508c88d14071a5444249ff86a20d341c584af097212fc43e888713fb15c43018f9f1d2a11ba4fac87906ae05a218ec31d0a6a3b924f0c56b099a041a1c9c4d10725267e29a831d0d1126361a08365020525ce00d8029037e20ec56881a500c30dac030496580e217d24abc6410c5125160148f3712c6041c28589e492370ccc45281f305ed242e277810691ef19b408183270ed5239e22784c291a7000427785330771233e2658aea8d3b1a7410186b11235232e29884c7020d23065da82cb174922c66df82cb1ae122be1658b8c90df35ec1658dd490a733e40e78d009093072c5b2484785d63382422cd9f1b5e0fb45c1484383922d8241fc48f020d20f62858106905b097412f80ec8e07340c10f8be08d030b2c6a3430386061c0c32c8680903b2074113821b1be9207660a821d181d20661c5839105ad04ae18a812a902b086c56047f9828a0d14195434f864a0d3a3fac6350c3d15d62ba835302c11fce5b187d785962dd23e2c4c50f73100c1db47b5804600240c481ed133e1ebe200802300b51e7e1c483130229018603089fe8f27018453b46d380c21b4a3c4c06115f51e160308ae68ee301844a2439580c20e523b5c0611579158e030856288a7018422941fd80c207f23b4c06111811d9e0308a2c88b7018422d476380c21ee22fac0610be91d560308a028e9b01843cf473d80c22782250c0610941112603084488e6f01843b1473380c21eba11ec06104791c9603087b48d17018440e461780c2242a13dc06104f5184603088148c0f01843aa420780c2081a2e2c0610b89172e030876a8b8f018439b45c180c21cca2dcc0610ed116ae030873c8b1301843b8456180c2185a2a5c0610c21130e0308766808f0184023421780c2085a0f9c06103e5129e0308f38820f0184083410380c2040a211c4450846000c21443b180c20ec42118429085a0eac2b183d2883f01841d884231d4a3b64002841e88470fcc22283b6883f158c216441380c211341dd83b3000600041fb83f507e621743b188a5020e159c304860f056a1baa1d8c003076210a21cbc06f11a50e4e04f88a6871b006c0d28fc50c0a17a211fc23f05720692131c48504c622c40ff863314650636226833300060eda0c5c00f045106260068f76830f239430540d992be017a050c06f0fe9024e00588e880c30e4c0c68189071a01840c38a23012625cc16a409380c2061c51180d90126019403480a081b30e4c1c6801111ed024e0c681890126263406c8a90830f01841c9838d05aa0e5c20981890316005c08b8a8509ee061c54888af1529) (ReplayFast.packedGroup 6 0x25aa0dcc48110cd011e185843d0bb21e04023406183720182274c071055708d41c28211041e06a439682ab1319135e17588f489830c8c76744bd8e5a1e4c10744bb839612be25781ae897300641db83b9098a1e2225bc6f910ae131430844b58e4615cc75d899d01220d2c0b144b189620f8c7c244b194e6381a257c2bf0329121e4c8811a876310e450743a1828a174c0a4438f80ca00440aa89991d2e174c0a2437b8c5a0dce08c862886b3086c492435788fa22da069c0d312590d561c5839105a90d4e0e88194868f10e437f43058872292217ec471116d02ce1e280b307490a7e0d683e7053e0f1217dc02316f90ab61138196854f25946ca415f82be045a151c279071e26f214fc0b700710a6e00086d70775060621f883882f718c41ed86b11ec905d609e816882d70d041b1832c82a723b457283530239051e25a86190c7a1cd4243414186fe0e2c1474133855a03f2097c32d011e0d941074125908e333a091c6ad06a21d1208cc3730d81042e27983b309c216ec2d883cb0a1903ce304889b0c1903361c186c081970bac0d7408b892a108c27984ef0762041c002850b14dd01f61458eaf10b6000418d8ad315e501461b185c4809b0d1c08140338572178c3754031880e0ee2017c351069a00bc018878d09aa21ec019888109a221f41d084d7110e1b341c483530fb201342ad84af03023c0c1a8834d005e00c43c684cb10fe16d40284031806600bc1a6835106a61f641a3887907120cd401885a3011621ec26684c709a621f443f888700fa161c2c082a7111a220c569837d111221dc17e8355029d022e19a838906a60d341a8802f006600c43ec804d1102156c19c86fb0e72022c43f84c510fa0e84274408b805e16d41a6835100a30dfc2c386ba80631f6402688810ab612bc0c08031011603a43ec88810ab612bc26984cf10f621f405783a100fa1e547518a2e80631f6402688810ab6170c02881310f8e032c36689f9110e00c4269887a819712bc0c0850680a31f64440855b095e0604028808b910e1b34283405181d222043ec84d3099e21ec44a887d015e0e8403e8be6809b220428d851111122b4c4414033805e0d4c1a8834d0fb206041a38879066a014444384d309ae133c43d878d10fa00cc2d6851f0a26222444189010d1a21dc408835505460bec393403386a60d441a687d9005e014444384cf10fa157c264887f09ae1e34269887b095e060419a804d0dfa1c0437280330b5e22ac2be808a80670d4c1a8834d0fb200bc0288887099e21f426b878d00fa134c43d84af0d960dec44480f10d1a00cc408408b910a1364441405186a20d3426e8885005e022c262887f0afa133443d84d10f1a0d4c3ec85550d9a16d4257818106fe0144444851f0ba21d443b0861481170d441a683530fb213744428555005e12bc19a837f10fa032c2bd857d0afe220c43f87f70996131c3c6887b00fa0a9c0a9808b0dfa02c4372863f01e200c43e340cb86a20d3443e834710f20d4c3ec84dd110a1554366802f0b8616d4257818107120cd41bf8051111212dc3fb80cb01e61e3403e80cd02a63c3444140f3869a0d441a987d9005e12bc36684dd110a15540c084d5099621ec43f851f082e14f2066c6cd030201f40a9808b1dbe02c43a488930a421f1a065c555030204cc76f87490a3e1454290887b11061f1c780810b0c7e12ec0034051805e170c1c48688805f0d341a883530fb20e24017855b1102014457b888880a30d441a3834d00a222341a987d9005e1554442855b1102158c2af887d0b5216842a6833507160dfc25887f70b26041c295852f0f8e032c066888681970c2443d88830cce21e41ac85d111e6231c3b282a705361de43c6886b1dc6032c309828f0ea605ea066c60312b101461a8834d06a61f640178555110a0dfc3c5402f86a20d340668351069a00bc44380f300a221ec0a38107024614b444485d10231048e0798147020e0d441a6805110f600bc44384bf025e0d4c3ec8335024a22242e881230be219442c188830a521f1c35a86b911ba050431b41258a1e060429388830b06141a091c351069a03cc1a38879024a048c08341258b761aaa08cc351069a014443d802f110e12fc079856d0f0a041c441852f0b06199c42887c6805f0d441a6802f019b22340798124805f0d441a6802f10fa180c0a386aa805f03cc0a3810706a20d34017888900a221ec1a987d9066a10bc0b5858b0b0e160c3fb887f11061e1429488810f8e04641d080cd10ee19a41d98d2c819b17cc066878d00621c820b5c351069a014443d84b901e600bc444851f025e0d4c3ec8181066a141a0a3c351068e0d3443c81238ace280a017c389005e1a1a01ac6f5024100be1a8834d01e6049444685e1102204bc028887b06a20d1c1a6887906b20d4c3ec818107120cd45698689133e220c287852d0f8e160c4408035060a00bc14f81230f1a01e44c1833113fe1d2a097c34d06a21b1c446812586fe1b02079c34d06a20d1c43c83530fb216cc2bc85b100a221ec0c080f30f1a04bc3fb812502d6051c2d784b306ad051e1a68351068e0d4c2d985b110f61b1c44684a70b22165c43f814711060efc1e98aae82d716cc1a8834d0712147c3448888824b0cd41c587010dbe054c0b58079016203f2079c33506a60d441a687d9068e014443d83390982)) (q (ReplayFast.packedGroup 6 0x142c2f0883f0a1614242f08489079615a41d9483f88461cdc21242b1856226b241bc0151ee920d66df86a11b75208e083845f89e6117a408c3f307720ecc000881090270c5c5694811898a3ae23fbc3f70e951fd6202810682f305e40808fbb07063ea22f0c44b0bc1192e3258ad88eaf0c8c50a473f82022bac19883911db51c0e08581068cab115c2028ebe8c7b08d44ce458d890a0f1220fc89f083e0f62066c655019a1db20adc15b025d147656f8f70865f0474381811681170cbc04544ed8bc629d224ac1f10bd5053608b80eb0299104e55689c70fd905360a6808285131b041448630865f125419780050eae0f5c28483dd0fea1cdc4038424865f1254214842f065e170c276858c865f12542168543085218f439b408b892a0cbc39f84230826022a197c4951f7e0cbc002842d0a86136428e47f58b6a12543fa473f892a1d3c6ac47378a861cfa2c6c49507ae0f4c0028509085a1634214452b88a2111c083432f892a0f5c537850b09b214ac212408b8116001421684290a8614fc2b081070a120f4a045c08b0e6e12541eb8a6f065e0eea3fac4d306f518f6267837a8b2f0c8c6f7432f865e15842cb863c8faf19e44d5883486030c043eb47ed839e1772381c315122d1b1e3638bcf0e06322a39bc00300021cda20fc3fd020d0cbe24a83f7083e0cbc752441f892a107a0ebc1d703b2040a3f5c3f70e411fa60e288b48fb33e8c4da88028fab10e430047cd8436248232dc65b1206241c32b89088cb7196c3e689ae8cb7196c32e89be8f9b19644d847c98b361b023e3c6b30fe91ece5fe83b118011e861f6893310491cbe088872e809f013c0814795801a23a21bec37d06ba0f6a2b1c01909ee158a1f0c4e507c20e9a004c0091ee91e360088aa2809b0d94026478b885a25fa04fc09f1edd042618a810902611e1603580e6872718b446f40fb89a203ea09fc075072e028424e88a104fe04fc107839301c51e060328a8e8de70fb4379477f8faa029a3bcc6790ce1146e01483d70a360f623b3c8990856114408347658936041a3b0c3f50a120f623a9c1cf04ad00be01786ac873312640834177873205dc2ce83da8ea3070c4e881f707060bca095c01b117604ac1688ee707711d2e52e85e48e930e441c482510e8b04bc108473f8a7e041a2f7c0cb05d6071433886770bdd1ce616583528c7719242f345d183ba20ea2b3c0190f6503063d883f90ace03041eb45678c763ae20a9c56702a50dc61c183708a3b12542e841218a3a04822bcc30b0af11b8601386e088f311e44ce4379804a0de2389c0170e250d861b087ea8ba715242e946678022199a39ac6171f1d08fe00d823e8e4f0d8c7cb430d802a2aa20f2c00d03c9034600680d080a30c34028472189461f3229ec5650a7914ae29589e08e33159c472459f8b3e28da2e4c5850b911c4e33687668e1b0b74230824511c600cc306426b84d6013a26ac24b05623cc2029c4d500a6292a385c103047a079c0db470989a23eea383c2db05211b1e363821b043a2f5a382c5950b2e18c2381c21b044e328a0b0c38b02c118a62ca85970c51148626484aa85770aec564430986121482380ccbd195a10ec5eb46fd8e06086c10e8bee8df735541758d668def33640e78cce8c7f333c4218ccc8c6f18dc31f88528deb0ad432946ed8ae60e822c6c5650b1a041a372cc5b1aae274c6b346dd971e372438d8daa8a43237429086dc836b12140da46df8a8a041a2e5c589088a112c2e585b90e211b4e2a084f509c11b2e00586a48d8f2f3410f8c8e8d87113479282f68d771134199885d0d691ae621f8fb28d6b3e2440984c70f111aa6034801311c61e843e845c1918617043bd469587ce0f12346c52d006118f62da863c8d0300a40df466782aa3c3a03ec3f70bca14b403e45ad87ee16b2131c44d04c5194634a862282f3037c0bc80e08c7f07240e88d0a860307443404121860213ac37681208c7b12643b6463796de21245b146199c3638841f18e1c8c2b06940d180171031184616586608c0730cc61d821d184117ce00d87628a4f1494293890c8bc3111408345d3803207f47c544238912108a178c15505e115a628584f3020d02a6053856901511746537800507a6278421445c59326133423545ad87b20f5c3e280c08b53133c36945a789fe16921e1c3e50786107427f8537074e169627184e08b47071456845a180d2239a2ccc49f107d163e2b58106819f132c06740618382069c0df80610349162e4c482d48b0f0d8c1b6814286e326341b881428aff00a475d4575815e183c79785748afb1eb422a82450fa21274373860c8af30bcc1bf82d68ac711f42afc9430775156e2e18efc80b7078c02d455580de1fa203dc55b00f60cec3ca44538682114a29ec58f098a041a297c6bf0b22165c27045238a621a22099c5eb140a179a060c5950da50236007893d1d2a1fb437785230ad616543e2810680b73f34010840b001e0bbc02d84d111d2030404681328a5311f41e2451f95e63a941fb851b8b2a12e20fec001000a13dc21581fd0771145e2a4844f088a112c03984f709de041c1d685118b3a1d3a1d6c14b028a0d1439841fd875607f4270439580e615241ca8f8b075a0eac1e784e0875b111422583b909de041c285849307a50e562258001075a0f6428483948a0f110435340cf819e) (ReplayFast.packedGroup 6 0xa476b85ad1d4a00542a9851e873709e448582cd11aa1ddc1cd4553916a22742488aeb115a154a28fc02900fa3b5c2d68ea50992000c2ca85f5095503b6076803880b301646ae80b5199600642b384f707760f74217841b0a6e21e4265cd5b09fe0f1a02ccd571aa602d417480290a3e1d84351879d001e0fe43d880590df2132c2b48ec88f3b23443a846a385d202d46ae8029003221cc06084f7000e10bc4be88df083211c4197451f80523b5c1fb851f1d4a16543b0807d099215a408383b308ba1a8a0bbc17710f11d6e02685578c82182a28ac2cb16f20d4c6af44ed9ace357c4018d64854700941388eec852b00a439089f709da1ffa05ac0b51acd06ce01482a3129a26f413c885709da0df431541778a6e106a05acd5905d202d46a981770aae35746af85590366008428a41b38ab206cc1ab8c5a836706cc14a8e0c8aaf35741748d5f1ab60f8c37f85290876355c5fa8c5b0c36218401282530ea105de2ab8d5d05d2354c4f880291aca0a5462d8d6302ee35922abc2e91aa6355c4a182e68607019c38e40b5816a35620e9c47b11cd048616588e6816b02d46a982e91ace357409081d31ab60c0c21c86a7074a29242ab82790b0a19347c6455796f2078c32688b504a625c44178c8286070c0c70982790b0a193464081fb17390c0e23d882f1392094c3268b9c83a735743ce85cf0356245c0d9830315722aec70b82cb03a60b1449f831f04ee230c64182e3182d0c0e23d882f10ce2724129864d0ef62d0a0d9ce0b1c1a0b2c4738481032a1fa463d41219aba06cc3ad87fd024200840128302824327cc446861b04a619340e181bf173a0b7c0e283e512960b141d2803b0aae0b2c09047fd925e38223adcdf11bea10e43538a490eb62e5463b89db1bed06ce6ae81b30f3b008401285159ab60c0e5bc8c5b03f711f44e441b38be21e740fd83030366358a181c79d11a2070a0fdc5cf0d66186c12981c3037e0b7c0e286750ce206540c9851503f622cc34c853906051e766f8875b1bee37e41658195038a24040e0475b88f620bc4e482530c9a2e5205ac0b51acd0b9e191826100520b9c0e0437983c629b205ac0b51ab105de165848111cd02d617480b502ed0a5616582e7129905de6ae80291e3a358205acd5305d200a405a8177122e358a0bbc1770d0219d40e284ff0326215c10a83dd0bc6201c306417780520b7c0e089371ac902d62f88d5305d200a42e78d5d011e25ac6ab829503be358c4838f3706f203fc0bb8323036619042f880290b9e275c48e87fd0f3a085410d875b016a1064217822e836724040d9890a852b00a416f89d7042a086c6b18bf5052a25124b5c02912d6273c21b897f0d660c8c33a8671058a1a6428a830292ff00a44b582df03823f040e28253032a0af4101497b80c63d9a4b5cdf90d0224de16582e6922f245c4de485b88c23e22351cce7125e33c2348c47b0dc519a612e89ee80fb216c757807d1e2d030600780230181194651f8f111219165e6f7859711e111ce21d89ce85d30ba46b3433d88f6097c101865108390c8634882c485d324dc6aa42e3887629220e9c2cb032e065414e82e305d211cc0e9833d06421844334869888e70ba417182cb032e065414e83e1130e252c4e485030cd6139c23986a30c212566165893e926f24dc6a982eb0362094c49f89438596359249fc2c5032e0c7c10a820c926f24dc6aa4939824200ea49bcd531aae24b61758323125924ce21d86fe8d6306c40d78253038a235447c86b10cee19c2496c2c5035e0644100492588f620ba490c0051e3921067dc88409127009c44983d891b70724065416b91b6000c0b581a8922f09e4485c8d506ba0b32484c68b0866267225bc4b71f89241e0f18401147d1a06340883b04a60b7c417867508e226e2481c0111d2d240651f8aef11f11ba60e286811076094c16f86e88f6b20e4350842f1f591ebe31e8385046a178c21940c3801a07b437787b51ed61ebc06187c291e70e2448a48e98ae2119a420c3c7108206ba409c99f1026046a449c89307ad239e4bd882e8e3f0b4438f48e18902270a209c47108251fd620487f4825b10bc77b4059825a01622c7c4c50b1d237e2b9809102c523762708549025d231e47088c71cfa11f473d48c7890a120473c48bb85d6370245ccbd904363292455c47b10cd1fe63fc814a91370d04195489583922e3a449c50909411afe2cd86be911f31846c8847d1b2522361918df490d7364474b8c608ecb0914117470390d63c8a067c0cf08d910961c58290815301a40544399884a122c1cc418d8992134c0c640ad802a02b21a8cead114a0d44306448d891a1d921a8c35111d90fd61fa87028c9f223c0c6864e819b128c39080270c5a18c426988710d82033407380e307061bbc031810091130054034891a910f14fc0858424910b11b40f988fa907f10a4215848b0e6d0fd627783f507651c0e211883f0e6e124c38143ab9172159426683ab07ea1b7c27048839b8236e433c8dbe8ad715ac48545658aca15ac27042b7801e1a92024c2b709a202640248100910313444b543d580460f5243fc4ef0e6d21f61918df090f72064126c349049921e627b84e089fb13f42704877801e23a2346caf30fee0004346486b80022bca231c99d0e5a118a429c44f00e6174c1d648519a76089c5f548498a12))) (q (q (ReplayFast.packedGroup 6 0x13fc4a78fa2895716cc25542e79af6367443782e687d337440dc8cdf07de30220b5c66d005205ac11a880f0c1618342b888e507d21aba247c1c50f6105ae01482350bea09e44de896502d50c46189882705ad0566350843f0bf503be0e28fa2818703bc099872f062203bc21c839f0be2105409980c3199e0bd400b8d8d1b1605643508d5505421aac3c6866b08ca0fec24783d28cd724ac4d082bf0cd51e36284850b09b60a244098107000a2aca335c66b0cc11cbe6678d7f07ee159a188c0ef02660c446678c5f1b0e362400b8d5509d217463ab8d7c862303bc0998ccf1b0e005c3208d5509d235f419181df84020854506413380521d8c00985d103ba06fc1b581df05e60e24185831103461cbc09982791e511cbe47c8235051d16b600d85ac8187008c00680c3000d03be2e780ee879b21241e642a18b760a821dbc885076d192e1fd864a8d1b170c34646ef889a2afa1a8c44d06a11bae032878c86e30e041b8431986321e7a342c6ef0d0915a627785688c9f1bac32747038a92214a2d4c44d0c1d16762258886872b0e5433e457d8d5215f2290c34b0e5d043e4598d8c80bb105402e80ef021e14840148cd900b212546ca452181de361224ac0711011043e077810f1b0a00a420a8cd900b231a46d18dc510160ff624082a790ce300a087c0ef00ba10546c282a700b103be02e810f01de0fdc2b38cce879b01f428583cd0002148475243cd87ee16a4791437b80fa1fdc77983910d1108665798ed90e06000424f856b051503be10c805d021e105402c8d7d199e01c4144837b0a6e1514077437b8da635fc27084e309e216641e983dd074d0a2626f828881df0de407783d286f30fec1fe84948513142428583a102ae1664083864706f5086602e810f18be35f46bf8d8d1b120564240882f10ce094c3bd8bf882b30a246c4410f882a00a44b1810f126e3a942cc849f0243256c02c410f882a0164090807112c600a43778ab306f20076003801d0a1615141ed859d09c213f40878144803b0f340838159003904864b180290242241c79b89450b620f346684121805204847178e291916120420c843b183a202c67d4121805204846528ca90d0231240e2880b032a064c3e68bce824300a46cc84811b3a04846cd405d882a016402e8d691ae610544b182190fda24da10cc21910771d5c62e421992c600a46bb8907128a3cdc2d883cd1999017620a805d00520864309883b136624dc4a5483b843200a441d8cd91016368c0438c02907707e43098029127e00a419189630aee1bbc55983cd0a1615141ec84e107ba138c1d38a1518c50f3640581070a820a8400183cc8ddf1a247a581e11075086610c86ee92970d6460148a784360802377c2e70596371a10cc029082a258c10c8ed71d4a1fb4453421984321bba3cbcac309c11bbe2bb802907b611c440586d3128a369c4338c068433142c4b182190a8205642bb81570f2e0e8400182a08aef337c1e5c2cb05cd08662858963020e25141fd864b125e372a02ec05d18be08646c6428998be35fc4708d8680bb3614144805d07b20f6c1fe8d890b321b4c667405d8512362428585091e6e041c02e8ea50dde252a02ec50b0a123cdc083854102b210541e5895b1296333c005815709ea204c02e811d121a0b541a684690aed256e2a085ad0216000c376494b8a8205642858509079a000c66782a182ae0a821e6c00715620e82144c00500020a246c483cd10c63b643e2849f09290f3600283cd07a60f741fd83fd092a151427084e3074e35fa26ac155028a0a94410895708c9125624a8106879b008c000800503f2105423883cd091e127c24a859911de125427083a109e214b42f5890d0bca292c232864909aa07c4797838902c912562a084e10ade0e82144c02303f2142c1e783d11b120dec324828907022b4c24a493f83be25d47a9864c920f241c4ad493780523b5c75288a78a1612ac264807c8fdb00a47aa83f71dae3a942d6850b0ad2166400183b30a821bb237cc43b01091b862da898a82b301942d881590a820e82269c43b0e35025e0e783ed1efe2ab437c87ec80971b84251872100da09fc013862d01c2083c269804b012e229a248c4911d7114566ce8515171d24765c2877d1b59017600581ef00b9245e3c080c50ccd1cee10182c303611466324825089d7007c75e408d969a023462642c980e21df2043c21b0876284c0cb808707520e942a782cb05920ce428c873b09d5239e2918a3e915b318c4268c6a91470b2c637482d94563672403c1cb1f451ff624286e384ce1b8a3f4c267154d1ec61ee80388f3b0f9c3f64777811635da379c1cf0de50586152816101fd1be641680388d470f9405941f3802a113c1d188d903e60eda317c00f12350e4e1c9862e89e7007c451439989e60e622e6c06d04fe083a28fc47b08391456036877c816b0f9c082405980b202d417485cd0ab214540078d5d0f3a356a28ac51f1aa614546b245cd8a3e02d46a98d650182145228fcd670df21a8c28f80b505d201646ae87770736356c3d8827903be26f44e882f306fe0d8c10985cd04191dde6ae8d5b0eee1ec6000879d85f2316a3bbcd5d1ab61ddc2b18cca8eef3214641897102411be6351851f016a35746ec8c730ac6338a351c2e900b2227445a81e100da154e56282f28a3f02d4174805b00b2) (ReplayFast.packedGroup 6 0x3c7463540c3909a19d429b84ff1ec2138205cc1a715f206a205bc0b7003a017406980b902f6006c06182ed09d2332a0bdc2bf1ab1030e43983ff085e23246b140b981a6017405b801d01860b0c00b80b91ace0ffc6d540b985d628ac05c80711ac5034e05b801d00ba05ec06942c399c228ac66e417b82f628ac2608d6319ba1ba46cc40d381a6030e06180171f5e08864168d9881a710541cf81ab05ea1d341d884691192106c1d48d631ba6138c03882eb0a5e048c06940b7803a017405b822103560ca46ac84c10586355a194c1ab057e006c16183ff05db130466842bf99a6005c26084e91b1d088600e805d082a0afc6d58d6719c2006c11042bf85d60ca415f82ec8443030427b8873054220441d5822108d50bb617582ed1b1e006c060828b16fe135c6ca43299ab2006c060828b16f2135c6af42bf80e202e60d781c50362094c109831f058a0b1c56881a7002e334a05bc0b9016d089611a85c115c61e9a05cc01d00ba02e40bdcd6719c2005c2748faf1b3902e617582ed035e1ac40e281b104a60afc3728d9b1b2a33443478803044a2dfa05bc05d003a06ac17a80b71b9e33846ea84391386005c41c83a508e23ebc10a83dd1b3a171c1eb40b780ba007417580cb13a606c40e282530652270c23880b7017205ec316863100461b9c41087828653358466d8d97002e01c40d3832904250bee16385a285d3085437c42c9834e1f040d442c3846a185c31e80c10b5a14740db42bf846a2b3c1c2408185a20202110c50b00223d141c7815500460f4426c832e83e30bac089401d803a017411081f1057d088600e805d04420afe62e8289897631a2110c1ab05d208846b98d791af6333433c84d705d619cc5bd822589fe0f62110c4bb095e372466c81c905d60bb45c382c91b29007600e805d044231b46388c6f18ba0bac1658675067e13fc17d422180ba07c60d582e9044a0bac16188471ba635ec3f48ecf171e0b246ce401d803a017420a81f105d61ac20f8c1ab05d233840f885090a16192c26d8289020e000c1508813080224320f8c93d0da6088420f800500020de451f890d07a60c6c0f8831d0b320d54278811a84431b4c49e864100fa16d42a289e5093e1384002800107a613543c58ac2838f370c6b9892f1b29007600e81c718d231c46378c6b18ba19e43508610838f007402e81ab05d2088406581c7018218dc27b80190f1908866e484bb1af5071e17580cb036209940e38d731aea35b447a8f1d00462dea0e3c4bb038e370c6e38da315322a743508220803b017400e83cd057e31c46358c5d18c60bac4a3892118861df45a742bf80ba06ac174822505d60afc6e98d7b1b9e065c24082671ed1089675482ed19ba35dc6cc894700e21df45c542219d161f544e1884d0a9e1394112822108ea11fc394401d80ba00741758d7b00ba00741758dcf125e36740d582e9108e01c43be83e8803b007462e805d18e2251c17d84ff0ce631bc5a786770596100454942fb927a2d3a00ec05d035600746bd84c105d20bec6b5847319990bee20a821905f60bd46bc8d6b1aea35b435080710872048c335401d80ba06ac1f984c1035e251c0e282e90362094c24784ff0a1219cc33b85eb07f60fdc20083cf003a2dfa247c93d171a25645bf43f380ba06ac1f98dcf125e36741748ce108e701c414443f3927a0fa6437833f171d0f361fb83cd0d1a01f41e984c906f50076038801c86a716ec2d98509083d0a2e03e828b0432191c2b442fb8aca0bea10cc07d0c8e086217dc465099a13141e941d18cea3662061ccd11886337452a8cda80bb0bec01480c3082a01740e880c10ec20d4c02c8ccb003624d427b88731dca12d408b4353818200a44d9835318862d845ee8cdf01d61ce46668973091e12da1a9c0290ec2030428d801906a5017617d8029018601746af8cd90d56034428d80170ec20d4e27b887307e60a8439741d1805210540e880591ace35640688b791e3a0d4c1f68d6108762fd447180ef1ac907460e883e919a615fc0388d8f1b56186c12987b11b510fa6014895d07d22f7421bc43b06a50fa606880291016005c1f48c0b09a62e3a1f4c02906a610ec5a083ed00c203bc6044353883226dc1d241d1805207446318dab1ada334c4058bfd06b2363c4b280711b4e1df4240884f0ea1074601483e9199a273c21b843b17ba25bc5b087a103a20fb41a9893910490fa6014880b07d211cc5e443e98052202c1f48c0b05ce10ec038877d0db90fa601487a312ca0fa42b887d988e6301a3d1c0290f3e1e8c3e6c8d10f6300a40e181bf05be07143ec47a388e62fea3cfcd791b361cac60446ab85f600a4061805d1abe336400b8ebb01a23d1449a8071054236541918da3180610ec63480d1170e03ac0148415142a186c1008dc504a6087c3f881c31b8625b448884670f450ffe060879e87b3008c36983db07b20ffc2cc42fb8d560bec00d80c1199e35543cfc4f70f1b21cc150886510221cbe41e83aa8dd3005c27442fb8dd21aac6bf872f1e3a3dfc17d472f9b16333c00b8d551b1a361c2748d7d0646080410a81a9034a10cc0e286330bb51ba60618d848d57017435580c10beb35a42fa8d8a8d5701746bf841500b21aac03880651ad235f40438bf88d57333c6b48d8b0efa17d6165835316f906ce0b581b28ae319e4359866f0dd2)) (q (ReplayFast.packedGroup 6 0x52a099cd9d1b361a040e281dd126235aa092c01d004e01643b18017199504860148121024a0074013813302d637046b3895d086e302a0b5c01d004e05ac0358ebb19b21f3466f416b9abe051e19182c31ac904ce02c8121003a009c30d82530ea21b2c2bb8ccc824b00740138d5900d604946b68ebb19a504961ac8cd312062ff2090cd9d1b2a15c46cd40d389fe0f6c36984a08117087c35c407d804e1242014c8170039008e00e80270ec21a141fb8ed71d4a2acc449874b09be1174085401d803a049462d401d803a022c01483951ac60074014884907ea008c00d83d102420e5437d81470b56034c7548ce4805300740a3808b00fa358c0a3807d1ace051c03e80291456355203ec01d00ea008c2a4867d0e9e22643a68493074215cc2378791020e185c2fb85d90a12207c46e4029803a051c0458023026601f40b58d6300ea1cf4238854b04a600a41d58e111e3638520acc075159a17641b28425025d051e00e808b024a07c46b14125803a022c01185490cfa01cc092874f0aca138424484930b1e1da41d084f1000222a439681a906960b5a092c01d00e619f42a48124816f1834304824311d901f6014801d011601cc0ac401d843200746e0807d003a06cc05b8db9028e360c17580c111ea2e120a3c01d004601f405b81468367008c03e801d04ce360c099814792e612dc6dc81c507ba3e8c6df40b78046006c2d68617016d01f600e807d028e06cc1888023079a1d341c7846902660bd445d8c011b7620d42208cd712561d0435643cd828e0074133438f8e9a190430b82350f4e3cdc474860a836700746de83e91456051e011807d026600746c1407d87d200740a3807d05d606bc66b801d05d636e46df81cf100606cc5c24311803a3682145c0e50622238a133c4c11b2506ce27f83d91ab9051e1f9807d87d201f400e8d83004606cc00e8db91b7e1f346c9407d803a360c011801d01a201f427f8dbd110619ba03ec029028e1ada011c02300fa099c1ca808b10920fd4090844d07a20f346aa8c5d05160bac638428b935206ba133c07d04330074633407d871e01f410c808b1af628ac6bb4219803a35c403ec38f004601f404581210432099c6e9421981160e541758ea91ac504861fa88490846003c1fc83d50772124c2b5407d87d2008c1ff83fb00fa0a2c10c864700021424285810702423a921ffc38f003a36e44588eaa87f70e3c1f9c01d145636f21f4c01d1b810e3e011838f072a21241fa8d5507a3215c35b84930ac10e3e1c78059003a360c0388023003a00a44048cd6871f008c02c83d107d20fdc1c7828b043201f400185090a16137c26d86470742041c2b983b287d300746c18023003a00a4060875104a6186c6c943d1803a1d5c6c9438f803a24dc72b42c39da21ec2011c01d0046022c6338023011600746b8801d00460b0c1c7808b1b06335c04583bd0982364c038891d11620cfa1c7c2c300462594014801d0116364c66b880b06f30d6460042c38046022c02c41258a12142c44c86ed020d008e0928c6d024a008c1bc838f000600042608d9910aa358c244849305850e3e0118125000600041bc8d891ac605662a4867d0e7a2264249815886f300746de4125824a3174092802306f231c41758947169e002c621437998e2317c34081c511460652156c2cb05590496011812506f20e3c6bd87571ad200041d58d6a86f300746b8412580460de475481ab04ce002c092437986f20f446c6875707af35f41eb8253105e11c43a78d5487af2b3410a83d39582362a1e8c02306f200041e883d30a962154129847100063384008877d017e302c0758b8e87a71d5c6ce43d18d0207140ca82cb0eae366c1d5c54b123221521bcc01d1b0600746e0801d0d02071445881948587152433e8159874215cc3b481070a121382011c2c302b2008c3bb83ab1d060de21d5cd69071f28ac6bd4023858605641c78d891ac63e2c0118b8b067e0b2c6e8438f858605641c783ab18c6316c2a4867d085e0ea427184e107a21d3a1d5cf8f1f1631d402e8c76871f0b0c0ac838f0756152433e8f8b085e008c13385d10e220ea41e885a484cf099c75481ad05d622521e7c4ff09c10eae1d580231aaa099c0d681c916f10eae7c780070eae2a5c5158dfa871f0b0c0ac8d591f16008c6bf87e917010cbe29185e6858700a40ac82c3065e0de67c58c72865f0b0c0ac80291f1e3e2c7ba832998ee1cac5e542c382b20b0c01482ed9f16358a161c15900523e3c15fcf8b03e31d5c6ab415982b20074633801d1b0636f445d8ea882b30564014800702f701c402c4159803a05646b8801d005230043958d9282b300a47a28058828f227c25587b681a713dc43983ff0e463a840958116816f0a2c1e6405d86463a1a00ec0d3016e007402e40d3816e034c02e8147079a31b46388c6f03e231a20a3c0b701a601746368c6b18e2318c17580c281a7017405b80d3003b00740a38c7118c20bac19182c50402310c16382151ee5051e05b801d18861ba462d40d3816e007402e817b02b20ef406985cf18c631ac63788ad18c210e44e186a10a760c8c10181470bf505ee00d828b018231c463484d7169d056605b805d02b2034e6388c6901a6135c0118b4e82b302dc00e805d077a173c3a68c7118c631ac63788ad17920bac4e1853b02b2051c0d840d398c6) (q (ReplayFast.packedGroup 6 0xaee0b0806d199a13cc0f882bb1ae1098e05983e5172107c60f882631ad907c60f88d70836701d40d941f19ada33342e98d52824301d4452885d089a07c429f812109de101c1d94307802a0c1a1cac5490e9e19f444c84ad0b6214442ca8703028a11bc0aa84fc871f32344e18c8e870f23ec38888990f1e12b21bec0eb017d0dee0ac835f917a094421e838306590d4e038887686230ccc42e830d86a20634256429180ea0dfc1c582910d250b9e45f895110710b0e23d8485191906d623687110a8e17820b0cd771ad620ec0da816105860c8c7438d6885870094666897b1ada0ade23d841908762fda0dacd71056e35ec0da8c5c856f01bc15b84f319990ade15b806f05771a8c5bd42b782c235b2152c07301250a7e21786a6852b0f942c6416182c235da133c0251e7905860b08263999a04b600c84f7025a0eea0b0c1611ae1090e4d283150b1505866bb8161089a19f41218dd7089a19f41de82630433113419988a510ba0d440c68737095a21fc01283b3080e00cc1f881be82c30864121816100321f4c1338757191d099e14f83230eae22fc10085370d8e07f441b41619a060864121826700b60adc034844f002a0a5422f830d08060a9433e8161070d0ade19186fd0401099e10c824304ce0a543ab8c46853f1d5c6484295802a1f4a133c2191a02341437e863504cd09c627b8eb484cf1a842fe42439aee08641218e2519f2099c19186a10d321acc713426380de098c63942679c461aec03782631911091e24d86b48487017410cccfb0ba6375a105c48506bd07460e888c2809f1e4c02741f98a5620fa0f8c07506a2063403f41d188aa233411d81c78e32183a0d9c4f7003220240fe859d0536150c1d1846d02be234c2f04179839e0a7a0b5c3e708260f120a3c42f107104ce24288b6824301bc246852b08510336035816a81870b2c5e240c1864a082a04cc43b181d01f60cd820c809707d40d140299ce239144978e80804f392472084d71751008e7ca8a26803b0074011806d004e00a40258ebb19c1012e0258029003a008c0fc8d7b10de0cfc28a8ce0809700a4011801d004e03046c64029803a008c025806d004e0264014807d019a0bac0998ebb19ae337466980c30242336a099c0cd05d60074011804b013201b40d8814704a6084c18f82c5026635dc6bc86b3024a1a620a3c01d009601b449e877d09fe19d466e4133928e22ba066c023013200a400e804b00fa009c4f88d7f1b06333c4e783ef08762fe2060c06d04ee22744e8855281330074011855901320334060412185d601b411a81139e66083a066c01d004e01b475d82eb035e21b437b8b6081830074011809905d601b40668d7319b2251c06040cd89ae12ec5bd877d199903063be8b8681330074011855900da361404c80c11b06007403680cd1afe333c00e806d004e1df41f78b7d09a62fe204cc01d009636243598d8500da009c6c386350f8e094c30e847101ce03842cf82bb013235a475d8cce821f110438d4099803a012c6c486350d6601b40fc8027019a35fc1eb87ef1b06001c5fc84390132269a066c01d004e202466740c1803a009c24b874f0181008e0878029003a008c3f5872107ba128c3f0850b01a6044c30d82530199044e6c981211b1d034e166811912ad008e09980231b3a01746e940238266043c014801d004e034c011807d022601746de41138c36097c6d38cdd10161f62011c01d004e04cc069811300460bd40478d6305d60c8c359892281a704cc175810f003a009c1a98d5703a2034c6684133804600740138d7d1aaa01ac667880b1d762fe41ac8d68824b19c432c82c480fb0074013835300fa0fdc5798ea50ad20ecc09988928227291435f83da821f043c00e84a3004e044c09281470646080c129878510e218c20a3c01d0fc213fc6b382eb09d9049600e810f0fc213fc39083dd0946008c6c68d850fae362a089c01d021e1f8427f8023022504862f68d96822735f46cd8d9d1b2a0bac401410f821e0074013812102263cf415b801b024a01746e88dc517161ce46bb4125821e044c00e80271e7a006c15b8d9b1b2a35ac39c8b7e8227358c0908d6705d635940898d5e8243043c011801d004e048479e82b7003617d46c2412180463552087c023003a043c6d38d891ba637146b18dd10d1e2e2c3658cdc821f008c0878d8d00ba3672087c121021e049400e8d8f1b2a366c3478b7f0d963342092c25f123d043e00e8027004635f46bf8d851b1619e4191810f0cde14dc27f84e109c63ed41d341219ace008c6aa82eb154a355a060c4290aaa1eb422385430e6e05e42848a308047049409080230181048600e802709461b54142837d0c61030609280c1024200746e28dd117161ce46bb801b0fce358a092c01d024a051c2518a570529051e090801d004e36646b18f3d1ba20f2c6bb801719b9049600e88170242049400e802713c636f46d38437180e202c66e4125803a278c6b181218c2604840118124826711741bd4125824200740138613024a26cc79e82b700361d444be825304e2203412380f3038e186c6ce87c71b2d04966af8d67028e355a079c0f30862182a090c0290242258c00e8027024a01ac342813303ba3e0475d85e704a618cc67086b30c3d04ce09982e700d60c8c340861b1166078412985371f8224440b5c2f302da) (ReplayFast.packedGroup 6 0x337a15dc5490ba6098c47d85c90e0507de0fb8310850b113443941f792360ccc1a880010c8a190431281f6848701641218125050a0d645bc8bf5054701a435142859ab224bc1ac8d61111211344398bde8487355c665812500b20ef40d9807516f21a8c6ac4125803a04946b741d38022269454487ca824b007463281d3003a049402c896f048608646c8424380e2024c66a41d3803a090c092805919aa364414280011b6a074c1658bff02aa02ac41886ea850b202c10c4243824a0164038801d1b5a3354142815b002205541218db11b3e23846d985c9122625543c08145064e137408189a5062a1f2a142c071050a36cc32f8215158236d2142c61309020a145ff80cd1b3d0a1600c84f70abd090e0aa8011048509ae029857480a309e44a689bd0cbe0144109415b8022019c135823b11861bac0ad80a4824b049400e8d5b0a92028c4668db1125e3642140c1450a220e82130c44f0cf902ae1c883551229028e0558069072a19f42a485c90cbe028c0a24125803a2ffc00e812503a70d646c84125803a2ffc00e81d319aa0494130839b043e356a130c07504c2367c1e58d5a84c30e5470682ad1c11087e03a8549113219f41ca846f0b9215cc0a241d3803a074c10cc35917fd074e00e8d9100ea007466a809319aa04946cf8b831b5e356c38d842f0cf904962e98d5a81cf14cc20840df80ea18ba06ec1e3120225d206dc43b08723092066c1b91b65022e315835d0c5901262ac80490116105406d8049082a016404582850daa0a8c024802513a201ac1ec83db01cd022e024841501ba03340458059003a00940e98c3101be049472e41d3803a25ec6894125803a10ec1ea86cb1a25037e035801d1012344a045c0cd01160074012835901be00745ff40dd803a03346c88049082a0164066801d004a186c129864d01ba037e4bd8cd4819b01240458415019a016401280df024a397c68d897b0d9630d45dd81c187ca1d72092c025024a25ec36580dd04a6249461b88ab1cc1049623d8d11115627245f2886116cd037e03580251012037a066c049082a01640458025019a0c8c092897b0d963b4406e41258646186c6a78253059609840e140cd8092147c29b861b04a6033206fc76f1a36074c68f408b803a037c0458049082a049414286d51216036a092c049082a00740b081251c56016401282bb12f61b2c46880dc824b058471d408b803a022c06fc585012b05846b7408b8092105400e8025012a022c06dc0590ffe0a14012806b04ce0f341ec89488117058471d8e391c5638dc15d808b12f6307a04ac049082a016400e80db0daa00941428f050c9a025206dc1611c7638e471f83fb1c79025613380dd07b2244404a40498382012401280db050a161436a87ff121607140928195059639cc69f897b01bd049600e8e471c6a39247208fa307ba0f8c67f85671c65036e2ac801d038201241fa80db0502364a06dc1c10092036c6c940df86b230fa06dc1c1009200741fa80250e5634fc4bd8c3e8093156406f812501b6012400e8d5b059601bc0128195038a06fc129861b19ce37bc27986a31729037e2ac812501b637e40128cf50e5625ec60c40db80de15243a788cd058613cc06f80db01b90126024806f003a0862092c049003a00940b08e3b1c7e0fdc09285591c55049635983230c361a6412989e7024907061fc81c1004a0bcc2c287ff038a24c47168323040233fc4bd821e85e70fe40e0801d07ea009416583ff05e639bc46b8ac10c0625ec69d43ff80da09dc0cb8215041d0bce4978d92838301242ac801d07fe07046cb8281859606540e2802511a206fa0e0c2cb004a065c10e82270382339c4bd8c0e838306540e28025037e070414082f306160c3c66882f117f50ffe0b08e3b1c7238fc1fdce2b0d660c8c350869887f336fc0248559003a0fdc6e68025125e34744bd879e87ef058471e43f582c238d21f9c6330bd10fa6431882287b711c4477813487b30a140128a408603064c180819687af16a437a8eac809301243e943d5976e1c6c732410186560d0447940dd804a070c4c2836d01b9033601281c313a2244406640df80d6009406f87f911320a0408040dd80d600943c280dd119e06fa1e6c285004a1d42197c32f0bd10eb637e8d19044e2f92161c06f004a0b0c1d6842c809301bc24e8285009202821d6c16d01b62612024c02501c201240df4101804a037446781011de206ea161c3ad085504d60a581350289037e03780e701be1c2421342bb8c260aa60b0801d19f90026010800881e70aa407942b781b60eb2131c071003a098c1618394843f38b4610821f1c85090e27b82431d4105860b08d7684c70e542a488cc815302a447d41f188f627220b0c26303e2058415b82bb0ef6094c11d847b083220bc2178ddd100a341a15dc9771ae9098e1318d71057607c46a983bd07971d3c2a4867d112e10bc1c7c4ad0b2a3c9c27042c380ea17dc3a785490cfa225c39881450a2212b2131c2bb02c2098c16180671ae20ef41ca8d52858705841de8d7100ea0e54148837a84c70584131807502f5098e0f882bb04c6024c67f83bd072a338a131c16104c60b0c03a83ca85870b0c1c743cb877a27245d4839517210b0e14a8ba884c705841de82c300ea0e5413143b3916e35ca15dc2bb08f6058403681f1199a13cc1d5c9c916f5))))) (q (q (q (ReplayFast.packedGroup 6 0x37e092802f00b6002401480df004201644b782c300e2024c6278bc71156315206fc35518950026017805b0042037c028800881bf016c01780df00130024010802d06523e2c1528a530e562f1a02dc05b024a00bc125805912de03cc06e813308fa050445b82a68283092c092805901e604cc014802f00420b0c4b782bf1b52363c16582ba826700bc01082c306b903ce092824b00b200bc4b7805b026611f40a089750c9a0dac079864d04a601c40498ce1105e33720a0c141024a04cc1258059005e25bc23e88b707fa37120a0c1330496049402c802f12de016c01481e312ea19341b5814101e5078e02c896f028211f40108419083a23ac1a9842f0a6e13fc00584e1078a2afc1ee89df0ff607140c98d8f04362ff20a0c0710126334a099c12504960164017896f00b600a46d0813312ea19341b581e301e7050414782af01e5078e038809319ad04ce4b7813303c639b473e82c11871078e0f188b6826701c40498d3d026634e2125c05b024a00bc010824b00a20bb40048303054a355c0178021054a00241c782cb032e086c5fa438f8e563062181c0dd00420144181838f06b22fb21c7c2fd0e562f7a181cce71a2e0bf617e874e85db00bc010824b00a200a400482bf054a37bc1ac8c10857f34441ac8be6849700bc01080df0496337400582ec84970084125800b057d092e3ab8cd081bf00bc03a80930157098c665405b824a00a4017802100b602ac06f805912de365c3958c0481bf02ac06f8059060a0d720f1c4851b79037e6d2805912de368423e896917f902ae010824b01be02ac181805900e2024c6a58d3b11562fba055c02101be0c0c02c80710126337424289770b1a22dc4288beb07ba34e422081e30155092e6d2824b06ab05ec049424b849625bc674424b9a462f9c0adc47d12d1016e017815b00420d54004824b00163e2c6fa881d00b5092e1258d1886ab00bc014815b06aa0084004838f00163e2c40e805b181e2a7c6fc438f875a24bc5f28a9f1a390d566d2802106aa002c7c5859686ab24bc68843539a5234445f382c191ae0b0450a415b824a00bc01083bd00ea01441ca80750126332a06fc2c300b1014603a805081570fcc2ff405b93e622341004029815600a4017802100b60b0c63781f718c102ae0558125005200bc02d896f06a6037c2f88c6f0596065c0ca821502b622e206fc6c71146065a055c029005e003c010805b12de0d4c7c58bd3193e2054660405b98b600a60928029005e003c17c4029824a00bc02d800f00420ef401480df0caa02ac1aa805906bb25bc1bc8d9286ab0bdc361844d081a1cdc1cc40df805200bc06f835500b225bc06f8d931b7e0b2c0cb821b0c050d5600780211f160e3a06fc00f004202ae161835480530494017805b077a003c014865501be02ac1ae896f073639c41ac8c3c873712141e283dd0ace1d5c68a435d824a0ef4017800f00b600a432a805901bf0bdc361844d07ae10342b686af0dde0e2c32740ab805e0d4c01480df00b100a6092802f06ba003c010839b1f1600a424283c507ba159c0558d1487370164010800f071f3dd440e8943032d0d760178353005e003c01083559f1e0162188c07312350bce0398394858701c4028424380e2197c13c8605042618ac42583270f9103ee20384b881570c8c3ab88f11a9500be055802f0486049463780fb03ef0b2c0ca81c50646186c162825312c1056e0e2847b1d0a147c77b83c509fe14dc21783dd09c2138c33186650cee175c34f85eb0c1e331207dc2cb18ce065c630821500e2197c636821508f63a1428f8ef709fe14dc21784e109c6083c33282530d3e17e4311860f0d663322055c1250156090c07d815b059607dc15dc47d08321074475842f0a6e13fc0cb81950a52138410a821b043a07141ee84e3100a198c33286770bae1a7c2f5860f188107de165892f08fa106420e88eb085e14dc27f8197032a14a42708215038a0f7427186630cca19dc2eb869f0bd6183c6a1415b824a02ac23e815b1b5227245c6415b824a158c66f40fb824a02ac07d847d16fe33442b189c91b1d03ee1218071024a02ac07d82cb02b611f415d82cb03ee2e2c4e48da68577090c03881250ac63374028800105f1056e23e851f1d0a106429b84ff085e13840cb81950a52138c10a81c507ba198c33286770bae1a7c2fc85eb0c1e370a07dc1250156337c2b18d9b08fa36a418288671b9a056c60440ab848600bc07d8cd706460d646008065002205540558f87014903ee0178d93024a090c0178dbf05962e1403880fb1b7a07de418865e81f703ec14a8da081f712141e283dd0ace335a017c243024a00bc07d8c6301122d3a07dc0fb03ee0aec2a488cd011224bc5c442bb8a9223344978da483ef03ec0fb8089053f0d645a041f786b22ff207dc3bd01f6028c14f40fb83ee0b2c07d829f9b1e02245bf40fb8a9201cc1de821f11f61c4444c842f08e203ec45b86a7077a2e1c1cd838e81f7152447d80fb17021524388807311320ef410f8bfd01d60a7c13c820f073608544f58da2853f36ac2a480730d7e12b46d385110b2a1acc0a284e10a421e6a0fbcda9171a366c2a4829f11f5022614f867c805f090c15d85d3011204941de807303ee0984161802f125e092e1ac8bee805f174c68c82cb04c2092c2e983ad005e1a8444542c38ba6) (ReplayFast.packedGroup 6 0x113c7d54199803a039c2b340518276027404a801d02ee09c40f98daf039601440cc82a683e713fc27b8019078e0f741dc4177803213dc0bb856710f2102439b4177880a11141da413b835603762b3840309ee3a547c4801910c60074015880901ba0a642b9809108d503762b3840309ee3a547c4801910c616740f985d30e6e057c2708ee5131e0e2446f8ea0812b13dc00e8019012a037404e835b02ee07544398457089a0ee421784110b66149429988791002045c29b813b1142106c1fa41778032037404e835b00da20240a3838907220e0400e809509ee05dc0b08ba71c7e135c71b417780da09fc450820f065a074c12840dd812a006406e806d06b61d1c3ba8b86828f13dc00c848711a63b9206ec01909ee0ee41ee80dd012a00740a38daf1b6e201c6da414785f20a2206ec01901ba0d6c036824700da00641ad85d30e8e2de206ec01909ee03741dc887308ae075400e819d012a06ac0a387f5020e00ac29284951001051e45d8147052639fc65d8a2b1cf9051e45d8147064e21e20a3cf330e09037604a801d033a06ac194801d033a00746d684f700320eec1dc83dd080a10241e383c509fe11c42b28879020e16443b688c711760a4a04ac01d069e051c04a801d069e037427b856700da0f7474a817709fe1d1c1e38b82828f00642b3840309ee3e24431801d04fe03ec2b28879006214f42c8863081f71c1428640dd89ee159c1a780dd003a0d441fa80fb028d0d4603684f71d2a091e3a38b8481bb3e2412380dc869f00740ce84f71d2a06ac194c02b092a016206fc5670806075401884f71f120074320862910f21b5c06f417789ee3e242178176864f151402c430f803a00ac1f782cf08d60c0e2868564845708ac0f3861485ff18ac31884cf095106d60158f8e81bb006422580750d76102c06e81b50e920bb6773815e836b16cc24d81b4848f113c12383a2859317ac4cf805e85830c9c178812702050afe166859b11a90aee03587f8843b3a5c4308410833319a410e82bb0526066415e88f085770c8c4538bd485632edc46d8e6a854f130465a4031803200c214dc47b13350a3e22b87b8850f0a1c35e862a81f709fc0ea8019059a235425287c501f6129a021c043022909ce0d48ad105920ac40a4426586b604fa12cc1a7034a0b1c10a87b4849716242d586a1085e085430042438f2601c425e8213045f08ac1938102805f0984017421f802a0fa2011c39f0045086e00d846283ef1fc400441eb802226920f1c6db001101260248008810307ac040409d813a31720f0c5b10dc1075622e84fb1f11034e0b480d2815b00540338461118608ec1dd80ad0c1e15bc1a286ae836711f420e41698932190447c8a3f0a62232c2958a170ecd034e38880d301bf16444ab40dd8032111422580318f1200c4083409d82fa05a406f809d0366333427b85d31d6a03720d9c0df013a0074666819d8ba606ca0c9c4990e2105a606f809d089a19f44398ce2824b11343208ac306a2000c1dd40df813a002406f812502d2051c70f418d87ce06720a3ce491c86391c1758cff00b213dc0d8807104a6083c10a81471f1105a6092809d0ac611f468182f9083210fc00a8be0824b35c404e80df02c2158c0b4801d024905a60048cf900120be40078d070c6e032a06fc09d001205a406f84c11c59037e26080de82d3387c2b18cf8813b02740be413d89e2057a078c2cd11aa1264051c7870d8102766b6818d032635ac04e8d7b014605840f085cf01960bac0e281b104a6099412c8d7100ea10f45668693063e1a8c05982c507ba0f7c17f85e90bd6075432486770e1e1c541288673027a273403c8503077e05a407880bc83c30784051c3051ae902760c681931ad6028c6bd816103c20bac0d781c5036228fc12983dd013a0b320f0c2eb0362094c0f080750db235ca0f0c1611c8e078472040a3831a35ac0b0801d0146049620a8641149210bc1178609047204920f0c8b713f61de20c9c0091ad1063600484c11ad105f600e8d6e82cb16d42864141803a367a099c01d1b21049635785b10b7a12a406940f38822063455f405b8b2605f2028cc3110b2399a014cead031a0f5a004c00918ba00240288029024a016c02c8d6b064635c423e8ccd0402085420c842f087620145fb405b8012016c6b64029824a0024014874f08e2014402d8d6d116e03cc1528cfb0646080c129864d1a0103ce00480290e9e016c6b68125001211c41d54051824a00240b082790b9203cc0288071069e197c109832704e6040c0f081bd12021c9c187825105e23332028c05100b103ce0048051024a016c6b68d71014711f41d94051824a00240b0827900b60ef40288075087a00844aa80a3065a1e1c4828471075635b2051c67d0146090c10f40df8ac633ea02dc05b024a00246b885631999016e092800902c20ef402d8015089e01a44a083a311b2001c43f829a81bb376c6068dd7010f0c8c4ec405b824a00240b08029005f01cc2a485d30e9e19f424c870308960e840be837f02c900a66a98009824a00bc02d800901be00a4631813300b225bc01080f3028203740c9808703ee2f6a0c9cbcf126632820a0c0df005e049402d80090052318c02c896f004203cc0a080871791050665288ab179d04ce02c896f0d8e065c0c982cb038a3f3412981ff194d03ce64f872b17a5)) (q (ReplayFast.packedGroup 6 0xdc1448083010b04e46324083951632746188af1176e10ec075841b083214e429d8475010a020c3ae833b07d60ce2144ce63098232c201bc03705120a3409c8b3d08760c8c30d841913b2094c23882cd16b90a365a982e316910a260dc83e5139211c423e873b04a61d74166811c83730f944e4847d0eba2f3a01bc037002e3ebc39d8b5917a6094c04389c914c632f201bca8b1ce6327c57a8bb918660f9407589c9074e120c23b84e709ca00e401b85af039a00d202ec1ab00a602bc144805d003a005c5038c9d037230c202ec47b139201743fe8b52851300741448e69098232da144c28907ca272423e875d17b10a265dd84c116bd02be00e8289002e0a4c14680af1cc50a4e0578bb8851b02bc4e48485193d0a2673884c1197d014e00e801700a50a1e0ad8d5c822b01c43c9822e81cf039c08a4247802e0b4418c81a68087010c0d342418866194c1ce85bd15ca1d6211fc27b00da08be109822f041d087e566822f0879080e00b8202843b005c0d5820380e200ac00341ff9b6e2e3c1f28ad68343005c1c5838905a609040d041f382aa019431c89988317005c1698241035105ce122817301c905de56f84330c823dc20b9c6410865039e53089148193039c7be87ad01921f420b8cfaf18fd059600e8dae82c700746ad41478c8207b447385e6827728fc29188f88273005c7d741379cda2ee43798c9e82570c640fa411d8bda2f5a088c74103ca1c7c08140e78afa1eb43e887df1199037e5fd8d9513aa365a057cfaf140e32fa03bc461048a238c396860d047e07d2022c0450e19015616682bf051e12a2029c02b1f1501460888053015d01162308764806306bc0d682df04a60dda013c4f7004e00c4022886100a207ac09587ca80a300c4022886109ee009c5008873089e264c266801900aa0874292805080ab009c00c887309ee00c40228861006604ac08b8723034a071416982d10e9a023c0d582f51326133410f870b0bc605cc143852f14160dda022c02710e600c43a684f71326133400e801900aa011403b8df101bb3ebc63d404589ee26cc0f58045033101de01388730062113c27b899307ba10bc06e8d5c80ab009c0188875027500ce439801903521c8c7504031804e13dc4c98873099a10bc00e80190066024402a8077006210440cc8525023621e416385370836364c45d8323058900c6013887309ee264c266803300aa0064431873f012200c40c58565003a3ec2018c4f7132621cc2668019054200c40b7854505763d2427083650b72038a02ac0270066024427b899310e6133400e801903561b2c38f8229003e023c07384b503aa045c3fa805505ea0694302868b050e05cc297837704a6037c43e82031be1037e013871f10e613dc4c984cd003200cc11480e70d96007c25a811700aa069434581ab05ea024404781d50fea05cc30282870a5e0ddc129821507ba10bc04a80dd883614dc1e783c6812b07fc6c9409189ee264c439801d003201b443682ab00ee091c1678f0a8067009c27b899310e6133400e8019035602440198411033216ec292811702be21e40158ae08067009c04881ab012a037400c8863010213dc4c98873099a00740ea80df006214bc1468033023a05c4015829905ea04dc1bb411d80320bb2019c9090d1600cc0d240958032218c27b8027132621cc266809100ee06ac3d7830e80ef13dc00c859d0ba601da048c02709ee264c1ee8873099a007400c809501ce07543fa811d0122151427084ff078e36447d78c64823b0e14274805502bd039e00e8289048d025600e802709ee264c1ee85d3099605da028c4f7003a159c439880108b23eda013c13900a2047427b80271d9a051c1c481d300b1009e09c8051023a025427b801d0032039c0b281d510e6115c1dc842f02c6104429288790a6e106c0134163803207cc01840e7827213dc00e801902c6059443984570772039c08d82c7032a072c0e48b8682cb04e40b18051023a13dc00e8019048e0ee429281650821091e2b38873099a091a0b1c13900a2025400c856710c6100c0b181d5020e07ce0c5806b1e7a05bc2a287f90702051a0c5c4f7003201de0af80771dcd058e2b3840309ee3e2400c886300a2047400e82cf0a1a091a09cc051023a1b2c02c411d89ee00642ce806f0ba6062c404814704e201de1c4815f02c60c5408e4051812a027402881f3003213dc1dc8873089a115c42d801d035600ac40480770526066420881170a4a04e443c429390e6113427b885b03560074015880900ee00641dc83dd08ae075406f80310a8a138427f83c7056201746d941f3803213dc02883b907ba21cc226885b03aa027404a801d1d2a1fd4048854509c213fc1e38bff1b5e206c6c8409189ee006403b81f302bd014604a8051052602442da85c3054e116443942a7835613dc00e801900560a6440480770272143427040918526014409d809509ee00640d58199022e0a9c00e802b1012024443942a789ee00640cc8117003a06ac153802b10110a9e03b815708d621ca149c4f700320a4c20283b8852702540288293054e13dc00c89b303d6074c3e58155007a0e2c4ca8f0e854f014402c4293848e00744398289859e2b2c235424790e6224443c41f3808a2022028c13b012a01440f9844510e507ce2e9859d09ee00640cc84870236057c1c8899500d2) (ReplayFast.packedGroup 6 0xd6c04c8d5a817300c405c8062810b04a404240b9802e06ac05c838509d2071437d81ae8173005c05c811106b6037410a81a5031207140d6825301be35845fa89d51abd037e038882881bb03741d88a49179231bc0c08c6a81bb30046dd8835141102e63a080171f1e0d6c38f80990b8e085405c4043802e010a05cc0170e6a35845fa8a9f1ac9026639a8243026d018e018806301321b2c00b83230106359a04cc0dd00c502162dd813c80c704cc018871f010a2184031801d1b2631844478305116e365c6ca8147017102160998031010a1b2c6ab408580c6364c63082e317f5018e0318017006208a404c801d0109026600e8d9100c7005c01882290132062c03180df1f5e316a06fc18b00c6355a04cc099002e00c411480dd802e02de7d780b718e1026604c80310e3e005c11480b9028e365417e8d56817308846304099802e00c41148099002e3ebc057cc6b010e2f2204cc0310e3e005c114809901be07b40c48a390da20cdc12682c90a4618ea04ccc611b321ff406f409787ca29441d240638a9207ca01bc6310c5a21c419880e28063025c00e80270062367c5c08da91b4606346d5403180621d3400b8097006200dc03682ab003a018c6d88daf1706043c5ff4063802e007403182d1034e071406581fe812f00c43a08037010208ac00b806d0556009c04b8da91b4a1d345fe8d5904f61d5410f82150302368204bc0310e9a005c018822b01021d0401b806d055600740318db51b622ffc2208839042a1d546ad4063802e01b41558063012a2de41f283a50762357204ac6a316f1018e3a0823e8063009c0188063003a368c6c78d9f17021d4c0b58da680c700c401b809500f2018c05781630132357c5bc86a3012e357204cc0af02c600dc04a806301321a8c5bf40af835600c404a81a103e6152404c8079003a02bc6d68daf012e2e0a057c017035600c404a81a103e600dc03180b902aa0f9426e83a503d610bc08f89c1014d026601b809500f200c4058801d1b2636546c88b7f0f3a0fb40e780b51efe03b204ac031012a06ac6af8b790df623d204ac037002e01ac04c80950646020c1494095802e02bc05c809507ca0b440d381c515ad02be00b806b0a920e5c50386a317150266018801d17f636546c88b7f07da1a8c3ae8d928063009c018808f802e363c19180831b5500c601b809902ba062c03180af011e020400e8017004e058c06e80b907ca0e9c4c383a509c613fc217880109c216d42d985910b261a2420785e50bd6265c0e280310205037605780370132058c03180dc813302bc0b18099006e01bc06ec6a30171026600b8099140e357439d825301ba02dc5d140dd87ca27244bc875d08e230541668c1681332e541f283a501323572057c017006e02bc0c581f30102055448a80b1003a02e406e8db7016e21aa06ec3e509ba0e940f5842f063a3b9c402895f0bd502be00b80370542020400e80af017202546c880b71b6d02e600b8b7f171e02de1918082812b009c00b80b907ca27244c383a7074a11c427f84e3085e138405b81530662183c10a868b02da038c129873b012a10ec5fd40b981720e941f28b411712021c5bf40b987621ecc6c980871b7502be00e85490e9e19f41cb8471091a10bc27883a509c20f7427f8ad3079217ac6c88db3038a095a01bc037027606d405c813b015e009c63c40b9827602bc05c8027003a37f401380dc817304ec0b880af006e08ac013801d1bfa009c3a68741020602e408e8641044a0b6208ec0271c020a1c60840b9804e02e206ecdff02f22e5a05cce0314563812057c037015e06d401b80dd027206ac00b80b902e202bc00e8c7b035602bc4a9874d025604746ae41b58e2e091a095c74d002e08d41c28433057204aa09cc13b01ba00dc00e81390e9a381c5cc86f3182504e606e813b003a05c4258813882e306ac00b8037003a06d209dc1ab006e0074101413780e200741ca40dd806e0374057801d18f6009c09b874d1f1a35743ae8bca826f01d43518b5081bb00dc06e80af0e82007400b81371732383c6ae80cb0e9a071460982e9034904de39a80750e9a1d1410a8e0d1c122a7c60940dd815e02043a0801701ba1e4c09b813b1746032c0e283851aba0c145ce4137802e01d421e86a3063e2e8c17580cb10660b1206ec13701ba04ee1f281398a52357209bc0750d4603765cf8a2b174502be00e821c81070bac0d78a81040100de01b8083004e318a041c139006e00e60138d8e806f020c01c8037002e05c47d78b51190a1a3c6434083807200dc5ca8df31bf21a3c6fd4039806e007400b80390106037400b8a071f5e2d44641861b12f227241298a631901020e01b8039003a37c463b847d13922e5201cc0370072020c00e801701b9020e04180171f5e35741518b508107005c7d78bcb16a227242838a070c3611c46408a29190500e601b801d007237c45ca82a31ab900e601b801d1be2020463b8c0f172a03ac28383e5052a00e46fa8df7038a04ea02ec01d00b900de01b880b00a706ac00e802a806f06ac0298037003a02bc0418137027232cc5ab84d317a104de09c89530eba2f5404b8b3c823b1d7408e4083803a020c0dc828c815f00740578289026e04e465d816b16b104de09b8c32806f00740d5803700bb00ac40540378356014c01b805c852700746db4037803a))) (q (q (ReplayFast.packedGroup 6 0x7c49d4109803a360207dc74d17f103d65348aab1f45033621587db0851032e5d88c9909e6343205bc07506662174090830c811334243518b6481070b3428c862c80d301a40aa85490501015e06280f50dbe051201dc013199900de137875a80630f8c45b810508fa3152009c01d00621d340094031819a00ec01b80130062020c02b800d0e6a336a02bc037010602dc01b80570062004c03a8089046a032456685d901be094c097882b1d26068a044cd2716e2022467840b78062004c0d5804b016e2dc2041c0370026020c07d82150026032c41c40fb83ca003456685d903d226340d44083806e004c04180cb885e11b447d84710a6e1a8445f831f078a0f2421e85d90a261a5c12982150b0606c40d685fd05d60b8415e85d50a0a19fc3304083806e004c02b85f100ea048c350883905ce085429b8acd0bb2171c3af8711113217ec129831f08de11c431386cd036206b434c854d0b7615cc1e283c905d607142c18513097e068c46281090305015e009803100ae16242e5808319e9018e222856b00c5015e009858900ea03742e5803100ae020c67840578496004a01bc03119be00c466a80370062042c66b805700260034018886d0222004c01880fb070a13a40e280cb19ed03ee69382e318a5015e009800d006203ec43682eb019606c40e282530da23b1c0d382d7058e0c541628057063e2b5207dcd2d060a03ea085c03119ae042c01b411197de13a45ef410b801a004c01882f910da310a07dc86d18b100de01880fb021600dc66a803119ae00c408880130062044c08c88ab19b904666748d2900e202d41078d2504a61a42089cbf103e22f9a088cb3f16d222ac5b94037806203ec00980371a6e0bac6758071022500de07d8031021600dc66b80130b9a00c408881190062047408f847d139223ac0d984190d2a13fc29b842f0f2e349208fc1c1189504760e08d2682332da41718b4c82232cfc5f381fb178d00de08580310222004c018811902b625a4238811d0a0e00dc625411d969a00de13f803682332cfc4bc8be6821703ec01881b7038a086c0098a0b041903ee0188013046a042c10a8cdb01f634bc0c08be881f703ec088cd2317d6141c5b640fb81f625e40c08be68217004c11a82150062336c00d80310216350406582fb0f69042e018818117b903ee5b68181167d02de6a1818d1a99012e11a85d9159a01d402580df016e1d143d48a3a81bf01d406f8262809708d403a809903f2012c2dd874f0bee1abc3d4860a81bf152433e82b70e9d03263208a34816f1c4411a8acd0bb2056438c826d0de1012e03a823505562b343a2800d04de0e24415804a8133150c0c940838a92145c2704055801a0aaa01ac21b1251004e04c8055006a00c40098faf18863a5c66a4035806a01540418069002600c47d786a316c208a4621408380aa00d401885a119a5011600988e3048a118413582dc806b026401a803119ad00d602a8013016e01544308034807f3d1401f8f0e806b015401a80e50062238c18982d7069a06ac40c81f502e607140228245003a095c5b98d29012e36ca01ac055006a020c0188013003a2d8403c83230c360804364825504b6085466a81a90e5a037c16b833506960d041a6814f0fca336c4bc86a11a55020e018801300f206ac191861b01060804364825504b6085410d81a9034a1cb4163881905ae0b140fa83350696218c09880c905c2053a064c7bd06121a243f140358062007401d8b6119aa0f9c54180350b020f1201dc03119bd00d606f83e7039e177c541867b031a14143a18035007501de3548076811f079c0d282b5065d01de00980c90fa2238c3d68e97149d00a622680290776110c23c406f8d421992022c013008a01da031c3bb077210242f040558132015400680310646020c6704055811e007402a803119a200c40318cd3003601bc07d8faf0215043e00d80730b3a1524139887b0f7e086c0a4410b978e021c62940fb80361134079831108f233cc62282151d3501be03780dd17ba021c66d40558132018c018810f19a6015466f8bdd19ae093c66d405581f6042c08880550062046469e8beb189e097c242837c823300c414d8faf18a901560188faf18b2063430d8c5104a60152088c03109823132085c0311f5e315a07dc03119be00c4665803119aa335c14d8ce119ba063430d8cd904a60a3c4318037057e03ec08385410aca042a087c0630062006c66940f3889a1b0c09282f701e60eea076c49d072e29644ab85910231037e17081cd035d037622684c280c7018c00e80cd80623352031c03100c6033459f8b6716da10ec37f8b6f06461cec19e89d9083211c45b98253059a2dc2066c03117ba018c01883e50eba335a04cc03119a1018e031808f80622d82031c0630062272439d84710d4609743a7806f1889018e0188b6700620224673403180c600c401381408063018c018808f004e1d3443080cd18c5023e01880630132023c00b835b004e318c00b80271b422ff40ad8da509d23562047c02700c6023a066c027002e3ebc6c7409980621c7c0318017004e08a4066874101323562066c017006208a40318027019a3ebc63140cd80c600e205ccef31dea11b2031c0630e9a037400e80b900c600c46ad801d0e821c7c00b835b04862ffc6d680cd18c9037600e80b900c61d04018871f002e) (ReplayFast.packedGroup 6 0x57c46985e110e501460ee8050813f027c11740d5803a0bca062c0f315d102de00e80b6810b002c042409f80e2027a061c0131b0503064ce8177036d02ee47b83250ed5029e1a38b88814b004c07d409f84620302043cd87010e2fe203fc235027a00a2023c04700fe356400e81d90e9a01d40698093013e005c75d87410b8e257c0734047812601fc6ac801d008e069c00b809f80ea33ac36c8cee808f027c026874d00ea19b402380a5028e1c92052c3af0379011e2298046813f01d43a2882b0345024e336807502b6077407f80b901261b3c0a985d8812707742f386070d8a1c9203fc5890b960f44058819d199501a65618981121a28fc18d8af680cb21145ff875d1b3d016e0ee8209037e15e43d540578d8a179a020c01b05f100fe267807e8013055403280111e8a00242a480691332051435283670202035c388400980223d140aa809309ea13c4004803f1e1e016c4cc834303e6004403281551e8a024c27a84f1001200fc053804102de041c26780d501ae00747878215004a08cc316805700bb362c560808e80af00240aa80111e8a024c27a84f1007e3c3c27b8065014e08cc352842f042a138c02b405b89ba024a02bc01d0752015c0b08e3080af3a7c06181968083004403281551e8a024c27a84f1001200fc0538f0f0d4a1e040a2853d01c608141b28100807f019402b400980223d140aa806500ba03dc04e8009042a00fc053803d124e0bc201fc09300ca01740aa84f509ee002427880f7013e00fc020823b08ca16d4062404180820d0c55a404182aa01944cc805b0a8a0dfc1c1845b049100fe278815500ca1e040a283430a8a085c22d8129045a0b0408680d8801303dc04e806500ba002404984f109ea13dc27180111e8a00740aa8667100a0544052803f01d2010421782f108ca041c2a28999028a0d040b382d503e60c5c3bd85eb04a602ec0d683a9039639dc73a8a49195502ee05d8c5e81ef01740aa801101ee00fc0d240f78012004c6c1806500ba024c27884f500220554119814f0a6e151408380f70efd0176004805c82530d0c4f4832a8013019400481790252022c12283830dd504a6008806502f2024c27b815503c2031626e83a0814b199c26888048127024c0ab814281271d343e581eb062a00447a2815500ca024c4028151018a10bc3c0814511360d0429b838303a6029400980250311024e3e581eb062a00447a28215012600940ab8013047a05b43c0831f040235f2049c7cb03d60c540aa8065012600240cd823d0b0e0dc40de409380ba1f2c1a481f30a8a14dc0f580111e8a0554032809310c200f409480a7085e116c0c183830492004c0c4c41b1b05060e195805a818b055403280110cce054406280a51dca0e0c4ee41578f9607ac18a880b03a63bbc1a0891682a30194333803d0e390526038820f04220c943c9414380ca074c0aa87cb06fe0d0402d413585f2317a08fc285199d018e04c800f04ca018c1db405b8292016c0a140f381e639442408e5481e7121423e8e56811f058470e4051811e0cbc157819e808b1a242df4029801203445a780f3023e0114004802900a20f1423881350e9e316a014c01b005204d66338c69016a31b208fc0f3008a002408f801b0be6001448d8c6718da04b4621411f969e03cc0228c6d18c6272462d847108f61d3c63340f3803a3192022cc4300120114045c017126a1a2c08f81a4808b00740048017126a0e0c1418045034a06f40df836f06da0d8c00286310c5613243028c5b028604d433e855b02a10116141837f008a002400b8935003a03440e281dd01e609140cd891501ce31bc0ab808b0d5e18cc304862b0c5a131436b846706d20dd4210814a81e700240ee81c5008a005c00e80d1035210cc6378633011731a42ed85dd1972254c65740458012022c02284f71325022e00b89350d16047c0db404580120074068801701e601140c1800503aa0dfc357808b0312115c55b408b850606dc0de808b0c0a21ca0c4c283001224d477383dd18de005c0e281dd082213e42ad89a302be18c4217836906ea052c29b8c691f46106c66141838012034400b80f3126a01843b1811f0506070c045836f0c8618c427b855b0822264a0bcc795001105c600d887309ee0a842e2415d80360962072cc4b18a200c4627405187ca0f9c6554045808a039447182dd08c20914028885a82b70774336823511fa1b3c0a9c4530345043e2a480730ba62294130810e829f062c0f94147926a332a09fc0131ae104f613b885e8277081423687110c0a0e4a095cc9301d6309a066c46f019903fe03a827912aa04ac21e87870659028e04c80a2815304fc4a08913089e005407f80a88257012432f82790426181c53c89048243076449a81bd0af2069a078c74d0091034e0ed85b7001a069c0f1830b04ee06ea026c66d00ea286c11a8acd0bb2081c069804d03b209040d140d3846a0f043ac40a380ea048432f8279087a181c051812a809f2b341f8860a806f01d4078803703de034a01bc27d00ea013c11c80370bb104e65de802716d504c63a785490cfa122c1d0815708dd044e46a8369022504ae03a8a7e82431614004411f83ae1a2c50c411d801628fc486865103da07bc2968535090d04660ee838d11f21b142914113857e1b0446a41119bd620e46f3410b84fe228409f849d072e)) (q (ReplayFast.packedGroup 6 0x19c2758b6100ce000400982a900171d1c00040078002004c25d82a8800300040118031003a00fc015800d0016001c6928ce91a42348c161895d01a634a405a8b68800f000400e803f00560034005801b000e28940388ceb1aba0be462240018062007401f800d001600040128cd51886335c17c8cd2804700fc015800d02b6077402080430002287436881a700460b5a021c02b001a00c401f85f319a500c6018800d0056077445a815b003a00fc0058cd51886335c1828cda808300ac006803f04f2016a018c01d007e00ac006800b0062161413c804100e20b0c04f8001024101066778ceb1aba0d5c6224031803a00fc015800d001600c40128f6d0082003401580b100fe21b400e803f0016335466b80470d2a029a018c02b0e9a007401f800b0082010c0188d2f189a12046994031873e00c407284851a79011e66a8cd708f63372021c8b71a5e219c5f440419a7234c45f688ab1a8900fe015874d001a00fc389802a807f00fc002800d0056005c010837f070209d4020809f01cd010601f8005001a09d4107802b033600fc002800d04ea084c1b181bc807f00ac75d80710056005c0068061048e1d0438980d10e66039c13a836300f900ae024800c8047015c3628a650b7d0066667800917f1003600e8d81004600340058d83005609fc4508ccf09ee00641dc83dd078a0f1c23884ff0c6223fc43c402b98be158c66740239afe00340058d830056317c45085cd063e085401f83e513920e941d384170876008c0cb8d8b0cba1a6a01fc02b18be01b402084f300862ebc00685cd0016360c1a386ff019610ec01f40438056317c036804109e6011c0218ba4808f00340158c5f00da010427988a10b9a0d0c04081151725010e006802b18be01b402084f30b9a08540c788c1032d0106006802b18be22842e6834304fe002c6c1804100862d94436886101062f8c238886680870104006802b18be09fc0058d83139225e423882cd1a1901060158c5f001a173410a800b1b06010401683e5074a1d741808022808300ac62f800d0b9a002c6c1804110c208ec5d78347176101060058d831a160f8c3ae8be28047002c6c184390082306c11a8022808308cc11d8e22807f08ec5a3402b8016360c0068305199e11f420c81b311d622dc217843b0a6e13fc270802b1586379c0048022805730ac0048de4801b362c006802b0016333c01ac00900b100ae00e800d011e002c6c18d8908f6333c09680591d0a106427f842f1f2a1b4c6c385f70d5e01dc307400d8016360c015874d001a393400d8135003630bc0058d8300da024401a82ab042a060472d400d8e9a00ac0068d7f00da002c6c1801b012200d415582151b0e06045fc400d801a1d34015800b1b06317c020800b1b06317c56e8adb175a393c613812b08f63a1441781b3083215ec28082690a7210d40bf8175017900363a6802b003a002c6c1800d10da031401f8c27083210fc6f084e91c9500fe4368c5f001a002c17c8d82805700740058d83014a10ec3ae8ef7083237a41f28d0f1766031403884f28017011c0058cce80230984054400b80ea004406b803f0016152433e804b113211bc2dd804e801701d400880d7008e3784005801d008e01d46f186a31725002e0088075007e011c279803d00ba056410a8075007e011c279805d0522004401e800b000e0d7c0f280430e3e02e40cd8011007e01d406b803d008e37840238075007e0044015801d01ae13cc02e83870e6e00f4088842f08da11c42638ee101b1017603a803f002200ac04c883f009e133c245805d06e6083a02ec03f008e01d4008802b107e10bc01e82150221013e00e8303020d00f603a84f301ae04dc0258130805713cc06b801d0b76170c2d9808502620332008c03d008e01d4008874d005613cc04e80091b16013c278811702360d2c3a282c71061013e023807500aa0a44027805d00ef0854560405d8e0e083a027c07500b900f603a874d005613cc04e800907de049c01e8237009e01764dd822d025d013e081804f042a0b6a02ac0750132112441f402b87de0074023802b00ee011c02a82150e9a0074050805c80ef011c02a821500ea09c400e803f085e362c41c8e4b1ca61a8c5d8405580120fbc03a820f00aa08dc3a24055818e2204067404b8b6216d42a38296807f00fc00e804b009f011c1e9404b8096011c04e808f0b9a127409d88a0809b1bec162403f842a01540238075007e1144107821104a6239430585570c663624310861f08e21acc3a78dec807f011c08f804b1b16013410a8055085e0e9400e803f0c320b2c027405580aa23ea01fc0750422114401f8186809f085403a8211063e1b2410781d10b9a02640fc826f0b76170c28780fd11ca013c30787110e9e10bc29b84dd09be1d141d283a90d360e2441583450cae1a1c32d87990fba243c2c084b300f5015603a81c704210136023811f1afd012e0238075046a037403b80550556083c00b801d0096032406f80891bc1011e024804d0146012433680b9008e024c02b80ba808f007402480f101a619b40238559017201d407c80d5024631bc63f80e3196a2f444e586a10bfa15742fd40e399022f2c6418b510a0e18d41f38c790bba07140ae4047809202c406a804680af076402b40d994be22dc61484411ca5035e00c88090b3a07f427b85d30a86) (q (ReplayFast.packedGroup 6 0x2e00180010265000e001800b000235aa005c0030002002c006803919a1003600584af0392000c000801d16fe3344365800917f600bc44788671b25002e0018049000235f2001c049000635a41ac80188007002c12e8003013a310c00483591791000e024806b001e0034004802700222dec5fb8d6d07ca1a8c1d2843b0005004625781c9053d00360068ccc801f21843658bdd06b23332006c63f095d002e005873b001600040d882eb1b39002e02480010c3635f2003c0ef0349000e6b88cd700120de2000c00d19be003c001800b000e11f40068001002610546d48867006a3022007c001004e003a003c007001a31ba003c06d000e13cc007c00d19bd001e003800d001e2e32006c003082a001c16580150022000400680271b550056000801305d6065c0d882c5042a094c02c831f158d00460038ac1042a0004165833f0016000c20a801507c20034009820f04a6016448f800b04a60024001801118e21b2c5c7401188fa06cc4758529149202fc433857b07be15440c28a3d118900360038003082a00545608215041e094c01680008017000400e800d073e002a006c01d001a34d40008007003a003400184151582005410a820f04a6247c69b400d8002001c00882cb067e001c00882cb00020074001841502823aac00a8daf17060034279843b0eba0ab463283dd1b62232408e8db2802b0004009817a802300746da400d803a2ffc0048162801733540138d9e800f000400980070016009c6b6400b80760002003c0010026027400a816104fe228400581130ef6001c0018be112663402005c00100260274003800b10c22d8c0008013002a001c00189791a05002e0008013002a000c06d800d0d4e002a006c0010026027400a81610b9a01b413f869304a20acc00180db003e2884070400b8002004c5b180078002004c04e801500da000c27980070016036c3538b7a801700040018013002a058404e827f1142044c03684f3000e002c5d589331689002e0008003002600540b0809d04fe2284089800707ca0e9421d816b1845001e00080130006105401a40038002004c003800d00060274085816080070034000802b004e000c031800d000200ac01380030022008c00080270026000c03a800b0fe62dbc59f8197024a089c5b8402b806200ac00680750002001c01f80370046002c5a58bc516aa2efc16584af032e2e5c0e282270e9e2f043fe8169178500de006802b007e00f400180231a5634945f382cb006e065c1138d26807b00ac01f800d00ea00c40158001000e318c01184af1ab2368c0e2874f007a1ff40b48da6807f334c0048d58806300340158075001601d4085800309e600040138b808057003403a8001000e1a8c36c802b0216000c279802f01662e6c5cf803f174500ae003800d00ea1b640178d5f0002001c006802b005e12bc0e280750d4602cc1ee85eb0bd219dc4cf87c300be2e845d182cb0c220bac1908670805f1d3c33e854908e210bc1e485a7075100ae006802b005e000c02a8cdf000e003403a800101660f741658ac1032a08540e28acd0bd6094c341891f029233da017c00d000206ac004802f05962b0410a85d9063e0132017c0091ac900ae003800d00ea1b646e38007001a000403a86d9158208545668253123e35240048e10801b003400088bb0362094c00088bb12b236fa011c4bb0001003609f8000800f001c00e8dac800f001c0008003004e0074006801500ea003c0b1874f0cfa152444b842f02820ea427184e10b2a12b42798b82802b0004009817c801b0004009801d1ade003406a8162801b00040018075003a13cc0068b82800f026408581630e9e1524245802f000e007400a800919a9005600e867d08de16ec18140078002004c085809d00ea007404c81f90eea059401b852700d21382001c02b1a9e000c669802b00620104018802b002a007400380011a6a008c5f94041803a34d44558d3e806300ac0018d2b005601d401880b30086010466e4043800e3362020c001005600c4670803f87ba1acc17585ef0cea18cc1df861c8063007469a402b803a33540018cd30002004c1548ac1042a00ac5668253005b247c670402b8002004c15482cb032a2b0414e83e1000e00ac0168d4514fa29ec69e8bf10eba284c433822307be14e429d83bf1aa20b94420402d9582085400082cb002600b402c8d4100e20bac434402d91562f72015c001002a001c011ccd916c2337466b886108f61b8c62140158002004c154800f800200360e484ae80070004001800f16e600346a8400f8006007469980071a8a003c177835b085e31545248d3d013600fa006c01311b60aa2001c00100260aa4006800f0006008a006c00d0002007400a802b005a0d6c177842f006200fe00080130356098c14880b706f500c6018808d1dee313a018c8c91a82082c697402b8002004c1548001073e0074015803103921eec4b3819480632ddc09c820b169900ae036802380021d1c5b040158002001c00982a9002a01b4275874716dd0056003801d1a6200ac628400d803a001c00a800d0162008c698802b85f202ac69c4023801a000400982a9015a008c1778e95013610bc27188c91a7e34ec41c806f03221eea011c001001a02c40298306801b000400982a9000e02b466c800d18de314c4b3806f09c6065474a8842801b) (ReplayFast.packedGroup 5 0xe800300260014003800b19aa04246d68009002e099c00c800d003a2ffc6cf843b126a005c000800f15da077450e8051065e093432088c91b65003e00e80d100c9003600180130016042400e800519aa002400b826700322ffc49a887309ee10bc4c980d11dce05345c1400b800e002c001800519ae003400b826718ce002460089350002364c00e8323142a36f41b081f7170a0a84075800f1b4221cc27b817108ae264c04581190822148c14188830b660bfc3b987a4801f00046c989d91b76022c1bf86af0402085404b400b801a001400780090006005c133801908fa001c008800b116e1a540688b8080170014003800d001e0024001801704ce004400c8015001611f44338da280172ff40058c02803300046308029015d005649a88eb036613fc29b852909c20f7427880448023005c133800901a205c42b18028801f00340028003001e334c00d826705f2310a007c00d0006003c66d8977068e337466c81dd0ffe0c14621400f8002334400680030646003c66e80d116c20f0c1f28471074a105c34e400f9dee10bc21d828b17b900360018013199e005c002801900f200046be8007018600346c4800f1afe021c19182f90402317c10a86cb0181003e0018013199e00346c48017000a006403c80011afa001c061843b0dfe361404383230c82077a006c0030026333c0028019000e030c09688ab1afd002e45b86ff068e11f40148700800f001c00280010006043c0398013003a33546678cd301a21a8c5b04007800a152400180170002043c0398013003a1d3c33e8471085e001c27f87710b2a204c2868525001616fc2f581ed1afe2df44e4810880170f240848d9f054a21141d240078cfa10bc3a78549002e0024039800109c2138c278858f0a22052c0a2831f0a4206a410a83a90402363a002c00502c6000c0058ccb0b9e00346ac83e30002355c00b83231aca080410a80071acd003600b801310e609c42ce84f7088a057c0cc80d11aa900160018ccb002e002c007827101ae0014006400f9ab2000c00581630026003c0028d5500420252007c0031996005c006c0131aaa1d8c6af400b9aba332c0b180030026000400b8d551aae002c6af8a1d0ec61f3c10a802518b611f40068d59060a3a6c4338d611ac605cc5fa400d802e21cc27b88630e460a62005c0030026355400b816300163564019812d0ac635941638d671ac6316c4e280f48017058c1f180011aae22dc37f810508e2105c6b183230d39000e0018d53000600046ab800300923554191800300b212ec478892d1c2238542608e87190e03b470c4003803a000c66a80090016000c00e82191add)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33952 : (runProg 6 (evenMask 217) (s33952,get4 s33952 0) p33952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h53 h61 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u89 := (R u25 Z1254 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s33952 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5269,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z5972 u13 13),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1854,(R (R Z6924 u11 11) u75 75),Z1854,Z1854⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7448 u13 13),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z267,Z5436,Z267,Z267⟩,⟨Z1191,(R (R Z6224 u10 10) u122 122),Z1191,Z1191⟩,⟨Z1993,(R Z7077 u13 13),Z1993,Z1993⟩,⟨Z3078,Z7808,Z3078,Z3078⟩⟩,⟨⟨Z405,Z5624,Z405,Z405⟩,⟨(R u32 Z1425 32),(R Z6488 u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2197,(R Z7209 u10 10),Z2197,Z2197⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5767,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),(R (R Z6769 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R (R Z7323 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5336,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R Z6036 u10 10),Z1108,Z1108⟩,⟨Z1901,Z6951,Z1901,Z1901⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7495,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z292,Z5479,Z292,Z292⟩,⟨(R u32 Z1216 32),(R (R Z6274 u11 11) u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z7112,Z2021,Z2021⟩,(R u61 Z3163 61)⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5661,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u61 (R u25 Z1473 25) 61),Z6612,(R u61 (R u25 Z1473 25) 61),(R u61 (R u25 Z1473 25) 61)⟩,⟨(R u48 Z2261 48),(R Z7248 u10 10),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3615⟩,⟨⟨(R Z930 u81 81),Z5805,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1723,(R (R Z6790 u13 13) u122 122),Z1723,Z1723⟩,⟨(R u48 Z2456 48),(R (R Z7354 u11 11) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4848⟩⟩,⟨⟨⟨Z174,Z5376,Z174,Z174⟩,⟨Z1138,(R Z6104 u10 10),Z1138,Z1138⟩,⟨Z1943,Z7022,Z1943,Z1943⟩,⟨Z2867,Z7540,Z2867,Z2867⟩⟩,⟨⟨Z329,Z5530,Z329,Z329⟩,⟨(R u25 (R u9 Z1260 9) 25),(R (R Z6344 u13 13) u123 123),(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u48 Z2048 48),(R Z7149 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z664,Z5702,Z664,Z664⟩,⟨(R u96 Z1546 96),(R (R Z6715 u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2328 105),(R (R Z7270 u10 10) u123 123),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3722⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5836,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6843,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),(R (R (R Z7375 u11 11) u75 75) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4919⟩⟩,⟨⟨⟨Z193,Z5413,Z193,Z193⟩,⟨Z1163,Z6156,Z1163,Z1163⟩,⟨Z1969,(R (R Z7056 u11 11) u75 75),Z1969,Z1969⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7650 u123 123),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z349,Z5563,Z349,Z349⟩,⟨(R u25 Z1362 25),Z6416,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R (R (R (R Z7186 u10 10) u11 11) u75 75) u123 123),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3393⟩,⟨⟨Z720,Z5743,Z720,Z720⟩,⟨(R u32 Z1581 32),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7302 u11 11) u13 13) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3831⟩,⟨⟨Z1024,Z5867,Z1024,Z1024⟩,⟨Z1820,(R Z6903 u10 10),Z1820,Z1820⟩,⟨Z2672,(R Z7413 u13 13),Z2672,Z2672⟩,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5309,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5992,Z1076,Z1076⟩,⟨Z1859,(R (R (R Z6929 u11 11) u75 75) u122 122),Z1859,Z1859⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7456 u13 13),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z275,Z5440,Z275,Z275⟩,⟨Z1195,(R (R Z6244 u11 11) u75 75),Z1195,Z1195⟩,⟨Z2004,Z7082,Z2004,Z2004⟩,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z499,Z5630,Z499,Z499⟩,⟨(R u32 Z1432 32),Z6552,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2217 105),(R Z7218 u10 10),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3464⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5779,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),(R (R Z6774 u11 11) u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),(R (R Z7328 u11 11) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5355,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,Z6052,Z1121,Z1121⟩,⟨(R (R Z1920 u97 97) u117 117),Z6962,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7502,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z296,Z5487,Z296,Z296⟩,⟨(R u96 Z1229 96),(R (R (R Z6288 u11 11) u75 75) u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R Z7116 u123 123),Z2025,Z2025⟩,Z3204⟩,⟨⟨Z606,Z5671,Z606,Z606⟩,⟨(R Z1513 u89 89),Z6656,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2275 112),(R Z7253 u10 10),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3619⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5814,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6798,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2463 48),(R (R (R Z7359 u11 11) u75 75) u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z4860⟩⟩,⟨⟨⟨Z179,Z5380,Z179,Z179⟩,⟨Z1143,(R Z6112 u13 13),Z1143,Z1143⟩,⟨Z1954,(R Z7041 u10 10),Z1954,Z1954⟩,⟨Z2873,(R Z7544 u123 123),Z2873,Z2873⟩⟩,⟨⟨Z333,Z5539,Z333,Z333⟩,⟨(R u25 Z1312 25),Z6368,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2064 112),(R Z7165 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z669 u73 73),Z5707,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1556 96),Z6719,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2339 105),(R (R Z7281 u10 10) u123 123),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3758⟩,⟨⟨Z992,Z5847,Z992,Z992⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6885 u11 11) u75 75),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2484 112),(R (R (R Z7386 u11 11) u75 75) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5001⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5417,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R (R (R Z6172 u10 10) u11 11) u75 75),Z1168,Z1168⟩,⟨Z1973,(R (R Z7062 u11 11) u75 75),Z1973,Z1973⟩,⟨Z3006,Z7656,Z3006,Z3006⟩⟩,⟨⟨Z353,Z5574,Z353,Z353⟩,⟨(R u25 Z1373 25),Z6436,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R (R Z2158 u10 10) u41 41),(R (R Z7192 u10 10) u13 13),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,Z3399⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5747,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1602 96),(R Z6754 u10 10),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R (R Z7307 u11 11) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3860⟩,⟨⟨Z1029,Z5872,Z1029,Z1029⟩,⟨Z1832,(R Z6908 u10 10),Z1832,Z1832⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7419 u13 13),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5314,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z6006,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1869,(R Z6936 u13 13),Z1869,Z1869⟩,⟨(R Z2786 u114 114),(R (R Z7477 u13 13) u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z282,Z5455,Z282,Z282⟩,⟨Z1199,(R (R Z6254 u11 11) u75 75),Z1199,Z1199⟩,⟨Z2010,(R Z7092 u122 122),Z2010,Z2010⟩,(R u61 Z3109 61)⟩,⟨⟨Z504,Z5649,Z504,Z504⟩,⟨(R u96 Z1446 96),Z6572,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z7228 u10 10),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3510⟩,⟨⟨Z894,Z5784,Z894,Z894⟩,⟨(R u96 Z1652 96),(R Z6779 u13 13),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R (R Z7334 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4812⟩⟩,⟨⟨⟨Z159,Z5363,Z159,Z159⟩,⟨Z1126,Z6064,Z1126,Z1126⟩,⟨Z1925,Z6973,Z1925,Z1925⟩,⟨(R (R Z2839 u115 115) u117 117),Z7522,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z300,Z5506,Z300,Z300⟩,⟨(R u96 Z1238 96),(R Z6316 u13 13),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z7137,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3211⟩,⟨⟨Z617,Z5683,Z617,Z617⟩,⟨(R (R Z1517 u89 89) u125 125),Z6676,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨(R u112 Z2285 112),(R Z7259 u10 10),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3660⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5821,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1756,Z6813,Z1756,Z1756⟩,⟨(R u112 Z2472 112),(R (R Z7365 u11 11) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4882⟩⟩,⟨⟨⟨Z185,Z5393,Z185,Z185⟩,⟨Z1147,Z6124,Z1147,Z1147⟩,⟨Z1958,(R Z7047 u10 10),Z1958,Z1958⟩,⟨Z2890,Z7597,Z2890,Z2890⟩⟩,⟨⟨Z341,Z5547,Z341,Z341⟩,⟨Z1347,Z6388,Z1347,Z1347⟩,⟨(R u112 Z2071 112),(R (R (R Z7176 u10 10) u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5715,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1560 96),(R Z6733 u13 13),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R (R Z7288 u10 10) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3762⟩,⟨⟨Z1005,Z5857,Z1005,Z1005⟩,⟨Z1809,Z6892,Z1809,Z1809⟩,⟨Z2645,(R (R (R Z7392 u11 11) u75 75) u122 122),Z2645,Z2645⟩,Z5053⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5427,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1180,(R Z6194 u10 10),Z1180,Z1180⟩,⟨Z1977,(R (R (R Z7066 u11 11) u75 75) u123 123),Z1977,Z1977⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7663,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z379,Z5583,Z379,Z379⟩,⟨(R (R Z1408 u89 89) u123 123),Z6459,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u105 Z2166 105),(R (R Z7197 u10 10) u13 13),(R u105 Z2166 105),(R u105 Z2166 105)⟩,Z3436⟩,⟨⟨Z766,Z5751,Z766,Z766⟩,⟨(R u96 Z1606 96),(R Z6759 u10 10),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R (R Z7312 u11 11) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3874⟩,⟨⟨Z1036,Z5934,Z1036,Z1036⟩,⟨Z1844,(R Z6913 u10 10),Z1844,Z1844⟩,⟨Z2734,(R Z7425 u13 13),Z2734,Z2734⟩,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5330,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,(R Z6020 u122 122),Z1100,Z1100⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6943 u13 13) u122 122),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2797,(R (R Z7484 u13 13) u123 123),Z2797,Z2797⟩⟩,⟨⟨Z286,Z5464,Z286,Z286⟩,⟨(R u32 Z1209 32),(R (R Z6269 u11 11) u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,Z7102,Z2017,Z2017⟩,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R Z508 u73 73),Z5657,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1456 96),Z6588,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),(R Z7233 u10 10),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3528⟩,⟨⟨(R (R (R Z909 u2 2) u50 50) u146 146),Z5788,(R (R (R Z909 u2 2) u50 50) u146 146),(R (R (R Z909 u2 2) u50 50) u146 146)⟩,⟨(R u96 Z1656 96),(R Z6784 u13 13),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R (R Z7339 u11 11) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4835⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5371,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1130,Z6088,Z1130,Z1130⟩,⟨Z1930,Z7010,Z1930,Z1930⟩,⟨Z2862,Z7534,Z2862,Z2862⟩⟩,⟨⟨Z320,Z5524,Z320,Z320⟩,⟨(R u96 Z1245 96),(R Z6333 u13 13),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),(R Z7143 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u61 Z3225 61)⟩,⟨⟨Z653,Z5697,Z653,Z653⟩,⟨(R u32 Z1532 32),(R Z6696 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u61 Z2303 61),(R Z7266 u10 10),(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3710⟩,⟨⟨Z979,Z5832,Z979,Z979⟩,⟨(R (R Z1762 u97 97) u114 114),Z6821,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),(R (R Z7371 u11 11) u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4902⟩⟩,⟨⟨⟨Z189,Z5405,Z189,Z189⟩,⟨Z1154,Z6140,Z1154,Z1154⟩,⟨Z1963,(R (R Z7051 u10 10) u123 123),Z1963,Z1963⟩,⟨Z2959,Z7618,Z2959,Z2959⟩⟩,⟨⟨Z345,Z5553,Z345,Z345⟩,⟨(R (R Z1357 u89 89) u122 122),Z6404,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u105 Z2110 105),(R (R (R Z7182 u10 10) u11 11) u75 75),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3333⟩,⟨⟨Z706,Z5723,Z706,Z706⟩,⟨(R u32 Z1576 32),Z6740,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7297 u11 11) u13 13) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3827⟩,⟨⟨Z1017,Z5863,Z1017,Z1017⟩,⟨(R (R Z1815 u97 97) u115 115),Z6897,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7402 u13 13),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5089⟩⟩,⟨⟨⟨Z247,Z5432,Z247,Z247⟩,⟨Z1187,(R Z6216 u10 10),Z1187,Z1187⟩,⟨Z1988,(R Z7072 u13 13),Z1988,Z1988⟩,⟨Z3054,Z7770,Z3054,Z3054⟩⟩,⟨⟨Z400,Z5607,Z400,Z400⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),Z6472,(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,⟨Z2177,(R Z7202 u10 10),Z2177,Z2177⟩,Z3452⟩,⟨⟨(R Z773 u75 75),Z5759,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1634 32),(R (R (R Z6764 u11 11) u13 13) u75 75),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2401,(R (R (R Z7317 u11 11) u75 75) u122 122),Z2401,Z2401⟩,Z3880⟩,⟨⟨Z1042,(R Z5963 u10 10),Z1042,Z1042⟩,⟨Z1848,(R (R Z6919 u11 11) u75 75),Z1848,Z1848⟩,⟨Z2754,(R (R Z7431 u13 13) u122 122),Z2754,Z2754⟩,Z5225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5274,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5976,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1856,(R (R Z6926 u11 11) u75 75),Z1856,Z1856⟩,⟨Z2774,(R Z7449 u13 13),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5437,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1192,(R (R Z6228 u10 10) u123 123),Z1192,Z1192⟩,⟨Z1995,(R Z7078 u13 13),Z1995,Z1995⟩,Z3098⟩,⟨⟨Z496,Z5625,Z496,Z496⟩,⟨(R u32 Z1426 32),Z6536,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2206,(R Z7210 u10 10),Z2206,Z2206⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5773,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),(R (R Z6770 u11 11) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R (R Z7324 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5337,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,(R (R Z6038 u11 11) u75 75),Z1112,Z1112⟩,⟨Z1906,Z6953,Z1906,Z1906⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7496,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z293,Z5480,Z293,Z293⟩,⟨(R u32 Z1218 32),(R (R Z6276 u11 11) u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,Z7113,Z2022,Z2022⟩,(R u61 Z3165 61)⟩,⟨⟨(R Z590 u11 11),Z5662,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u61 (R u25 Z1484 25) 61),Z6616,(R u61 (R u25 Z1484 25) 61),(R u61 (R u25 Z1484 25) 61)⟩,⟨(R u112 Z2269 112),(R Z7249 u10 10),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3616⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5810,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z6791 u13 13) u123 123),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2459 48),(R (R Z7356 u11 11) u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z4850⟩⟩,⟨⟨⟨Z175,Z5377,Z175,Z175⟩,⟨Z1139,(R (R Z6106 u11 11) u75 75),Z1139,Z1139⟩,⟨Z1950,(R (R (R Z7037 u10 10) u11 11) u75 75),Z1950,Z1950⟩,⟨Z2869,Z7541,Z2869,Z2869⟩⟩,⟨⟨Z330,Z5531,Z330,Z330⟩,⟨(R u25 (R u9 Z1266 9) 25),Z6352,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u48 Z2050 48),(R Z7150 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3261 u125 125)⟩,⟨⟨(R Z665 u73 73),Z5704,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1547 96),(R Z6716 u13 13),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2332 105),(R Z7278 u10 10),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3724⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5837,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6844,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2481 112),(R (R Z7383 u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4920⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5414,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R Z6160 u122 122),Z1164,Z1164⟩,⟨Z1970,(R (R Z7058 u11 11) u75 75),Z1970,Z1970⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7652,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z350,Z5564,Z350,Z350⟩,⟨(R u25 Z1364 25),Z6420,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨Z2136,(R (R Z7188 u10 10) u13 13),Z2136,Z2136⟩,Z3394⟩,⟨⟨Z721,Z5744,Z721,Z721⟩,⟨(R u96 Z1599 96),(R Z6750 u10 10),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7303 u11 11) u13 13) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3832⟩,⟨⟨Z1025,Z5869,Z1025,Z1025⟩,⟨Z1821,(R Z6904 u10 10),Z1821,Z1821⟩,⟨Z2673,(R Z7414 u13 13),Z2673,Z2673⟩,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5311,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1089 u81 81),Z5994,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1860,(R (R (R Z6930 u11 11) u75 75) u123 123),Z1860,Z1860⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7457 u13 13),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z276,Z5441,Z276,Z276⟩,⟨Z1196,(R (R Z6245 u11 11) u75 75),Z1196,Z1196⟩,⟨Z2006,Z7083,Z2006,Z2006⟩,(R Z3103 u123 123)⟩,⟨⟨Z500,Z5631,Z500,Z500⟩,⟨(R u96 Z1440 96),Z6556,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2226 105),(R Z7221 u10 10),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5780,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),(R (R Z6775 u11 11) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7329 u11 11) u75 75) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4793⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5359,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1122,Z6056,Z1122,Z1122⟩,⟨(R (R Z1922 u97 97) u117 117),Z6965,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7503,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z297,Z5501,Z297,Z297⟩,⟨(R u96 Z1232 96),(R Z6304 u13 13),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2027,Z7131,Z2027,Z2027⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z612 u75 75),Z5678,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R (R Z1514 u89 89) u125 125),Z6660,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u112 Z2279 112),(R (R Z7254 u10 10) u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3620⟩,⟨⟨Z936,Z5815,Z936,Z936⟩,⟨Z1749,Z6800,Z1749,Z1749⟩,⟨(R u48 Z2465 48),(R (R (R Z7360 u11 11) u75 75) u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4865⟩⟩,⟨⟨⟨Z180,Z5381,Z180,Z180⟩,⟨Z1144,Z6116,Z1144,Z1144⟩,⟨Z1955,(R Z7043 u10 10),Z1955,Z1955⟩,⟨Z2878,Z7592,Z2878,Z2878⟩⟩,⟨⟨Z334,Z5540,Z334,Z334⟩,⟨(R u25 Z1316 25),Z6372,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2065 112),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z670 u73 73),Z5712,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1557 96),Z6721,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2345 u125 125),(R Z7283 u10 10),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3759⟩,⟨⟨Z993,Z5849,Z993,Z993⟩,⟨Z1796,(R Z6886 u13 13),Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R Z7388 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5020⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5418,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1175,(R (R Z6174 u10 10) u13 13),Z1175,Z1175⟩,⟨Z1974,(R (R Z7063 u11 11) u75 75),Z1974,Z1974⟩,⟨Z3009,(R Z7658 u123 123),Z3009,Z3009⟩⟩,⟨⟨Z354,Z5576,Z354,Z354⟩,⟨(R u25 Z1375 25),(R Z6440 u122 122),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R Z7193 u10 10) u13 13),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3432⟩,⟨⟨(R Z748 u13 13),Z5748,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1603 96),(R Z6755 u10 10),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R (R Z7308 u11 11) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3861⟩,⟨⟨Z1030,Z5882,Z1030,Z1030⟩,⟨Z1833,(R Z6909 u10 10),Z1833,Z1833⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7420 u13 13) u122 122),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5323,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z6008,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1870,(R Z6937 u13 13),Z1870,Z1870⟩,⟨Z2787,(R Z7479 u13 13),Z2787,Z2787⟩⟩,⟨⟨Z283,Z5459,Z283,Z283⟩,⟨Z1200,(R (R Z6260 u11 11) u75 75),Z1200,Z1200⟩,⟨Z2014,Z7097,Z2014,Z2014⟩,(R u61 Z3115 61)⟩,⟨⟨Z505,Z5651,Z505,Z505⟩,⟨(R u96 Z1450 96),Z6578,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z7229 u10 10),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3512⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5785,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1653 96),(R Z6780 u13 13),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R (R Z7335 u11 11) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4816⟩⟩,⟨⟨⟨Z160,Z5368,Z160,Z160⟩,⟨Z1127,Z6068,Z1127,Z1127⟩,⟨Z1927,Z6974,Z1927,Z1927⟩,⟨Z2840,Z7523,Z2840,Z2840⟩⟩,⟨⟨Z308,Z5507,Z308,Z308⟩,⟨(R u96 Z1241 96),(R Z6320 u13 13),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z7139,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u61 Z3222 61)⟩,⟨⟨Z646,Z5684,Z646,Z646⟩,⟨(R (R Z1518 u89 89) u125 125),(R Z6680 u122 122),(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨(R u112 Z2286 112),(R Z7261 u10 10),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3677⟩,⟨⟨Z967,Z5825,Z967,Z967⟩,⟨(R (R Z1759 u97 97) u114 114),Z6814,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R (R Z7366 u11 11) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4888⟩⟩,⟨⟨⟨Z186,Z5394,Z186,Z186⟩,⟨Z1148,Z6130,Z1148,Z1148⟩,⟨Z1959,(R Z7048 u10 10),Z1959,Z1959⟩,⟨Z2891,Z7600,Z2891,Z2891⟩⟩,⟨⟨Z342,Z5548,Z342,Z342⟩,⟨Z1350,(R Z6392 u122 122),Z1350,Z1350⟩,⟨(R u112 Z2073 112),(R (R (R Z7178 u10 10) u11 11) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z697 u10 10),Z5716,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1561 96),Z6736,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7293 u11 11) u13 13) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3763⟩,⟨⟨Z1014,Z5860,Z1014,Z1014⟩,⟨(R (R Z1812 u97 97) u115 115),Z6893,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2646,(R (R (R Z7393 u11 11) u75 75) u123 123),Z2646,Z2646⟩,Z5055⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5429,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z6200 u10 10),Z1181,Z1181⟩,⟨Z1978,(R Z7068 u13 13),Z1978,Z1978⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7664 u122 122),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z380,Z5585,Z380,Z380⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),Z6460,(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨(R u105 Z2167 105),(R (R Z7198 u10 10) u13 13),(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3437⟩,⟨⟨Z770,Z5752,Z770,Z770⟩,⟨(R u96 Z1607 96),(R Z6760 u10 10),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R (R Z7314 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3875⟩,⟨⟨Z1037,(R Z5942 u122 122),Z1037,Z1037⟩,⟨Z1845,(R (R Z6914 u10 10) u122 122),Z1845,Z1845⟩,⟨Z2748,(R Z7428 u13 13),Z2748,Z2748⟩,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5331,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R Z6024 u123 123),Z1101,Z1101⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6946,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2807,Z7491,Z2807,Z2807⟩⟩,⟨⟨Z287,Z5473,Z287,Z287⟩,⟨(R u32 Z1210 32),(R (R Z6270 u11 11) u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z7103,Z2018,Z2018⟩,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R Z509 u73 73),Z5658,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1457 96),(R Z6592 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z7234 u10 10),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3533⟩,⟨⟨Z920,Z5792,Z920,Z920⟩,⟨(R u96 Z1657 96),(R Z6787 u13 13),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7340 u11 11) u75 75) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4837⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5372,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1131,(R Z6092 u122 122),Z1131,Z1131⟩,⟨Z1931,Z7011,Z1931,Z1931⟩,⟨Z2864,Z7535,Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5526,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1247 96),(R Z6335 u13 13),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z7146,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3236⟩,⟨⟨Z654,Z5699,Z654,Z654⟩,⟨(R u32 Z1533 32),(R (R Z6704 u122 122) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u61 Z2309 61),(R Z7267 u10 10),(R u61 Z2309 61),(R u61 Z2309 61)⟩,Z3715⟩,⟨⟨(R Z983 u81 81),Z5833,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6825,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z7372 u11 11) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4903⟩⟩,⟨⟨⟨Z190,Z5409,Z190,Z190⟩,⟨Z1159,Z6146,Z1159,Z1159⟩,⟨Z1966,(R (R (R Z7053 u11 11) u13 13) u75 75),Z1966,Z1966⟩,⟨Z2962,Z7623,Z2962,Z2962⟩⟩,⟨⟨Z346,Z5557,Z346,Z346⟩,⟨(R (R Z1358 u89 89) u122 122),Z6409,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u121 (R u105 Z2112 105) 121),(R (R (R Z7183 u10 10) u11 11) u75 75),(R u121 (R u105 Z2112 105) 121),(R u121 (R u105 Z2112 105) 121)⟩,Z3335⟩,⟨⟨Z714,Z5724,Z714,Z714⟩,⟨(R u32 Z1577 32),Z6742,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7298 u11 11) u13 13) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3828⟩,⟨⟨Z1018,Z5864,Z1018,Z1018⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6898 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7406 u13 13),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5101⟩⟩,⟨⟨⟨Z261,Z5433,Z261,Z261⟩,⟨Z1188,(R Z6217 u10 10),Z1188,Z1188⟩,⟨Z1989,(R Z7073 u13 13),Z1989,Z1989⟩,⟨Z3066,Z7783,Z3066,Z3066⟩⟩,⟨⟨Z401,Z5608,Z401,Z401⟩,⟨(R u32 Z1418 32),Z6476,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2180,(R Z7203 u10 10),Z2180,Z2180⟩,Z3454⟩,⟨⟨Z774,Z5760,Z774,Z774⟩,⟨(R u32 Z1640 32),(R (R Z6765 u11 11) u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7318 u11 11) u75 75) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3881⟩,⟨⟨Z1044,(R Z5964 u10 10),Z1044,Z1044⟩,⟨Z1850,(R (R Z6920 u11 11) u75 75),Z1850,Z1850⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7432 u13 13) u123 123),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z5231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5276,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z5980,Z1070,Z1070⟩,⟨Z1857,(R (R Z6927 u11 11) u75 75),Z1857,Z1857⟩,⟨Z2776,(R (R Z7451 u13 13) u123 123),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5438,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1193,(R (R (R Z6234 u11 11) u13 13) u75 75),Z1193,Z1193⟩,⟨Z1996,(R (R Z7079 u13 13) u122 122),Z1996,Z1996⟩,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z497,Z5628,Z497,Z497⟩,⟨(R u32 Z1430 32),Z6540,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z7212 u10 10) u122 122),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5775,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),(R (R Z6771 u11 11) u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R (R Z7326 u11 11) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5339,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R Z6044 u13 13),Z1113,Z1113⟩,⟨(R (R Z1918 u97 97) u117 117),Z6954,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2823,(R Z7498 u122 122),Z2823,Z2823⟩⟩,⟨⟨Z294,Z5484,Z294,Z294⟩,⟨(R u32 Z1219 32),(R (R Z6280 u11 11) u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,Z7114,Z2023,Z2023⟩,Z3176⟩,⟨⟨(R Z591 u10 10),Z5668,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1500,(R Z6620 u122 122),Z1500,Z1500⟩,⟨(R u112 Z2273 112),(R Z7251 u10 10),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3617⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5812,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6793,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2461 48),(R (R Z7357 u11 11) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4856⟩⟩,⟨⟨⟨Z176,Z5378,Z176,Z176⟩,⟨Z1140,(R (R Z6108 u11 11) u75 75),Z1140,Z1140⟩,⟨Z1951,(R (R Z7038 u10 10) u13 13),Z1951,Z1951⟩,⟨Z2870,Z7542,Z2870,Z2870⟩⟩,⟨⟨Z331,Z5534,Z331,Z331⟩,⟨(R (R (R u25 (R Z1276 u17 17) 25) u57 57) u153 153),Z6356,(R (R (R u25 (R Z1276 u17 17) 25) u57 57) u153 153),(R (R (R u25 (R Z1276 u17 17) 25) u57 57) u153 153)⟩,⟨(R u112 Z2058 112),Z7158,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3264⟩,⟨⟨(R Z666 u73 73),Z5705,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1548 96),Z6717,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2334 105),(R Z7279 u10 10),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3733⟩,⟨⟨Z989,Z5842,Z989,Z989⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6845 u122 122),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2482 112),(R (R Z7384 u11 11) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4942⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5415,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,(R Z6164 u123 123),Z1165,Z1165⟩,⟨Z1971,(R (R Z7059 u11 11) u75 75),Z1971,Z1971⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7654,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z351,Z5565,Z351,Z351⟩,⟨Z1369,Z6428,Z1369,Z1369⟩,⟨Z2150,(R (R Z7189 u10 10) u13 13),Z2150,Z2150⟩,Z3395⟩,⟨⟨Z723,Z5745,Z723,Z723⟩,⟨(R u96 Z1600 96),(R Z6751 u10 10),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R (R (R (R Z7304 u11 11) u13 13) u75 75) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3858⟩,⟨⟨Z1027,Z5870,Z1027,Z1027⟩,⟨Z1822,(R Z6905 u10 10),Z1822,Z1822⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7417 u13 13),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5312,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5996,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1865,(R Z6932 u13 13),Z1865,Z1865⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7458 u13 13) u122 122),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z277,Z5442,Z277,Z277⟩,⟨Z1197,(R (R Z6246 u11 11) u75 75),Z1197,Z1197⟩,⟨Z2007,Z7087,Z2007,Z2007⟩,(R Z3104 u122 122)⟩,⟨⟨Z501,Z5637,Z501,Z501⟩,⟨(R u96 Z1444 96),(R Z6560 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z7222 u10 10),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5781,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),(R (R (R Z6776 u11 11) u75 75) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7330 u11 11) u75 75) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4800⟩⟩,⟨⟨⟨Z141,Z5360,Z141,Z141⟩,⟨Z1124,Z6062,Z1124,Z1124⟩,⟨(R (R Z1923 u97 97) u117 117),Z6966,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7504,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z298,Z5503,Z298,Z298⟩,⟨(R u96 Z1235 96),(R Z6312 u13 13),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2028,Z7132,Z2028,Z2028⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z614 u75 75),Z5679,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z6664 u122 122),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2280 112),(R (R Z7255 u10 10) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3656⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5816,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1751,Z6808,Z1751,Z1751⟩,⟨(R u48 Z2466 48),(R (R Z7362 u11 11) u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4867⟩⟩,⟨⟨⟨Z183,Z5389,Z183,Z183⟩,⟨Z1145,Z6118,Z1145,Z1145⟩,⟨Z1956,(R Z7044 u10 10),Z1956,Z1956⟩,⟨Z2887,Z7593,Z2887,Z2887⟩⟩,⟨⟨Z335,Z5541,Z335,Z335⟩,⟨Z1322,Z6380,Z1322,Z1322⟩,⟨(R u112 Z2067 112),(R (R (R Z7174 u10 10) u11 11) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z671,Z5713,Z671,Z671⟩,⟨(R u96 Z1558 96),(R Z6731 u10 10),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,(R (R Z7285 u10 10) u123 123),Z2348,Z2348⟩,Z3760⟩,⟨⟨Z997,Z5851,Z997,Z997⟩,⟨Z1798,Z6887,Z1798,Z1798⟩,⟨(R u112 Z2487 112),(R (R (R Z7389 u11 11) u75 75) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5028⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5422,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,(R Z6186 u10 10),Z1177,Z1177⟩,⟨Z1975,(R (R Z7064 u11 11) u75 75),Z1975,Z1975⟩,⟨Z3018,Z7661,Z3018,Z3018⟩⟩,⟨⟨Z377,Z5581,Z377,Z377⟩,⟨Z1378,(R Z6444 u123 123),Z1378,Z1378⟩,⟨(R Z2162 u10 10),(R (R Z7194 u10 10) u13 13),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3433⟩,⟨⟨Z764,Z5749,Z764,Z764⟩,⟨(R u96 Z1604 96),(R Z6756 u10 10),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R (R Z7310 u11 11) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3862⟩,⟨⟨Z1031,Z5906,Z1031,Z1031⟩,⟨Z1834,(R Z6911 u10 10),Z1834,Z1834⟩,⟨(R Z2679 u115 115),(R (R Z7421 u13 13) u123 123),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5324,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z6012,Z1095,Z1095⟩,⟨Z1871,(R Z6941 u13 13),Z1871,Z1871⟩,⟨Z2795,(R (R Z7481 u13 13) u123 123),Z2795,Z2795⟩⟩,⟨⟨Z284,Z5462,Z284,Z284⟩,⟨(R u32 Z1203 32),(R (R Z6262 u11 11) u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2015,Z7098,Z2015,Z2015⟩,(R u61 Z3121 61)⟩,⟨⟨(R Z506 u73 73),Z5652,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1451 96),Z6580,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z7230 u10 10),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3514⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5786,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1654 96),(R Z6781 u13 13),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R (R Z7337 u11 11) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4822⟩⟩,⟨⟨⟨Z161,Z5369,Z161,Z161⟩,⟨Z1128,Z6080,Z1128,Z1128⟩,⟨Z1928,Z6978,Z1928,Z1928⟩,⟨Z2841,Z7531,Z2841,Z2841⟩⟩,⟨⟨Z309,Z5508,Z309,Z309⟩,⟨(R u96 Z1242 96),(R Z6328 u13 13),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z7140,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u61 Z3223 61)⟩,⟨⟨Z648,Z5686,Z648,Z648⟩,⟨Z1519,(R Z6684 u123 123),Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R (R Z7262 u10 10) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3680⟩,⟨⟨Z968,Z5827,Z968,Z968⟩,⟨(R Z1760 u97 97),(R Z6815 u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2474 112),(R (R (R Z7367 u11 11) u75 75) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4899⟩⟩,⟨⟨⟨Z187,Z5396,Z187,Z187⟩,⟨Z1149,Z6132,Z1149,Z1149⟩,⟨Z1960,(R Z7049 u10 10),Z1960,Z1960⟩,⟨Z2892,Z7601,Z2892,Z2892⟩⟩,⟨⟨Z343,Z5550,Z343,Z343⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z6396 u123 123),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2074 112),(R (R (R Z7179 u10 10) u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z702,Z5720,Z702,Z702⟩,⟨(R u32 Z1573 32),Z6738,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7294 u11 11) u13 13) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3764⟩,⟨⟨Z1015,Z5861,Z1015,Z1015⟩,⟨(R Z1813 u97 97),Z6895,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2647,(R (R (R (R Z7395 u11 11) u75 75) u122 122) u123 123),Z2647,Z2647⟩,Z5056⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5430,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,(R Z6204 u10 10),Z1185,Z1185⟩,⟨Z1981,(R Z7069 u13 13),Z1981,Z1981⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7735,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z383,Z5586,Z383,Z383⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),Z6463,(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,⟨(R u105 Z2169 105),(R (R (R Z7199 u10 10) u13 13) u122 122),(R u105 Z2169 105),(R u105 Z2169 105)⟩,Z3439⟩,⟨⟨(R Z771 u75 75),Z5757,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1608 96),(R (R Z6761 u10 10) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R (R Z7315 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3876⟩,⟨⟨Z1040,Z5958,Z1040,Z1040⟩,⟨Z1846,(R (R (R Z6917 u11 11) u13 13) u75 75),Z1846,Z1846⟩,⟨Z2749,(R Z7429 u13 13),Z2749,Z2749⟩,Z5202⟩⟩⟩,⟨⟨⟨⟨Z87,Z5332,Z87,Z87⟩,⟨Z1102,Z6032,Z1102,Z1102⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6947,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7492,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z288,Z5476,Z288,Z288⟩,⟨(R u32 Z1212 32),(R (R Z6271 u11 11) u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,Z7109,Z2019,Z2019⟩,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R Z510 u73 73),Z5659,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1458 96),(R Z6596 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R (R Z7235 u10 10) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3564⟩,⟨⟨Z921,Z5794,Z921,Z921⟩,⟨(R u96 Z1658 96),(R Z6788 u13 13),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7341 u11 11) u75 75) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4838⟩⟩,⟨⟨⟨Z172,Z5373,Z172,Z172⟩,⟨Z1133,(R Z6095 u123 123),Z1133,Z1133⟩,⟨Z1932,Z7012,Z1932,Z1932⟩,⟨Z2865,(R Z7536 u122 122),Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5527,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u25 Z1255 25),(R Z6336 u13 13),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2045 48),Z7147,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3257⟩,⟨⟨Z659,Z5700,Z659,Z659⟩,⟨(R u32 Z1534 32),Z6713,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2317 u13 13) u41 41),(R Z7268 u10 10),(R (R Z2317 u13 13) u41 41),(R (R Z2317 u13 13) u41 41)⟩,Z3716⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5834,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1765,Z6839,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R (R Z7373 u11 11) u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4910⟩⟩,⟨⟨⟨Z191,Z5410,Z191,Z191⟩,⟨Z1160,Z6148,Z1160,Z1160⟩,⟨Z1967,(R (R Z7054 u11 11) u75 75),Z1967,Z1967⟩,⟨Z2965,Z7643,Z2965,Z2965⟩⟩,⟨⟨Z347,Z5561,Z347,Z347⟩,⟨(R Z1359 u122 122),Z6411,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u121 (R u105 Z2115 105) 121),(R (R (R Z7184 u10 10) u11 11) u75 75),(R u121 (R u105 Z2115 105) 121),(R u121 (R u105 Z2115 105) 121)⟩,Z3337⟩,⟨⟨Z715,Z5728,Z715,Z715⟩,⟨(R u32 Z1578 32),Z6743,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z7299 u11 11) u13 13) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3829⟩,⟨⟨Z1019,Z5865,Z1019,Z1019⟩,⟨Z1818,(R (R (R Z6901 u10 10) u11 11) u75 75),Z1818,Z1818⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7409 u13 13) u123 123),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5124⟩⟩,⟨⟨⟨Z262,Z5434,Z262,Z262⟩,⟨Z1189,(R Z6219 u10 10),Z1189,Z1189⟩,⟨Z1990,(R Z7074 u13 13),Z1990,Z1990⟩,⟨Z3067,Z7804,Z3067,Z3067⟩⟩,⟨⟨Z403,Z5614,Z403,Z403⟩,⟨(R u32 Z1420 32),Z6480,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2188 u122 122),(R Z7206 u10 10),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3455⟩,⟨⟨(R Z775 u75 75),Z5764,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1642 32),(R (R Z6766 u11 11) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R (R Z7320 u11 11) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3884⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R Z5966 u11 11) u75 75),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1852,(R (R Z6922 u11 11) u75 75),Z1852,Z1852⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7444 u13 13),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5291,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1071,Z5984,Z1071,Z1071⟩,⟨Z1858,(R (R Z6928 u11 11) u75 75),Z1858,Z1858⟩,⟨Z2780,(R Z7455 u13 13),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5439,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1194,(R (R Z6242 u11 11) u75 75),Z1194,Z1194⟩,⟨Z2002,(R (R Z7080 u13 13) u123 123),Z2002,Z2002⟩,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z498,Z5629,Z498,Z498⟩,⟨(R u32 Z1431 32),Z6548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2214 u11 11),(R (R Z7213 u10 10) u123 123),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3463⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5776,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),(R (R Z6773 u11 11) u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R (R Z7327 u11 11) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5353,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z6048,Z1114,Z1114⟩,⟨(R Z1919 u97 97),Z6961,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2833,(R Z7499 u123 123),Z2833,Z2833⟩⟩,⟨⟨Z295,Z5486,Z295,Z295⟩,⟨(R u32 Z1221 32),(R (R (R Z6284 u11 11) u75 75) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,(R Z7115 u122 122),Z2024,Z2024⟩,Z3184⟩,⟨⟨Z605,Z5669,Z605,Z605⟩,⟨Z1506,(R Z6624 u123 123),Z1506,Z1506⟩,⟨(R u112 Z2274 112),(R Z7252 u10 10),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3618⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5813,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6797,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2462 48),(R (R Z7358 u11 11) u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4857⟩⟩,⟨⟨⟨Z177,Z5379,Z177,Z177⟩,⟨Z1142,(R Z6110 u13 13),Z1142,Z1142⟩,⟨Z1953,(R Z7039 u10 10),Z1953,Z1953⟩,⟨Z2872,(R Z7543 u122 122),Z2872,Z2872⟩⟩,⟨⟨Z332,Z5538,Z332,Z332⟩,⟨Z1307,Z6364,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z7159,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z667 u73 73),Z5706,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1549 96),Z6718,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,(R (R Z7280 u10 10) u122 122),Z2336,Z2336⟩,Z3741⟩,⟨⟨Z991,Z5846,Z991,Z991⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6884 u10 10),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2483 112),(R (R (R Z7385 u11 11) u75 75) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4953⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5416,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R (R (R Z6170 u10 10) u11 11) u75 75),Z1167,Z1167⟩,⟨Z1972,(R (R Z7060 u11 11) u75 75),Z1972,Z1972⟩,⟨Z3005,Z7655,Z3005,Z3005⟩⟩,⟨⟨Z352,Z5573,Z352,Z352⟩,⟨(R u25 Z1371 25),Z6432,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2153,(R (R Z7190 u10 10) u13 13),Z2153,Z2153⟩,Z3397⟩,⟨⟨Z724,Z5746,Z724,Z724⟩,⟨(R u96 Z1601 96),(R Z6752 u10 10),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R (R (R (R Z7305 u11 11) u13 13) u75 75) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3859⟩,⟨⟨Z1028,Z5871,Z1028,Z1028⟩,⟨Z1828,(R Z6907 u10 10),Z1828,Z1828⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7418 u13 13),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5313,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z6000,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1866,(R Z6934 u13 13),Z1866,Z1866⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7459 u13 13) u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z281,Z5453,Z281,Z281⟩,⟨Z1198,(R (R Z6248 u11 11) u75 75),Z1198,Z1198⟩,⟨Z2009,Z7090,Z2009,Z2009⟩,(R u61 Z3108 61)⟩,⟨⟨Z503,Z5640,Z503,Z503⟩,⟨(R u96 Z1445 96),(R Z6564 u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R Z7223 u10 10),Z2242,Z2242⟩,Z3508⟩,⟨⟨Z883,Z5782,Z883,Z883⟩,⟨(R u96 Z1651 96),(R (R (R Z6777 u11 11) u75 75) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R (R Z7333 u11 11) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4804⟩⟩,⟨⟨⟨Z158,Z5362,Z158,Z158⟩,⟨Z1125,Z6063,Z1125,Z1125⟩,⟨Z1924,Z6967,Z1924,Z1924⟩,⟨(R Z2838 u115 115),Z7508,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z299,Z5505,Z299,Z299⟩,⟨(R u96 Z1236 96),(R Z6315 u13 13),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z7135 u123 123),Z2030,Z2030⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z616 u75 75),Z5681,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1516 u125 125),(R Z6668 u123 123),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2281 112),(R Z7257 u10 10),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3658⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5820,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1753,Z6812,Z1753,Z1753⟩,⟨(R u48 Z2471 48),(R (R Z7364 u11 11) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4875⟩⟩,⟨⟨⟨Z184,Z5391,Z184,Z184⟩,⟨Z1146,Z6120,Z1146,Z1146⟩,⟨Z1957,(R Z7045 u10 10),Z1957,Z1957⟩,⟨Z2888,(R Z7595 u123 123),Z2888,Z2888⟩⟩,⟨⟨Z336,Z5543,Z336,Z336⟩,⟨(R Z1333 u10 10),Z6384,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),(R (R (R Z7175 u10 10) u11 11) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5714,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1559 96),(R (R Z6732 u11 11) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R (R Z7287 u10 10) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3761⟩,⟨⟨Z999,Z5852,Z999,Z999⟩,⟨Z1800,Z6889,Z1800,Z1800⟩,⟨Z2628,(R (R (R Z7390 u11 11) u75 75) u123 123),Z2628,Z2628⟩,Z5035⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5423,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1178,(R Z6188 u10 10),Z1178,Z1178⟩,⟨Z1976,(R (R (R Z7065 u11 11) u75 75) u122 122),Z1976,Z1976⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7662,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z378,Z5582,Z378,Z378⟩,⟨(R (R Z1407 u75 75) u89 89),Z6456,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u105 Z2164 105),(R (R Z7196 u10 10) u13 13),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3434⟩,⟨⟨Z765,Z5750,Z765,Z765⟩,⟨(R u96 Z1605 96),(R Z6758 u10 10),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R (R Z7311 u11 11) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3863⟩,⟨⟨Z1035,Z5930,Z1035,Z1035⟩,⟨Z1843,(R Z6912 u10 10),Z1843,Z1843⟩,⟨(R Z2680 u114 114),(R Z7424 u13 13),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,Z6016,Z1096,Z1096⟩,⟨Z1873,(R Z6942 u13 13),Z1873,Z1873⟩,⟨Z2796,(R (R Z7483 u13 13) u122 122),Z2796,Z2796⟩⟩,⟨⟨Z285,Z5463,Z285,Z285⟩,⟨(R u32 Z1206 32),(R (R Z6264 u11 11) u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,Z7099,Z2016,Z2016⟩,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R Z507 u73 73),Z5653,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1452 96),Z6584,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z7232 u10 10),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3515⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5787,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1655 96),(R Z6783 u13 13),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R (R Z7338 u11 11) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4825⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5370,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1129,Z6084,Z1129,Z1129⟩,⟨Z1929,(R Z6980 u123 123),Z1929,Z1929⟩,⟨Z2861,Z7533,Z2861,Z2861⟩⟩,⟨⟨Z310,Z5521,Z310,Z310⟩,⟨(R u96 Z1244 96),(R Z6332 u13 13),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z7141,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u61 Z3224 61)⟩,⟨⟨Z652,Z5692,Z652,Z652⟩,⟨(R u32 Z1522 32),(R Z6692 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z7263 u10 10) u123 123),Z2295,Z2295⟩,Z3708⟩,⟨⟨Z970,Z5828,Z970,Z970⟩,⟨(R (R Z1761 u97 97) u114 114),Z6820,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R (R (R Z7368 u11 11) u75 75) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4900⟩⟩,⟨⟨⟨Z188,Z5404,Z188,Z188⟩,⟨Z1152,Z6136,Z1152,Z1152⟩,⟨Z1962,(R (R Z7050 u10 10) u122 122),Z1962,Z1962⟩,⟨Z2958,Z7608,Z2958,Z2958⟩⟩,⟨⟨Z344,Z5551,Z344,Z344⟩,⟨(R (R Z1356 u89 89) u122 122),Z6402,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2076 112),(R (R (R Z7180 u10 10) u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3331⟩,⟨⟨Z704,Z5721,Z704,Z704⟩,⟨(R u32 Z1575 32),Z6739,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z7295 u11 11) u13 13) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3826⟩,⟨⟨Z1016,Z5862,Z1016,Z1016⟩,⟨(R (R Z1814 u97 97) u115 115),Z6896,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2648,(R Z7399 u13 13),Z2648,Z2648⟩,Z5078⟩⟩,⟨⟨⟨Z244,Z5431,Z244,Z244⟩,⟨Z1186,(R Z6212 u10 10),Z1186,Z1186⟩,⟨Z1984,(R Z7070 u13 13),Z1984,Z1984⟩,⟨Z3052,Z7742,Z3052,Z3052⟩⟩,⟨⟨Z392,Z5597,Z392,Z392⟩,⟨(R (R Z1411 u75 75) u123 123),Z6464,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u105 Z2171 105),(R (R (R Z7200 u10 10) u13 13) u123 123),(R u105 Z2171 105),(R u105 Z2171 105)⟩,Z3451⟩,⟨⟨(R Z772 u75 75),Z5758,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1624,(R (R Z6762 u10 10) u123 123),Z1624,Z1624⟩,⟨Z2399,(R (R Z7316 u11 11) u75 75),Z2399,Z2399⟩,Z3878⟩,⟨⟨Z1041,Z5960,Z1041,Z1041⟩,⟨Z1847,(R (R Z6918 u11 11) u75 75),Z1847,Z1847⟩,⟨Z2750,(R Z7430 u13 13),Z2750,Z2750⟩,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5334,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,(R Z6035 u10 10),Z1105,Z1105⟩,⟨Z1899,Z6950,Z1899,Z1899⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7493,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z289,Z5477,Z289,Z289⟩,⟨(R u32 Z1215 32),(R (R Z6272 u11 11) u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z7110,Z2020,Z2020⟩,Z3158⟩,⟨⟨Z565,Z5660,Z565,Z565⟩,⟨Z1466,Z6608,Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R (R Z7236 u10 10) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3566⟩,⟨⟨Z923,Z5801,Z923,Z923⟩,⟨Z1712,(R Z6789 u13 13),Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R (R Z7353 u11 11) u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4846⟩⟩,⟨⟨⟨Z173,Z5374,Z173,Z173⟩,⟨Z1134,(R Z6096 u123 123),Z1134,Z1134⟩,⟨Z1934,(R Z7013 u122 122),Z1934,Z1934⟩,⟨Z2866,(R Z7537 u123 123),Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5529,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u25 (R u9 Z1257 9) 25),(R (R Z6340 u13 13) u122 122),(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u48 Z2047 48),Z7148,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z660,Z5701,Z660,Z660⟩,⟨(R u32 Z1535 32),(R Z6714 u10 10),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2326 105),(R (R Z7269 u10 10) u122 122),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3719⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5835,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1770,Z6842,Z1770,Z1770⟩,⟨(R u112 Z2479 112),(R (R (R Z7374 u11 11) u75 75) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4916⟩⟩,⟨⟨⟨Z192,Z5411,Z192,Z192⟩,⟨Z1161,Z6152,Z1161,Z1161⟩,⟨Z1968,(R (R Z7055 u11 11) u75 75),Z1968,Z1968⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7648,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z348,Z5562,Z348,Z348⟩,⟨Z1360,Z6412,Z1360,Z1360⟩,⟨(R u121 (R u105 Z2121 105) 121),(R (R (R (R Z7185 u10 10) u11 11) u75 75) u122 122),(R u121 (R u105 Z2121 105) 121),(R u121 (R u105 Z2121 105) 121)⟩,Z3339⟩,⟨⟨Z719,Z5731,Z719,Z719⟩,⟨(R u32 Z1580 32),Z6744,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7301 u11 11) u13 13) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3830⟩,⟨⟨Z1022,Z5866,Z1022,Z1022⟩,⟨Z1819,(R (R Z6902 u10 10) u13 13),Z1819,Z1819⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7411 u13 13),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5137⟩⟩,⟨⟨⟨Z263,Z5435,Z263,Z263⟩,⟨Z1190,(R Z6220 u10 10),Z1190,Z1190⟩,⟨Z1992,(R Z7076 u13 13),Z1992,Z1992⟩,⟨Z3077,(R Z7806 u123 123),Z3077,Z3077⟩⟩,⟨⟨Z404,Z5616,Z404,Z404⟩,⟨(R u32 Z1424 32),(R Z6484 u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,(R Z7207 u10 10),Z2189,Z2189⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5765,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),(R (R Z6767 u11 11) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R (R Z7322 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3885⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z5968 u11 11) u75 75),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1853,(R (R Z6923 u11 11) u75 75),Z1853,Z1853⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7447 u13 13),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33952 ok33952)
